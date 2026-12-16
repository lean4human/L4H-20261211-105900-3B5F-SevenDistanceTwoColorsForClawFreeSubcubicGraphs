import Target
import SquareColoring
import TrianglePartition

open SimpleGraph Finset

theorem clawFreeSquare_connected_colorable {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel (packingSquare G).Adj] (hG : G.Connected)
    (hdeg : ∀ u, G.degree u ≤ 3)
    (hclaw : ∀ v a b c : V, G.Adj v a → G.Adj v b → G.Adj v c →
      a ≠ b → a ≠ c → b ≠ c → G.Adj a b ∨ G.Adj a c ∨ G.Adj b c) :
    (packingSquare G).Colorable 7 := by
  classical
  let H := packingSquare G
  have hH : H.Connected := hG.mono (fun _ _ h => adj_packingSquare h)
  have hd : ∀ v, H.degree v ≤ 7 := packingSquare_degree_le_seven G hdeg hclaw
  by_cases hfull : ∀ a b : V, a ≠ b → H.Adj a b
  · have heq (v : V) : H.degree v = Fintype.card V - 1 := by
      rw [← H.card_neighborFinset_eq_degree]
      have hN : H.neighborFinset v = univ.erase v := by
        ext a
        simp only [H.mem_neighborFinset, mem_erase, mem_univ, and_true]
        exact ⟨fun h => h.ne.symm, fun h => hfull v a h.symm⟩
      rw [hN, card_erase_of_mem (mem_univ v), card_univ]
    obtain ⟨v⟩ := hG.nonempty
    have hone := hd v
    rw [heq v] at hone
    have h8 : Fintype.card V ≠ 8 := by
      intro hcard
      apply card_ne_eight_of_square_regular G hdeg hclaw _ hcard
      intro u
      change H.degree u = 7
      rw [heq u, hcard]
    exact (H.colorable_of_fintype).mono (by omega)
  · push Not at hfull
    obtain ⟨a, b, hne, hnadj⟩ := hfull
    have hreach := hH a b
    obtain ⟨w, hw⟩ := hreach.exists_walk_length_eq_dist
    obtain ⟨x, r, y, hx, hy, hxy, hne'⟩ :=
      w.exists_adj_adj_not_adj_ne hw (hreach.one_lt_dist_of_ne_of_not_adj hne hnadj)
    exact square_colorable_of_pair G hG (by decide) hd hx hy hne' hxy

theorem square_coloring_of_components {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ u, G.degree u ≤ 3)
    (hclaw : ∀ v a b c : V, G.Adj v a → G.Adj v b → G.Adj v c →
      a ≠ b → a ≠ c → b ≠ c → G.Adj a b ∨ G.Adj a c ∨ G.Adj b c) :
    (packingSquare G).Colorable 7 := by
  classical
  have local_col (C : G.ConnectedComponent) : (packingSquare C.toSimpleGraph).Colorable 7 := by
    apply clawFreeSquare_connected_colorable C.toSimpleGraph C.connected_toSimpleGraph
    · intro v
      apply le_trans _ (hdeg v.val)
      rw [← C.toSimpleGraph.card_neighborSet_eq_degree, ← G.card_neighborSet_eq_degree]
      let f (w : C.toSimpleGraph.neighborSet v) : G.neighborSet v.val :=
        ⟨w.val.val, w.property⟩
      exact Fintype.card_le_of_injective f (fun a b e =>
        Subtype.ext (Subtype.ext (congrArg (fun w : G.neighborSet v.val => w.val) e)))
    · intro v a b c hva hvb hvc hab hac hbc
      change G.Adj a.val b.val ∨ G.Adj a.val c.val ∨ G.Adj b.val c.val
      exact hclaw v.val a.val b.val c.val hva hvb hvc
        (fun e => hab (Subtype.ext e)) (fun e => hac (Subtype.ext e)) (fun e => hbc (Subtype.ext e))
  let c (C : G.ConnectedComponent) := (local_col C).some
  let colors (v : V) : Fin 7 := c (G.connectedComponentMk v) ⟨v, rfl⟩
  refine ⟨Coloring.mk colors ?_⟩
  intro a b h
  have hab : G.Reachable a b := by
    rcases h.2 with hab | ⟨m, ham, hmb⟩
    · exact hab.reachable
    · exact ham.reachable.trans hmb.reachable
  let C := G.connectedComponentMk a
  have he : G.connectedComponentMk b = C := ConnectedComponent.eq.mpr hab.symm
  have hca : a ∈ C := rfl
  have hcb : b ∈ C := he
  have hs : (packingSquare C.toSimpleGraph).Adj ⟨a, hca⟩ ⟨b, hcb⟩ := by
    refine ⟨fun e => h.1 (congrArg Subtype.val e), ?_⟩
    rcases h.2 with hab | ⟨m, ham, hmb⟩
    · exact Or.inl hab
    · exact Or.inr ⟨⟨m, C.mem_supp_of_adj_mem_supp hca ham⟩, ham, hmb⟩
  have color_in_component (v : V) (D : G.ConnectedComponent) (hv : v ∈ D) :
      colors v = c D ⟨v, hv⟩ := by
    change G.connectedComponentMk v = D at hv
    cases hv
    rfl
  rw [color_in_component a C hca, color_in_component b C hcb]
  exact (c C).valid hs

theorem wishpool_solution : wishpool_target_prop := by
  intro V _ _ G _ hd hc
  obtain ⟨c⟩ := square_coloring_of_components G hd hc
  refine ⟨c, ?_⟩
  intro a b hne he
  apply lt_of_not_ge
  intro hd
  exact (c.valid (packingSquare_adj_iff.mpr ⟨hne, hd⟩)) he
