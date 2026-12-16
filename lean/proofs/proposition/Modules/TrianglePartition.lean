import GraphSquare

open Finset SimpleGraph

private theorem unique_neighbor_edges {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel (packingSquare G).Adj]
    (hdeg : ∀ u, G.degree u ≤ 3) (v a b c d : V)
    (hv : (packingSquare G).degree v = 7)
    (ha : G.Adj v a) (hb : G.Adj v b) (hc : G.Adj v c) (hd : G.Adj v d)
    (hab : G.Adj a b) (hcd : G.Adj c d) :
    ({a, b} : Finset V) = {c, d} := by
  have share {p q r : V} (hp : G.Adj v p) (hq : G.Adj v q) (hr : G.Adj v r)
      (hpq : G.Adj p q) (hpr : G.Adj p r) : q = r := by
    by_contra hne
    have hh := packingSquare_two_edges_degree G hdeg hpq.ne hpr.ne hne hp hq hr hpq hpr
    omega
  by_cases eac : a = c
  · subst c
    rw [share ha hb hd hab hcd]
  by_cases ead : a = d
  · subst d
    rw [share ha hb hc hab hcd.symm, pair_comm]
  by_cases ebc : b = c
  · subst c
    rw [share hb ha hd hab.symm hcd, pair_comm]
  by_cases ebd : b = d
  · subst d
    rw [share hb ha hc hab.symm hcd.symm]
  have hs : ({a, b, c, d} : Finset V) ⊆ G.neighborFinset v := by
    intro w hw
    simp only [mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact (G.mem_neighborFinset _ _).mpr ha
    · exact (G.mem_neighborFinset _ _).mpr hb
    · exact (G.mem_neighborFinset _ _).mpr hc
    · exact (G.mem_neighborFinset _ _).mpr hd
  have hfour := card_le_card hs
  have h4 : ({a, b, c, d} : Finset V).card = 4 := by
    simp [hab.ne, hcd.ne, eac, ead, ebc, ebd]
  rw [h4, G.card_neighborFinset_eq_degree] at hfour
  have h3 := hdeg v
  omega

private theorem triangle_block_unique {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel (packingSquare G).Adj]
    (hdeg : ∀ u, G.degree u ≤ 3) {v : V} (hv : (packingSquare G).degree v = 7)
    {s t : Finset V} (hs : G.IsClique s) (ht : G.IsClique t) (hsc : s.card = 3) (htc : t.card = 3)
    (hvs : v ∈ s) (hvt : v ∈ t) : s = t := by
  have hs' : (s.erase v).card = 2 := by rw [card_erase_of_mem hvs, hsc]
  have ht' : (t.erase v).card = 2 := by rw [card_erase_of_mem hvt, htc]
  obtain ⟨a, b, hab, hsab⟩ := card_eq_two.mp hs'
  obtain ⟨c, d, hcd, htcd⟩ := card_eq_two.mp ht'
  have he : s.erase v = t.erase v := by
    rw [hsab, htcd]
    have has := mem_erase.mp (show a ∈ s.erase v by simp [hsab])
    have hbs := mem_erase.mp (show b ∈ s.erase v by simp [hsab])
    have hct := mem_erase.mp (show c ∈ t.erase v by simp [htcd])
    have hdt := mem_erase.mp (show d ∈ t.erase v by simp [htcd])
    exact unique_neighbor_edges G hdeg v a b c d hv
      (hs hvs has.2 has.1.symm) (hs hvs hbs.2 hbs.1.symm)
      (ht hvt hct.2 hct.1.symm) (ht hvt hdt.2 hdt.1.symm)
      (hs has.2 hbs.2 hab) (ht hct.2 hdt.2 hcd)
  exact (insert_erase hvs).symm.trans ((congrArg (insert v) he).trans (insert_erase hvt))

private theorem triangle_block_exists {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel (packingSquare G).Adj]
    (hdeg : ∀ u, G.degree u ≤ 3)
    (hclaw : ∀ v a b c : V, G.Adj v a → G.Adj v b → G.Adj v c →
      a ≠ b → a ≠ c → b ≠ c → G.Adj a b ∨ G.Adj a c ∨ G.Adj b c)
    (v : V) (hv : (packingSquare G).degree v = 7) :
    ∃ s : Finset V, v ∈ s ∧ G.IsClique s ∧ s.card = 3 := by
  have hc : (G.neighborFinset v).card = 3 := by
    rw [G.card_neighborFinset_eq_degree]
    by_contra hne
    have hle : G.degree v ≤ 2 := by have := hdeg v; omega
    have := packingSquare_degree_small G hdeg v hle
    omega
  obtain ⟨a, b, c, hab, hac, hbc, hn⟩ := card_eq_three.mp hc
  have ha : G.Adj v a := (G.mem_neighborFinset v a).mp (by simp [hn])
  have hb : G.Adj v b := (G.mem_neighborFinset v b).mp (by simp [hn])
  have hc : G.Adj v c := (G.mem_neighborFinset v c).mp (by simp [hn])
  have make {p q : V} (hp : G.Adj v p) (hq : G.Adj v q) (hpq : G.Adj p q) :
      ∃ s : Finset V, v ∈ s ∧ G.IsClique s ∧ s.card = 3 := by
    refine ⟨{v, p, q}, by simp, ?_, ?_⟩
    · intro x hx y hy hxy
      change x ∈ ({v, p, q} : Finset V) at hx
      change y ∈ ({v, p, q} : Finset V) at hy
      simp only [mem_insert, mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      all_goals first | exact (hxy rfl).elim | exact hp | exact hq | exact hpq |
        exact hp.symm | exact hq.symm | exact hpq.symm
    · simp [hp.ne, hq.ne, hpq.ne]
  rcases hclaw v a b c ha hb hc hab hac hbc with he | he | he
  · exact make ha hb he
  · exact make ha hc he
  · exact make hb hc he

theorem card_ne_eight_of_square_regular {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel (packingSquare G).Adj]
    (hdeg : ∀ u, G.degree u ≤ 3)
    (hclaw : ∀ v a b c : V, G.Adj v a → G.Adj v b → G.Adj v c →
      a ≠ b → a ≠ c → b ≠ c → G.Adj a b ∨ G.Adj a c ∨ G.Adj b c)
    (hreg : ∀ v, (packingSquare G).degree v = 7) : Fintype.card V ≠ 8 := by
  intro h8
  have htri (v : V) : ∃ s : Finset V, v ∈ s ∧ G.IsClique s ∧ s.card = 3 :=
    triangle_block_exists G hdeg hclaw v (hreg v)
  have exists_outside (s : Finset V) (hs : s.card < 8) : ∃ v, v ∉ s := by
    obtain ⟨v, _, hv⟩ := exists_mem_notMem_of_card_lt_card
      (s := s) (t := univ) (by simpa [h8] using hs)
    exact ⟨v, hv⟩
  have disj {s t : Finset V} {v : V} (hs : G.IsClique s) (ht : G.IsClique t)
      (hsc : s.card = 3) (htc : t.card = 3) (hvs : v ∈ s) (hvt : v ∉ t) : Disjoint s t := by
    rw [Finset.disjoint_left]
    intro w hws hwt
    have he := triangle_block_unique G hdeg (hreg w) hs ht hsc htc hws hwt
    exact hvt (he ▸ hvs)
  obtain ⟨v, _⟩ := exists_outside ∅ (by simp)
  obtain ⟨s, hvs, hs, hsc⟩ := htri v
  obtain ⟨w, hw⟩ := exists_outside s (by omega)
  obtain ⟨t, hwt, ht, htc⟩ := htri w
  have hst : Disjoint t s := disj ht hs htc hsc hwt hw
  have h6 : (t ∪ s).card = 6 := by simp [card_union_of_disjoint hst, hsc, htc]
  obtain ⟨u, hu⟩ := exists_outside (t ∪ s) (by omega)
  obtain ⟨r, hur, hr, hrc⟩ := htri u
  have hrs : Disjoint r s := disj hr hs hrc hsc hur (fun he => hu (mem_union_right _ he))
  have hrt : Disjoint r t := disj hr ht hrc htc hur (fun he => hu (mem_union_left _ he))
  have h9 : (r ∪ (t ∪ s)).card = 9 := by
    rw [card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨hrt, hrs⟩), hrc, h6]
  have hle := (r ∪ (t ∪ s)).card_le_univ
  omega
