import GraphSquare
import GreedyPacking

open SimpleGraph Finset

theorem exists_adj_dist_lt {V : Type*} (G : SimpleGraph V) {a root : V}
    (hr : G.Reachable a root) (hne : a ≠ root) :
    ∃ b, G.Adj a b ∧ G.dist b root < G.dist a root := by
  obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_dist
  cases p with
  | nil => exact (hne rfl).elim
  | cons hab p =>
    refine ⟨_, hab, ?_⟩
    have h := G.dist_le p
    simp only [Walk.length_cons] at hp
    omega

theorem square_reachable_replace {V : Type*} (G : SimpleGraph V)
    {x y x' y' : V} (hxy : ¬ (packingSquare G).Adj x y)
    (hx : G.Adj x x') (hy : G.Adj y y')
    (f : V → {v : V | v ≠ x ∧ v ≠ y})
    (hfx : (f x).val = x') (hfy : (f y).val = y')
    (hf : ∀ v, v ≠ x → v ≠ y → (f v).val = v)
    {a b : V} (h : G.Reachable a b) :
    ((packingSquare G).induce {v | v ≠ x ∧ v ≠ y}).Reachable (f a) (f b) := by
  let H := (packingSquare G).induce {v | v ≠ x ∧ v ≠ y}
  have hstep {a b} (hab : G.Adj a b) : H.Reachable (f a) (f b) := by
    by_cases he : f a = f b
    · exact he ▸ Reachable.rfl
    have hne : (f a).val ≠ (f b).val := fun e => he (Subtype.ext e)
    apply Adj.reachable
    change (packingSquare G).Adj (f a).val (f b).val
    by_cases hax : a = x
    · subst a
      rw [hfx, hf b hab.ne.symm (fun e => hxy (e ▸ adj_packingSquare hab))]
      exact ⟨by simpa [hfx, hf b hab.ne.symm (fun e => hxy (e ▸ adj_packingSquare hab))] using hne,
        Or.inr ⟨x, hx.symm, hab⟩⟩
    by_cases hay : a = y
    · subst a
      rw [hfy, hf b (fun e => hxy (e ▸ adj_packingSquare hab.symm)) hab.ne.symm]
      exact ⟨by simpa [hfy, hf b (fun e => hxy (e ▸ adj_packingSquare hab.symm)) hab.ne.symm] using hne,
        Or.inr ⟨y, hy.symm, hab⟩⟩
    by_cases hbx : b = x
    · subst b
      rw [hf a hax hay, hfx]
      exact ⟨by simpa [hf a hax hay, hfx] using hne, Or.inr ⟨x, hab, hx⟩⟩
    by_cases hby : b = y
    · subst b
      rw [hf a hax hay, hfy]
      exact ⟨by simpa [hf a hax hay, hfy] using hne, Or.inr ⟨y, hab, hy⟩⟩
    rw [hf a hax hay, hf b hbx hby]
    exact adj_packingSquare hab
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact Reachable.rfl
  | cons hab p ih => exact (hstep hab).trans ih

theorem square_induce_delete_connected {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (hG : G.Connected) {x y root : V}
    (hx : root ≠ x) (hy : root ≠ y) (hne : x ≠ y) (hxy : ¬ (packingSquare G).Adj x y) :
    ((packingSquare G).induce {v | v ≠ x ∧ v ≠ y}).Connected := by
  classical
  have hn : ¬ G.Adj x y := fun a => hxy (adj_packingSquare a)
  obtain ⟨x', hxx'⟩ : ∃ x', G.Adj x x' := by
    obtain ⟨p⟩ := hG x root
    cases p with
    | nil => exact (hx rfl).elim
    | cons h _ => exact ⟨_, h⟩
  obtain ⟨y', hyy'⟩ : ∃ y', G.Adj y y' := by
    obtain ⟨p⟩ := hG y root
    cases p with
    | nil => exact (hy rfl).elim
    | cons h _ => exact ⟨_, h⟩
  let f (v : V) : {v : V | v ≠ x ∧ v ≠ y} :=
    if e : v = x then ⟨x', hxx'.ne.symm, fun e => hn (e ▸ hxx')⟩
    else if e' : v = y then ⟨y', fun e => hn (e ▸ hyy'.symm), hyy'.ne.symm⟩
    else ⟨v, e, e'⟩
  have hfx : (f x).val = x' := by simp [f]
  have hfy : (f y).val = y' := by simp [f, hne.symm]
  have hf (a : V) (ha : a ≠ x) (ha' : a ≠ y) : (f a).val = a := by simp [f, ha, ha']
  let : Nonempty {v : V | v ≠ x ∧ v ≠ y} := ⟨⟨root, hx, hy⟩⟩
  refine ⟨?_⟩
  intro a b
  have hr := square_reachable_replace G hxy hxx' hyy' f hfx hfy hf (hG a.val b.val)
  have hfa : f a.val = a := Subtype.ext (hf a.val a.property.1 a.property.2)
  have hfb : f b.val = b := Subtype.ext (hf b.val b.property.1 b.property.2)
  rwa [hfa, hfb] at hr

theorem square_colorable_of_pair {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hG : G.Connected) [DecidableRel (packingSquare G).Adj]
    {k : ℕ} (hk : 0 < k) (hd : ∀ v, (packingSquare G).degree v ≤ k) {x root y : V}
    (hx : (packingSquare G).Adj x root) (hy : (packingSquare G).Adj root y)
    (hne : x ≠ y) (hxy : ¬ (packingSquare G).Adj x y) :
    (packingSquare G).Colorable k := by
  classical
  let S : Finset V := (univ.erase x).erase y
  have hmem (a : V) : a ∈ S ↔ a ≠ x ∧ a ≠ y := by simp [S, and_comm]
  let H := (packingSquare G).induce {v | v ≠ x ∧ v ≠ y}
  have hconn : H.Connected := square_induce_delete_connected G hG hx.ne.symm hy.ne hne hxy
  let r : {v : V | v ≠ x ∧ v ≠ y} := ⟨root, hx.ne.symm, hy.ne⟩
  let rank (a : V) : ℕ := if h : a ≠ x ∧ a ≠ y then H.dist ⟨a, h⟩ r else 0
  apply greedy_of_rank (packingSquare G) hd S (fun _ => ⟨0, hk⟩) root rank
  · intro a ha b hb hab
    have outside (v : V) (hv : v ∉ S) : v = x ∨ v = y := by
      by_contra hn
      push Not at hn
      exact hv ((hmem v).mpr hn)
    have ha' := outside a ha
    have hb' := outside b hb
    rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl
    · exact (hab.ne rfl).elim
    · exact (hxy hab).elim
    · exact (hxy hab.symm).elim
    · exact (hab.ne rfl).elim
  · intro a ha har
    let a' : {v : V | v ≠ x ∧ v ≠ y} := ⟨a, (hmem a).mp ha⟩
    have hne' : a' ≠ r := fun e => har (congrArg Subtype.val e)
    obtain ⟨b, hab, hb⟩ := exists_adj_dist_lt H (hconn a' r) hne'
    refine ⟨b.val, (hmem b.val).mpr b.property, hab, ?_⟩
    unfold rank
    have hbprop : b.val ≠ x ∧ b.val ≠ y := b.property
    rw [dite_eq_left hbprop, dite_eq_left ((hmem a).mp ha)]
    exact hb
  · intro c hc
    let N := (packingSquare G).neighborFinset root
    have hxN : x ∈ N := ((packingSquare G).mem_neighborFinset root x).mpr hx.symm
    have hyN : y ∈ N := ((packingSquare G).mem_neighborFinset root y).mpr hy
    have hcx : c x = c y := by
      rw [hc x (by simp [hmem]), hc y (by simp [hmem])]
    have hsub : ((N.erase root).image c) ⊆ (N.erase x).image c := by
      intro color hcolor
      obtain ⟨v, hv, rfl⟩ := mem_image.mp hcolor
      by_cases he : v = x
      · subst v
        rw [hcx]
        exact mem_image_of_mem c (mem_erase.mpr ⟨hne.symm, hyN⟩)
      · exact mem_image_of_mem c (mem_erase.mpr ⟨he, (mem_erase.mp hv).2⟩)
    exact (card_le_card hsub).trans_lt (card_image_le.trans_lt
      ((card_erase_lt_of_mem hxN).trans_le (hd root)))
