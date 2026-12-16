import Mathlib

open Finset SimpleGraph

private theorem greedy_step {V : Type*} [DecidableEq V] [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (s : Finset V) (c : V → Fin k) (v : V)
    (hc : ∀ a ∉ s, ∀ b ∉ s, G.Adj a b → c a ≠ c b)
    (hv : v ∈ s)
    (hcolors : (((G.neighborFinset v).filter (· ∉ s)).image c).card < k) :
    ∃ d : V → Fin k, (∀ a ∉ s, d a = c a) ∧
      ∀ a ∉ s.erase v, ∀ b ∉ s.erase v, G.Adj a b → d a ≠ d b := by
  classical
  let used := ((G.neighborFinset v).filter (· ∉ s)).image c
  obtain ⟨color, _, hfresh⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := used) (t := Finset.univ) (by simpa using hcolors)
  let d := Function.update c v color
  have hkeep (a : V) (ha : a ∉ s) : d a = c a :=
    Function.update_of_ne (ne_of_mem_of_not_mem hv ha).symm _ _
  have hf (a : V) (ha : a ∉ s) (hva : G.Adj v a) : d v ≠ d a := by
    rw [hkeep a ha, show d v = color from Function.update_self ..]
    intro he
    apply hfresh
    rw [he]
    exact mem_image_of_mem _ (mem_filter.mpr ⟨(G.mem_neighborFinset v a).mpr hva, ha⟩)
  refine ⟨d, hkeep, ?_⟩
  intro a ha b hb hab
  by_cases hav : a = v
  · subst a
    have hb' : b ∉ s := fun h => hb (mem_erase.mpr ⟨hab.ne.symm, h⟩)
    exact hf b hb' hab
  by_cases hbv : b = v
  · subst b
    have ha' : a ∉ s := fun h => ha (mem_erase.mpr ⟨hav, h⟩)
    exact (hf a ha' hab.symm).symm
  have ha' : a ∉ s := fun h => ha (mem_erase.mpr ⟨hav, h⟩)
  have hb' : b ∉ s := fun h => hb (mem_erase.mpr ⟨hbv, h⟩)
  simpa only [hkeep a ha', hkeep b hb'] using hc a ha' b hb' hab

theorem greedy_of_rank {V : Type*} [DecidableEq V] [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (hk : ∀ v, G.degree v ≤ k)
    (S : Finset V) (base : V → Fin k) (root : V) (rank : V → ℕ)
    (hc : ∀ a ∉ S, ∀ b ∉ S, G.Adj a b → base a ≠ base b)
    (hnext : ∀ a ∈ S, a ≠ root → ∃ b ∈ S, G.Adj a b ∧ rank b < rank a)
    (hroot : ∀ c : V → Fin k, (∀ a ∉ S, c a = base a) →
      (((G.neighborFinset root).erase root).image c).card < k) :
    G.Colorable k := by
  classical
  have extend (s : Finset V) (hs : s ⊆ S) (c : V → Fin k)
      (horder : ∀ a ∈ S, a ∉ s → ∀ b ∈ s, rank b ≤ rank a)
      (hbase : ∀ a ∉ S, c a = base a)
      (hcol : ∀ a ∉ s, ∀ b ∉ s, G.Adj a b → c a ≠ c b) : G.Colorable k := by
    induction s using Finset.strongInductionOn generalizing c with
    | _ s ih =>
      by_cases hnonempty : s.Nonempty
      · obtain ⟨v, hv, hmax⟩ := exists_max_image s rank hnonempty
        have hcolors : (((G.neighborFinset v).filter (· ∉ s)).image c).card < k := by
          by_cases he : v = root
          · subst v
            apply lt_of_le_of_lt _ (hroot c hbase)
            apply card_le_card (image_subset_image _)
            intro a ha
            exact mem_erase.mpr ⟨fun e => (mem_filter.mp ha).2 (e ▸ hv), (mem_filter.mp ha).1⟩
          · obtain ⟨b, hbS, hvb, hlt⟩ := hnext v (hs hv) he
            have hmem : b ∈ G.neighborFinset v := (G.mem_neighborFinset v b).mpr hvb
            have hb : b ∈ s := by
              by_contra hb
              exact (Nat.not_lt_of_ge (horder b hbS hb v hv)) hlt
            have hsub : (G.neighborFinset v).filter (· ∉ s) ⊆ (G.neighborFinset v).erase b := by
              intro a ha
              exact mem_erase.mpr ⟨fun e => (mem_filter.mp ha).2 (e ▸ hb), (mem_filter.mp ha).1⟩
            exact card_image_le.trans_lt ((card_le_card hsub).trans_lt
              ((card_erase_lt_of_mem hmem).trans_le (hk v)))
        obtain ⟨d, hkeep, hd⟩ := greedy_step G s c v hcol hv hcolors
        exact ih (s.erase v) (erase_ssubset hv) ((erase_subset v s).trans hs) d
          (by
            intro a ha has b hb
            by_cases hav : a = v
            · exact hav ▸ hmax b (erase_subset v s hb)
            · exact horder a ha (fun h => has (mem_erase.mpr ⟨hav, h⟩)) b (erase_subset v s hb))
          (fun a ha => (hkeep a (fun ha' => ha (hs ha'))).trans (hbase a ha)) hd
      · have hempty := not_nonempty_iff_eq_empty.mp hnonempty
        exact ⟨Coloring.mk c (fun {a b} hab =>
          hcol a (by simp [hempty]) b (by simp [hempty]) hab)⟩
  exact extend S Subset.rfl base (fun a ha hna => (hna ha).elim) (fun _ _ => rfl) hc
