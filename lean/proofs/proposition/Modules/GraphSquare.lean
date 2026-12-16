import Mathlib

open Finset SimpleGraph

def packingSquare {V : Type*} (G : SimpleGraph V) : SimpleGraph V where
  Adj u v := u ≠ v ∧ (G.Adj u v ∨ ∃ a, G.Adj u a ∧ G.Adj a v)
  symm := ⟨by
    intro u v h
    refine ⟨h.1.symm, ?_⟩
    rcases h.2 with h | ⟨a, hua, hav⟩
    · exact Or.inl h.symm
    · exact Or.inr ⟨a, hav.symm, hua.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem adj_packingSquare {V : Type*} {G : SimpleGraph V} {u v : V}
    (h : G.Adj u v) : (packingSquare G).Adj u v := ⟨h.ne, Or.inl h⟩

theorem packingSquare_adj_iff {V : Type*} {G : SimpleGraph V} {u v : V} :
    (packingSquare G).Adj u v ↔ u ≠ v ∧ G.edist u v ≤ 2 := by
  constructor
  · rintro ⟨hne, h | ⟨a, hua, hav⟩⟩
    · exact ⟨hne, by rw [G.edist_eq_one_iff_adj.mpr h]; decide⟩
    · refine ⟨hne, ?_⟩
      simpa using G.edist_le (Walk.cons hua (Walk.cons hav Walk.nil))
  · rintro ⟨hne, hd⟩
    have hr : G.Reachable u v := G.reachable_of_edist_ne_top (ne_top_of_le_ne_top (by decide) hd)
    obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_dist
    have hlen : p.length ≤ 2 := by
      have hco := hr.coe_dist_eq_edist
      rw [← hco, ← hp] at hd
      exact_mod_cast hd
    refine ⟨hne, ?_⟩
    cases p with
    | nil => exact (hne rfl).elim
    | cons h p =>
      cases p with
      | nil => exact Or.inl h
      | cons h' p =>
        cases p with
        | nil => exact Or.inr ⟨_, h, h'⟩
        | cons h'' p => simp [Walk.length_cons] at hlen

open Classical in
noncomputable def exteriorNeighbors {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v u : V) : Finset V :=
  G.neighborFinset u \ insert v (G.neighborFinset v)

theorem packingSquare_degree_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel (packingSquare G).Adj] (v : V) :
    (packingSquare G).degree v ≤ G.degree v +
      ∑ u ∈ G.neighborFinset v, (exteriorNeighbors G v u).card := by
  classical
  have hsub : (packingSquare G).neighborFinset v ⊆
      G.neighborFinset v ∪ (G.neighborFinset v).biUnion (exteriorNeighbors G v) := by
    intro w hw
    obtain ⟨hne, hvw | ⟨u, hvu, huw⟩⟩ := ((packingSquare G).mem_neighborFinset v w).mp hw
    · exact mem_union_left _ ((G.mem_neighborFinset v w).mpr hvw)
    · by_cases hmem : w ∈ G.neighborFinset v
      · exact mem_union_left _ hmem
      · refine mem_union_right _ (mem_biUnion.mpr ⟨u, (G.mem_neighborFinset v u).mpr hvu, ?_⟩)
        exact mem_sdiff.mpr ⟨(G.mem_neighborFinset u w).mpr huw, by simp [hne.symm, hmem]⟩
  exact (card_le_card hsub).trans (card_union_le _ _ |>.trans (Nat.add_le_add_left card_biUnion_le _))

theorem exterior_le_of_removed {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v u : V) (s : Finset V)
    (hs : s ⊆ G.neighborFinset u) (ht : s ⊆ insert v (G.neighborFinset v)) :
    (exteriorNeighbors G v u).card ≤ G.degree u - s.card := by
  classical
  rw [← G.card_neighborFinset_eq_degree, ← card_sdiff_of_subset hs]
  exact card_le_card (sdiff_subset_sdiff Subset.rfl ht)

theorem exterior_le_two {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hdeg : ∀ u, G.degree u ≤ 3)
    {v u : V} (hvu : G.Adj v u) : (exteriorNeighbors G v u).card ≤ 2 := by
  have h := exterior_le_of_removed G v u {v}
    (singleton_subset_iff.mpr ((G.mem_neighborFinset u v).mpr hvu.symm))
    (singleton_subset_iff.mpr (mem_insert_self _ _))
  rw [card_singleton] at h
  have := hdeg u
  omega

theorem exterior_le_one {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hdeg : ∀ u, G.degree u ≤ 3)
    {v u w : V} (hvu : G.Adj v u) (hvw : G.Adj v w) (huw : G.Adj u w) :
    (exteriorNeighbors G v u).card ≤ 1 := by
  have h := exterior_le_of_removed G v u {v, w}
    (by
      intro a ha
      simp only [mem_insert, mem_singleton] at ha
      rcases ha with rfl | rfl
      · exact (G.mem_neighborFinset _ _).mpr hvu.symm
      · exact (G.mem_neighborFinset _ _).mpr huw)
    (by
      intro a ha
      simp only [mem_insert, mem_singleton] at ha
      rcases ha with rfl | rfl
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem ((G.mem_neighborFinset _ _).mpr hvw))
  rw [card_pair hvw.ne] at h
  have := hdeg u
  omega

theorem packingSquare_degree_small {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel (packingSquare G).Adj]
    (hdeg : ∀ u, G.degree u ≤ 3) (v : V) (hv : G.degree v ≤ 2) :
    (packingSquare G).degree v ≤ 6 := by
  have hsum : (∑ u ∈ G.neighborFinset v, (exteriorNeighbors G v u).card) ≤ G.degree v * 2 := by
    calc
      _ ≤ ∑ _ ∈ G.neighborFinset v, 2 := sum_le_sum (fun u hu =>
        exterior_le_two G hdeg ((G.mem_neighborFinset v u).mp hu))
      _ = _ := by simp
  have hb := packingSquare_degree_bound G v
  omega

theorem packingSquare_degree_three_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel (packingSquare G).Adj]
    {v a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hn : G.neighborFinset v = {a, b, c}) :
    (packingSquare G).degree v ≤
      3 + ((exteriorNeighbors G v a).card + (exteriorNeighbors G v b).card +
        (exteriorNeighbors G v c).card) := by
  have h := packingSquare_degree_bound G v
  rw [← G.card_neighborFinset_eq_degree, hn] at h
  simp [hab, hac, hbc] at h
  omega

theorem packingSquare_bound_of_triangle {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel (packingSquare G).Adj]
    (hdeg : ∀ u, G.degree u ≤ 3) {v a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hn : G.neighborFinset v = {a, b, c}) (he : G.Adj a b) : (packingSquare G).degree v ≤ 7 := by
  have ha : G.Adj v a := (G.mem_neighborFinset v a).mp (by simp [hn])
  have hb : G.Adj v b := (G.mem_neighborFinset v b).mp (by simp [hn])
  have hc : G.Adj v c := (G.mem_neighborFinset v c).mp (by simp [hn])
  have h1 := exterior_le_one G hdeg ha hb he
  have h2 := exterior_le_one G hdeg hb ha he.symm
  have h3 := exterior_le_two G hdeg hc
  have h4 := packingSquare_degree_three_bound G hab hac hbc hn
  omega

theorem packingSquare_degree_le_seven {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel (packingSquare G).Adj]
    (hdeg : ∀ u, G.degree u ≤ 3)
    (hclaw : ∀ v a b c : V, G.Adj v a → G.Adj v b → G.Adj v c →
      a ≠ b → a ≠ c → b ≠ c → G.Adj a b ∨ G.Adj a c ∨ G.Adj b c)
    (v : V) : (packingSquare G).degree v ≤ 7 := by
  by_cases h : G.degree v ≤ 2
  · exact (packingSquare_degree_small G hdeg v h).trans (by decide)
  have hd : (G.neighborFinset v).card = 3 := by
    rw [G.card_neighborFinset_eq_degree]
    have := hdeg v
    omega
  obtain ⟨a, b, c, hab, hac, hbc, hn⟩ := card_eq_three.mp hd
  have ha : G.Adj v a := (G.mem_neighborFinset v a).mp (by simp [hn])
  have hb : G.Adj v b := (G.mem_neighborFinset v b).mp (by simp [hn])
  have hc : G.Adj v c := (G.mem_neighborFinset v c).mp (by simp [hn])
  rcases hclaw v a b c ha hb hc hab hac hbc with he | he | he
  · exact packingSquare_bound_of_triangle G hdeg hab hac hbc hn he
  · exact packingSquare_bound_of_triangle G hdeg hac hab hbc.symm
      (by rw [hn]; ext z; simp [or_comm, or_left_comm, or_assoc]) he
  · exact packingSquare_bound_of_triangle G hdeg hbc hab.symm hac.symm
      (by rw [hn]; ext z; simp [or_comm, or_left_comm, or_assoc]) he

theorem packingSquare_two_edges_degree {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel (packingSquare G).Adj]
    (hdeg : ∀ u, G.degree u ≤ 3) {v a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hna : G.Adj v a) (hnb : G.Adj v b) (hnc : G.Adj v c)
    (he : G.Adj a b) (he' : G.Adj a c) : (packingSquare G).degree v ≤ 6 := by
  have hn : G.neighborFinset v = {a, b, c} := by
    symm
    apply eq_of_subset_of_card_le
    · intro w hw
      simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl | rfl
      · exact (G.mem_neighborFinset _ _).mpr hna
      · exact (G.mem_neighborFinset _ _).mpr hnb
      · exact (G.mem_neighborFinset _ _).mpr hnc
    · rw [G.card_neighborFinset_eq_degree]
      simpa [hab, hac, hbc] using hdeg v
  have h1 := exterior_le_one G hdeg hna hnb he
  have h2 := exterior_le_one G hdeg hnb hna he.symm
  have h3 := exterior_le_one G hdeg hnc hna he'.symm
  have h4 := packingSquare_degree_three_bound G hab hac hbc hn
  omega
