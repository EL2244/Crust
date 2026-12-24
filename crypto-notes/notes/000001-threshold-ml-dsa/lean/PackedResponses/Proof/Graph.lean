import PackedResponses.Proof.Points
/-! # The graph of workers and hidden sets is connected, and masks take any values but one -/
set_option linter.unusedSectionVars false
noncomputable section
namespace PackedResponses.Proof
open Classical Finset Function Common
variable {P : Type} [Fintype P] [LinearOrder P] {ρ : Row P} {G : Type} [AddCommGroup G] {C W : Finset P}

/-- Two honest members both miss a hidden set. -/
theorem exists_hidden (h : ρ.f + 2 ≤ Fintype.card P) (hC : #C ≤ ρ.f) {i j : P} (hi : i ∉ C) (hj : j ∉ C) :
    ∃ U : ρ.Sets, C ⊆ U.1 ∧ i ∉ U.1 ∧ j ∉ U.1 := by
  have c : ρ.f ≤ #(univ \ {i, j} : Finset P) := by
    have := card_le_two (a := i) (b := j)
    rw [card_univ_sdiff]; omega
  obtain ⟨U, a, b, e⟩ := exists_subsuperset_card_eq (s := C) (t := univ \ {i, j}) (fun x hx => by
    simp only [mem_sdiff, mem_univ, mem_insert, mem_singleton, true_and]
    rintro (rfl | rfl) <;> contradiction) hC c
  exact ⟨⟨U, e⟩, a, fun t => by simpa using b t, fun t => by simpa using b t⟩

/-- Pieces on the edges take any sums at the workers and at the hidden sets that have one total. -/
theorem exists_pieces (h : ρ.f + 2 ≤ Fintype.card P) (hC : #C ≤ ρ.f) (hW : ρ.f < #W) (r : P → G) (b : ρ.Sets → G)
    (total : ∑ i ∈ W \ C, r i = ∑ U with C ⊆ U.1, b U) : ∃ M : P → ρ.Sets → G,
    (∀ i ∈ W \ C, ∑ U with C ⊆ U.1 ∧ i ∉ U.1, M i U = r i) ∧ ∀ U, C ⊆ U.1 → ∑ i ∈ W \ U.1, M i U = b U := by
  obtain ⟨i₀, h₀⟩ : (W \ C).Nonempty := sdiff_nonempty_of_card_lt_card (hC.trans_lt hW)
  let e (i : P) (U : ρ.Sets) (g : G) : P → ρ.Sets → G := fun j V => if j = i ∧ V = U then g else 0
  have row i (U : ρ.Sets) g (a : C ⊆ U.1) (c : i ∉ U.1) j :
      ∑ V with C ⊆ V.1 ∧ j ∉ V.1, e i U g j V = if j = i then g else 0 := by
    split_ifs with t
    · subst t; rw [sum_eq_single_of_mem U (by simp [a, c]) fun V _ hV => if_neg fun t => hV t.2, if_pos ⟨rfl, rfl⟩]
    · exact sum_eq_zero fun V _ => if_neg fun s => t s.1
  have col i (U : ρ.Sets) g (a : i ∈ W) (c : i ∉ U.1) (V : ρ.Sets) :
      ∑ j ∈ W \ V.1, e i U g j V = if V = U then g else 0 := by
    split_ifs with t
    · subst t; rw [sum_eq_single_of_mem i (by simp [a, c]) fun j _ hj => if_neg fun t => hj t.1, if_pos ⟨rfl, rfl⟩]
    · exact sum_eq_zero fun j _ => if_neg fun s => t s.2
  have shift i (hi : i ∈ W \ C) (g : G) : ∃ M : P → ρ.Sets → G,
      (∀ j, ∑ V with C ⊆ V.1 ∧ j ∉ V.1, M j V = (if j = i then g else 0) - if j = i₀ then g else 0) ∧
      ∀ V, ∑ j ∈ W \ V.1, M j V = 0 := by
    obtain ⟨U, a, c, c'⟩ := exists_hidden h hC (mem_sdiff.1 hi).2 (mem_sdiff.1 h₀).2
    refine ⟨e i U g - e i₀ U g, fun j => ?_, fun V => ?_⟩ <;> simp only [Pi.sub_apply, sum_sub_distrib]
    · rw [row i U g a c, row i₀ U g a c']
    · rw [col i U g (mem_sdiff.1 hi).1 c, col i₀ U g (mem_sdiff.1 h₀).1 c', sub_self]
  have move (U : ρ.Sets) (a : C ⊆ U.1) (g : G) : ∃ M : P → ρ.Sets → G,
      (∀ j, ∑ V with C ⊆ V.1 ∧ j ∉ V.1, M j V = if j = i₀ then g else 0) ∧
      ∀ V, ∑ j ∈ W \ V.1, M j V = if V = U then g else 0 := by
    obtain ⟨i, hi⟩ : (W \ U.1).Nonempty := sdiff_nonempty_of_card_lt_card (U.2.symm ▸ hW)
    obtain ⟨M, a', b'⟩ := shift i (sdiff_subset_sdiff Subset.rfl a hi) g
    refine ⟨e i U g - M, fun j => ?_, fun V => ?_⟩ <;> simp only [Pi.sub_apply, sum_sub_distrib]
    · rw [row i U g a (mem_sdiff.1 hi).2, a', sub_sub_cancel]
    · rw [col i U g (mem_sdiff.1 hi).1 (mem_sdiff.1 hi).2, b', sub_zero]
  choose! M₁ a₁ b₁ using fun i hi => shift i hi (r i)
  choose! M₂ a₂ b₂ using fun U a => move U a (b U)
  refine ⟨∑ i ∈ W \ C, M₁ i + ∑ U with C ⊆ U.1, M₂ U, fun j hj => ?_, fun V hV => ?_⟩ <;>
    simp only [Pi.add_apply, Finset.sum_apply, sum_add_distrib]
  · rw [sum_comm, sum_comm (t := {U : ρ.Sets | C ⊆ U.1}), sum_congr rfl fun i hi => a₁ i hi j,
      sum_congr rfl fun U hU => a₂ U (mem_filter.1 hU).2 j, sum_sub_distrib, sum_ite_eq, if_pos hj]
    by_cases t : j = i₀
    · simp only [if_pos t, total, sub_add_cancel]
    · simp [t]
  · rw [sum_comm, sum_comm (t := {U : ρ.Sets | C ⊆ U.1}), sum_congr rfl fun i hi => b₁ i hi V,
      sum_congr rfl fun U hU => b₂ U (mem_filter.1 hU).2 V, sum_ite_eq, if_pos (by simpa using hV)]
    simp

/-- The streams of honest pairs from t, and the others from κ. -/
abbrev pair (C : Finset P) (t κ : P → P → G) (i g : P) : G := if i ∉ C ∧ g ∉ C then t i g else κ i g
theorem pair_split (t κ : P → P → G) : pair C t κ = pair C 0 κ + pair C t 0 := by
  funext i g; simp only [pair, Pi.add_apply]; split_ifs <;> simp
theorem sum_pair (t κ : P → P → G) : ∑ i ∈ W \ C, pairs (pair C t κ) W i = ∑ i ∈ W \ C, pairs (pair C 0 κ) W i := by
  rw [pair_split t κ]
  simp only [pairs_add, sum_add_distrib]
  rw [add_eq_left, ← sum_pairs (pair C t 0) (W \ C)]
  refine sum_congr rfl fun i _ => ?_
  simp only [pairs_eq]
  exact (sum_subset sdiff_subset fun g a c => by
    have : g ∈ C := by simpa [a] using c
    simp [pair, this]).symm
theorem exists_pairs (κ : P → P → G) {g₀ : P} (h₀ : g₀ ∈ W \ C) (e : P → G) :
    ∃ t, ∀ i ∈ (W \ C).erase g₀, pairs (pair C t κ) W i = e i := by
  let d i := e i - pairs (pair C 0 κ) W i
  refine ⟨fun i g => if g = g₀ then d i else if i = g₀ then -d g else 0, fun i hi => ?_⟩
  obtain ⟨ne, hi⟩ := mem_erase.1 hi
  rw [pair_split, pairs_add, ← eq_sub_iff_add_eq', pairs_eq,
    sum_eq_single_of_mem g₀ (mem_sdiff.1 h₀).1 fun g _ hg => by simp [pair, hg, ne]]
  have a := (mem_sdiff.1 hi).2; have b := (mem_sdiff.1 h₀).2
  show _ = d i
  clear_value d
  rcases lt_or_gt_of_ne ne with t | t <;> simp [pair, a, b, t, t.not_gt, ne]
end PackedResponses.Proof
