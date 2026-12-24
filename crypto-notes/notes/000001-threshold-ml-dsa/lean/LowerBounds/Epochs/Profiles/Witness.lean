import LowerBounds.Epochs.Profiles.Main
import LowerBounds.Epochs.Witness.Plays
/-! # A witness and a control for profiles at 17 of 25 -/
noncomputable section
namespace LowerBounds.Epochs.Profiles.Witness
open Finset LowerBounds.Epochs.Witness
open LowerBounds.Looks (Sets)
open scoped BigOperators

/-- **Witness.** Some scheme bears one epoch at 16 reads and three at 8, in each order, with parts of squared length under 2.72. -/
theorem met : ∃ (n : ℕ) (X : Scheme (EuclideanSpace ℝ (Fin n)) (fun _ : Fin 4 => 25) fun _ => 17),
    Keeps X (beside 3 8) ∧ ∀ e, X.size e < 2.72 := by
  obtain ⟨n, X, -, h1, -, h2⟩ := attained 4 25 17 (beside 3 8) (by decide) (by decide) (by decide)
  exact ⟨n, X, h1, fun e => (size_eq X (by norm_num) (by norm_num) (h2 e)).trans_lt
    (by linarith [(abs_lt.1 (table.1 3 8 2.71 (by simp))).2])⟩

/-- **Witness.** Over 20 epochs, one epoch at 16 reads asks under 2.22 and twenty at 8 under 1.9. Some scheme bears both profiles, and each
scheme that does has a mean over 2.53. -/
theorem gains : value 25 17 (total 25 17 (beside 19 0)) < 2.22 ∧ value 25 17 (total 25 17 fun _ : Fin 20 => 8) < 1.9 ∧
    (∃ (n : ℕ) (X : Scheme (EuclideanSpace ℝ (Fin n)) (fun _ : Fin 20 => 25) fun _ => 17), Keeps X (beside 19 0) ∧ Keeps X fun _ => 8) ∧
    ∀ (H : Type) [SeminormedAddCommGroup H] [InnerProductSpace ℝ H] (X : Scheme H (fun _ : Fin 20 => 25) fun _ => 17),
      Keeps X (beside 19 0) → Keeps X (fun _ => 8) → 2.53 < 𝔼 e, X.size e := by
  have all : ∀ k ∈ Icc 1 12, total 25 17 (fun _ : Fin 20 => 8) k = (20 * t17_8.square k : ℚ) := fun k hk => by simp [total, sq8 k hk]
  refine ⟨?_, ?_, ?_, fun H _ _ X h1 h2 => ?_⟩
  · have := (Roots.value (L := [0, 3880570, 2567180, 1946523, 1551263, 1262349, 1033217, 841220, 673710, 522875]) (lo := 2) (hi := 2.22)
      (by decide +kernel) (at0 19)).2
    norm_num at this ⊢; exact this
  · have := (Roots.value (L := [0, 8928783, 2853261, 967519, 313047, 91213, 22509, 4280, 511, 0]) (lo := 1) (hi := 1.9)
      (by decide +kernel) all).2
    norm_num at this ⊢; exact this
  · obtain ⟨n, X, -, -, -, h⟩ := exists_best (N := 25) (T := 17) (beside 19 8) (by decide) (by decide) (by decide)
    have c : ∀ k ∈ Icc 1 12, 0 ≤ t17_8.square k ∧ t17_8.square k ≤ t17_16.square k := by decide +kernel
    refine ⟨n, X, h _ (fun _ => ⟨0, ?_⟩) (sum_le_sum fun k hk => ?_), h _ (fun _ => ⟨0, by decide⟩) (sum_le_sum fun k hk => ?_)⟩
    · decide +revert
    all_goals refine le_trans (div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)) Real.div_sqrt.le
    · rw [at0 19 k hk, at8 19 k hk]; exact Rat.cast_le.2 (by push_cast; linarith [(c k hk).1])
    · rw [all k hk, at8 19 k hk]; exact Rat.cast_le.2 (by push_cast; linarith [(c k hk).2])
  · have a := mixed H 20 25 17 2 ![beside 19 0, fun _ => 8] (fun _ => 1 / 2) X (by decide) (by decide) (by decide) (by simp)
      (by norm_num) (Fin.forall_fin_two.2 ⟨h1, h2⟩)
    have := (Roots.value (q := fun k => 1 / 2 * t17_16.square k + 1 / 2 * (20 * t17_8.square k))
      (L := [0, 6884112, 2713992, 1537050, 1119021, 894943, 730768, 594840, 476385, 369729]) (lo := 2.53) (hi := 3) (by decide +kernel)
      (m := fun k => ∑ j : Fin 2, 1 / 2 * total 25 17 (![beside 19 0, fun _ => 8] j) k) fun k hk => by
        simp [Fin.sum_univ_two, at0 19 k hk, all k hk]).1
    refine lt_of_lt_of_le ?_ a
    norm_num at this ⊢; exact this

/-- **Control.** If the reader must take its 16 parties in the first of two epochs and none in the second, the mean over both epochs falls
under 1.2, where the bound for both orders is over 2.2. -/
theorem fixedOrder : 2.2 < value 25 17 (total 25 17 (beside 1 0)) ∧
    ∃ (n : ℕ) (X : Scheme (EuclideanSpace ℝ (Fin n)) (fun _ : Fin 2 => 25) fun _ => 17),
      (∀ u : Reader (fun _ => 25) (beside 1 0), 1 ≤ X.error u) ∧ 𝔼 e, X.size e < 1.2 := by
  constructor
  · have := (abs_lt.1 (table.1 7 0 2.21 (by simp))).1
    rw [value, sum_congr rfl fun k hk => congrArg _ ((at0 7 k hk).trans (at0 1 k hk).symm)] at this
    rw [value]
    linarith
  have z : G 25 17 (beside 1 0 1) = 0 := (G_eq_zero (by decide) (by decide)).2 rfl
  obtain ⟨n, X, -, h1, -, h2⟩ := Epochs.attained.1 2 (fun _ => 25) (fun _ => 17) (beside 1 0) 0.04 ![0.96, 0] (by unfold Sized; decide)
    ⟨by norm_num, Fin.forall_fin_two.2 ⟨by norm_num, le_rfl, fun _ => z⟩, by norm_num [Fin.sum_univ_two]⟩
  have a : G 25 17 (beside 1 0 0) ≤ _ := (Real.sqrt_le_iff.1 (t17_16.between ok17_16).2).2
  refine ⟨n, X, h1, ?_⟩
  rw [Fintype.expect_eq_sum_div_card, Fin.sum_univ_two, size_eq X (by norm_num) (by norm_num) (h2 0),
    size_eq X (by norm_num) (by norm_num) (h2 1), z]
  norm_num at a ⊢
  linarith

/-- **Control.** A sharing that is never refreshed does not bear eight epochs at eight reads. -/
theorem kept {H : Type} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H] (X : Scheme H (fun _ : Fin 8 => 25) fun _ => 17)
    (same : ∀ e, X.part e = X.part 0) : ¬ Keeps X fun _ => 8 := fun h => by
  let u : Fin 8 → Sets 25 8 := fun e =>
    if e = 0 then ⟨{0, 1, 2, 3, 4, 5, 6, 7}, by decide⟩ else if e = 1 then ⟨{8, 9, 10, 11, 12, 13, 14, 15}, by decide⟩
    else ⟨{16, 17, 18, 19, 20, 21, 22, 23}, by decide⟩
  let S : Sets 25 17 := ⟨{0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16}, by decide⟩
  have c : ∀ i ∈ S.1, ∃ e, i ∈ (u e).1 := by decide
  have m : X.key ∈ Submodule.span ℝ (X.seen (r := fun _ => 8) u) := by
    rw [← sub_add_cancel X.key (∑ i ∈ S.1, X.part 0 S i)]
    refine add_mem (Submodule.subset_span ⟨0, S, Or.inr rfl⟩) (sum_mem fun i hi => Submodule.subset_span ?_)
    obtain ⟨e, he⟩ := c i hi
    exact ⟨e, S, Or.inl ⟨i, mem_inter.2 ⟨hi, he⟩, by rw [same e]⟩⟩
  exact absurd ((h 1 u).trans_eq (Metric.infDist_zero_of_mem m)) (by norm_num)

end LowerBounds.Epochs.Profiles.Witness
