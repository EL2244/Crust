import Graupel.Reshare.Witness.RatesSpec
/-! # Graupel across resharing: the size of the terms on ML-KEM, proved -/
noncomputable section
namespace Graupel.Reshare.Rates
open Classical Finset Common Common.Threshold
variable {E : Evaluator} {L : Line} {kem : Kem}

theorem nonneg (ρ : Rates kem) : 0 ≤ ρ.δ ∧ 0 ≤ ρ.δ' ∧ 0 ≤ ρ.γ :=
  let ⟨k, hk⟩ := kem.keygen.support_nonempty
  ⟨le_trans ENNReal.toReal_nonneg ρ.mean, le_trans ENNReal.toReal_nonneg (ρ.worst k hk),
    le_trans ENNReal.toReal_nonneg (ρ.spread k hk (kem.encaps k.1 0).1)⟩
theorem floor (F : Prims E L kem.CT) (C moment) (A : Adversary F) (ρ : Rates kem) (cap) :
    min (∑ s, cap s * ρ.δ) ((2 ^ 40 : ℕ) * ρ.δ') + ((2 ^ 40 : ℕ) : ℝ) ^ 2 * ρ.γ ≤ outerCca F C moment A ρ cap := by
  have c : 0 ≤ collision F ((toCollision F C).run A ()) := ENNReal.toReal_nonneg
  have p : 0 ≤ ∑ level ∈ ({1, 2, 4, 5, 6} : Finset ℕ), advantage (prfs F) ((toPrf F C level).run (caller F C moment A) ()) :=
    sum_nonneg fun _ _ => abs_nonneg _
  have s : 0 ≤ ∑ s, ∑ j ∈ range (cap s), (|kem.cca ((toCca s j).run (kemCaller F C moment A))| + ((2 ^ 40 : ℕ) : ℝ) * ρ.γ) :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => add_nonneg (abs_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (nonneg ρ).2.2)
  unfold outerCca rungs
  linarith
theorem grows : Grows := fun k => by
  have count : ∑ s, most (L := full k) ∅ s = (k + 1) * 2 ^ 39 := by
    have : ∀ s : Seat (full k), most (L := full k) ∅ s = 2 ^ 32 := fun s => if_pos ⟨notMem_empty _, s.2.2⟩
    simp only [this, sum_const, card_univ, smul_eq_mul]
    show Fintype.card (Fin (k + 1) × Fin 128) * 2 ^ 32 = _
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; ring
  refine ⟨⟨?_, fun r => by simp [full]⟩, count, fun E kem F moment A ρ one => le_trans ?_ (floor F ∅ moment A ρ _)⟩
  · rw [show bad (L := full k) ∅ 0 = ∅ from eq_empty_of_forall_notMem fun j h =>
      let ⟨_, _, hp⟩ := (mem_filter.1 h).2; notMem_empty _ hp]
    simp [full]
  · rw [← sum_mul, ← Nat.cast_sum, count, one]
    exact le_add_of_le_of_nonneg (by push_cast; rw [mul_one]; norm_num) (mul_nonneg (sq_nonneg _) (nonneg ρ).2.2)
theorem figures : Figures := by
  have m (n : ℕ) (x : ℝ) : (2 : ℝ) ^ n * 2 ^ x = 2 ^ ((n : ℝ) + x) := by rw [Real.rpow_add two_pos, Real.rpow_natCast]
  refine ⟨?_, ?_, ?_⟩
  · rw [show (2 : ℝ) * 2 ^ 39 = 2 ^ 40 by norm_num, m]; norm_num
  · rw [show (32 : ℝ) * 2 ^ 39 = 2 ^ 44 by norm_num, m]; exact Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by norm_num)
  · rw [show (2 : ℝ) ^ 24 * 2 ^ 39 = 2 ^ 63 by norm_num, m]; norm_num
theorem void : Void := fun _ _ _ F C moment A ρ cap big => by
  obtain ⟨a, b, -⟩ := nonneg ρ
  refine le_trans (le_add_of_nonneg_of_le (le_min (sum_nonneg fun _ _ => by positivity) (by positivity)) ?_) (floor F C moment A ρ cap)
  exact le_trans (by norm_num) (mul_le_mul_of_nonneg_left big (sq_nonneg _))
/-- The capsule is the key. -/
abbrev clear : Kem := ⟨Unit, Unit, Key, PMF.pure ((), ()), fun _ u => (u, u), fun _ c => c, fun _ => []⟩
set_option exponentiation.threshold 600 in
theorem met : Met := ⟨clear, ⟨0, 0, 1 / 2 ^ 256, by unfold Kem.Fails odds clear; simp, fun k _ => by unfold odds clear; simp,
  fun k _ (c : Key) => by unfold odds clear; simp; norm_num⟩, rfl, rfl, rfl⟩
theorem claims : Claims := ⟨grows, figures, void, met⟩
end Graupel.Reshare.Rates
