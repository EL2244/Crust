import MoulinTables.Proof.Verdict.Threshold
import TwoRound.Proof.RoundingTail

/-! # Lemma 5 in three rounds -/
noncomputable section
namespace MoulinTables
open Common Finset
open MoulinCores (bits)
open MoulinCores.Threshold (bits_nat bits_pos bits_pow)
open scoped ENNReal
namespace Threshold

/-- The error of a scaled piece, times `P`. -/
theorem scaled_error (a υ : Fp) : (scaled (a, υ) : ℝ) - 2 ^ 22 * a.val / prime = TwoRound.roundErr prime (2 ^ 22) a.val 0 υ.val / prime := by
  have := prime_pos
  rw [TwoRound.roundErr, scaled, mul_comm (2 ^ 22) a.val, add_zero]
  generalize (a.val * 2 ^ 22 + υ.val) / prime = y
  push_cast
  field_simp
  ring
theorem scaled_abs (a υ : Fp) : |(scaled (a, υ) : ℝ) - 2 ^ 22 * a.val / prime| ≤ 1 := by
  have hP := prime_pos
  have h := TwoRound.roundErr_mem prime (2 ^ 22) a.val 0 (by norm_num [prime]) ⟨υ.val, υ.val_lt⟩
  have h' : (((a.val * 2 ^ 22 + 0) % prime : ℕ) : ℝ) ≤ prime := Nat.cast_le.2 (Nat.mod_lt _ (by norm_num [prime])).le
  have h0 : (0 : ℝ) ≤ ((a.val * 2 ^ 22 + 0) % prime : ℕ) := Nat.cast_nonneg _
  rw [scaled_error, abs_div, abs_of_pos hP, div_le_one hP, abs_le]
  exact ⟨by linarith [h.1], by linarith [h.2]⟩
/-- Jensen's inequality and Hoeffding's lemma for the error of a scaled piece. -/
theorem scaled_moment (a : Fp) (t : ℝ) : let g (υ : Fp) : ℝ≥0∞ := .ofReal (Real.exp (t * ((scaled (a, υ) : ℝ) - 2 ^ 22 * a.val / prime)))
    1 ≤ mean (unif Fp) g ∧ mean (unif Fp) g ≤ .ofReal (Real.exp (t ^ 2 / 8)) := by
  intro g
  have hP := prime_pos
  have sum (f : ℕ → ℝ) : ∑ υ : Fp, f υ.val = ∑ U : Fin prime, f U.val := rfl
  have e : mean (unif Fp) g = .ofReal ((∑ U : Fin prime, Real.exp (t / prime * TwoRound.roundErr prime (2 ^ 22) a.val 0 U)) / prime) := by
    rw [mean_unif, ZMod.card, ← ENNReal.ofReal_sum_of_nonneg fun _ _ => (Real.exp_pos _).le, ENNReal.ofReal_div_of_pos hP,
      ENNReal.ofReal_natCast, ← sum fun U => Real.exp (t / prime * TwoRound.roundErr prime (2 ^ 22) a.val 0 U)]
    simp only [scaled_error]
    simp only [div_mul_eq_mul_div, mul_div_assoc]
  rw [e]
  refine ⟨ENNReal.one_le_ofReal.2 ?_, ENNReal.ofReal_le_ofReal ((TwoRound.mgf_round' prime (2 ^ 22) a.val 0 (t / prime)).trans_eq ?_)⟩
  · rw [one_le_div hP]
    refine le_trans (le_of_eq ?_) (sum_le_sum fun U _ => Real.add_one_le_exp _)
    rw [sum_add_distrib, ← mul_sum, TwoRound.roundErr_sum _ _ _ _ (by norm_num [prime])]
    simp
  · rw [div_pow, div_mul_cancel₀ _ (by positivity)]

theorem circle_le : Row.three.circle ≤ 1.49 := by norm_num [Row.circle, Row.n, Row.v₁, Row.v₂, Row.step₁, Row.k₁, Row.k₂]
theorem tail_le : bits Row.three.tailBits ≤ 7.51e-14 := by
  refine le_of_pow_le_pow_left₀ (n := 5) (by norm_num) (by norm_num) ?_
  rw [bits_pow, show Row.three.tailBits * (5 : ℕ) = (218 : ℕ) by norm_num [Row.tailBits], bits_nat]
  norm_num
theorem le_test : 1.72e-13 ≤ bits Row.three.testBits := by
  refine le_of_pow_le_pow_left₀ (n := 5) (by norm_num) (bits_pos _).le ?_
  rw [bits_pow, show Row.three.testBits * (5 : ℕ) = (212 : ℕ) by norm_num [Row.testBits], bits_nat]
  norm_num
theorem exp_near {x : ℝ} (h : |x| ≤ 9e-14) : 1 - 9e-14 ≤ Real.exp x ∧ Real.exp x ≤ 1 + 9.1e-14 := by
  have h1 := Real.abs_exp_sub_one_sub_id_le (x := x) (h.trans (by norm_num))
  have h2 : x ^ 2 ≤ 1e-24 := by rw [← sq_abs]; nlinarith [abs_nonneg x]
  have := Real.add_one_le_exp x
  rw [abs_le] at h h1
  constructor <;> linarith
end Threshold
open Threshold

theorem verdict (h : CoinTail) (k : KnownErrors) : Verdict := by
  intro m s c n φ a _ hc hν small hn r D rate θ ε b
  obtain ⟨M, δ, hδ, e⟩ := threshold s hc n φ a hν hn D rfl
  have L0 : 0 < r.circle := r.circle_pos
  have L1 : r.circle ≤ 1.49 := circle_le
  have known := abs_le.1 ((k m).2 n.toCover φ c hc small)
  have g0 := Int.le_ceil (128 * ((D.val : ℝ) / prime + lead m))
  have g1 := Int.ceil_lt_add_one (128 * ((D.val : ℝ) / prime + lead m))
  set ω : ℝ := r.circle * (index m D / 128 - D.val / prime + knownError n.toCover φ c) - r.level with hω
  have hr : rate = Real.exp (-r.level - ω) := by rw [hω]; exact congrArg Real.exp (by ring)
  have split : ω = margin m + r.circle * (index m D / 128 - D.val / prime - lead m) + r.circle * knownError n.toCover φ c := by
    rw [hω, margin]; ring
  have k0 : -margin m ≤ r.circle * knownError n.toCover φ c := by
    have := mul_le_mul_of_nonneg_left known.1 L0.le
    rwa [mul_neg, mul_div_cancel₀ _ L0.ne'] at this
  have k1 : r.circle * knownError n.toCover φ c ≤ margin m := by
    have := mul_le_mul_of_nonneg_left known.2 L0.le
    rwa [mul_div_cancel₀ _ L0.ne'] at this
  have w0 : 0 ≤ ω := by
    have : 0 ≤ r.circle * (index m D / 128 - D.val / prime - lead m) := mul_nonneg L0.le (by rw [index]; linarith)
    linarith
  have w1 : ω ≤ widest m := by
    have : r.circle * (index m D / 128 - D.val / prime - lead m) ≤ r.circle * (1 / 128) :=
      mul_le_mul_of_nonneg_left (by rw [index]; linarith) L0.le
    rw [widest]; linarith
  refine ⟨⟨by rw [hr]; exact Real.exp_le_exp.2 (by linarith), by rw [hr]; exact Real.exp_le_exp.2 (by linarith)⟩, fun far => ?_⟩
  set τ : Fp → ℤ := fun υ => (2 ^ 22 / Row.three.cells : ℕ) * index m D -
    (φ.reply.val + (∑ U, scaled (φ.known U) + scaled (a, υ)) : ℕ) - 2 ^ 22 * M with hτ
  have hb : b = (mean (unif Fp) fun υ => r.coin.toOuterMeasure {E | r.At (τ υ) E}).toReal := by
    simp only [b, ← mean_ind, mean_bind', mean_pure', passes_iff _ _ _ M]
    rfl
  have hd : |r.circle * δ| ≤ 7.3e-14 := by rw [abs_mul, abs_of_pos L0]; nlinarith [abs_nonneg δ]
  have hd' := abs_le.1 hd
  obtain ⟨m0, m1⟩ := scaled_moment a (r.circle / 2 ^ 22)
  have t0 := bits_pos r.tailBits
  have t1 : bits r.tailBits ≤ 7.51e-14 := tail_le
  have t2 : 1.72e-13 ≤ ε := le_test
  have prod (υ : Fp) : ENNReal.ofReal (Real.exp (r.circle / 2 ^ 22 * ((scaled (a, υ) : ℝ) - 2 ^ 22 * a.val / prime) - r.circle * δ)) =
      .ofReal (Real.exp (-(r.circle * δ))) * .ofReal (Real.exp (r.circle / 2 ^ 22 * ((scaled (a, υ) : ℝ) - 2 ^ 22 * a.val / prime))) := by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, neg_add_eq_sub]
  have sq : 0 ≤ (r.circle / 2 ^ 22) ^ 2 / 8 ∧ (r.circle / 2 ^ 22) ^ 2 / 8 ≤ 1.6e-14 := ⟨by positivity, by nlinarith⟩
  rw [hb, hr]
  refine last_step h r (unif Fp) τ (fun υ => r.circle / 2 ^ 22 * ((scaled (a, υ) : ℝ) - 2 ^ 22 * a.val / prime) - r.circle * δ)
    (lo := 1 - 9e-14) (hi := 1 + 9.1e-14) (fun υ => ?_) (fun υ => ?_) w0 w1 ?_ ?_ (by norm_num) (by nlinarith) (by nlinarith) (by linarith) far
  · rw [mul_div_right_comm, e υ, hω]
    change _ = _ - logRatio .three (shift c s) n.x - _
    change (_ - _ / r.circle - _ + _) * _ = _
    field_simp
    ring
  · have := scaled_abs a υ
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_pos (by positivity), show bits 15 = 1 / 2 ^ 15 by exact_mod_cast bits_nat 15]
    have : r.circle / 2 ^ 22 * |(scaled (a, υ) : ℝ) - 2 ^ 22 * a.val / prime| ≤ 1.49 / 2 ^ 22 * 1 := by gcongr
    linarith
  · simp only [prod, mean_mul]
    exact (ENNReal.ofReal_le_ofReal (exp_near (by rw [abs_neg]; linarith)).1).trans (le_mul_of_one_le_right' m0)
  · simp only [prod, mean_mul]
    refine (mul_le_mul_right m1 _).trans ?_
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    exact ENNReal.ofReal_le_ofReal (exp_near (abs_le.2 ⟨by linarith [sq.1], by linarith [sq.2]⟩)).2

end MoulinTables
