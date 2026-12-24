import MoulinTables.Statement.Test
import MoulinCores.Proof.Verdict
import Common.Tools.Mean

/-! # From a threshold and the tail of the coin to the chance of a pass, on each row -/
noncomputable section
namespace MoulinTables
open Common Finset
open MoulinCores (bits)
open MoulinCores.Threshold (bits_nat bits_pos bits_pow chance_mono chance_le_one)
open scoped ENNReal

namespace Row
variable (r : Row)
/-- The verdict at the integer threshold `τ`. -/
def At (τ : ℤ) (E : ℕ × ℕ) : Prop := 0 ≤ ((E.1 - τ) / (2 ^ 22 / r.cells : ℕ) - r.k₀ - 1) % r.cells + r.k₀ - r.cells + 1 + E.2
theorem circle_pos : 0 < r.circle := by cases r <;> norm_num [circle, n, v₁, v₂, step₁, k₁, k₂]
theorem width_cast : ((2 ^ 22 / r.cells : ℕ) : ℝ) = 2 ^ 22 / r.cells := by cases r <;> norm_num [cells]
theorem cells_pos : (0 : ℝ) < r.cells := by cases r <;> norm_num [cells]
variable {r}
theorem At.le {τ : ℤ} {E : ℕ × ℕ} (h : r.At τ E) (hτ : τ ≤ (2 ^ 22 / r.cells * r.top : ℕ)) : τ ≤ r.total E := by
  cases r <;> simp only [At, total, top, cells, k₀] at * <;> omega
theorem At.of_le {τ : ℤ} {E : ℕ × ℕ} (h : τ ≤ r.total E) (hE : E.1 < 2 ^ 22 / r.cells) (hτ : τ ≤ (2 ^ 22 / r.cells * r.top : ℕ))
    (hτ' : -((2 ^ 22 / r.cells * r.k₀ : ℕ) : ℤ) ≤ τ) : r.At τ E := by
  cases r <;> simp only [At, total, top, cells, k₀] at * <;> omega
end Row

/-- The chance of a pass at one threshold. -/
theorem chance_at (h : CoinTail) (r : Row) {τ : ℤ} (hτ : τ ≤ (2 ^ 22 / r.cells * r.top : ℕ)) :
    let b := (r.coin.toOuterMeasure {E | r.At τ E}).toReal; let t := Real.exp (-(τ * r.circle / 2 ^ 22))
    b ≤ t * (1 + bits r.tailBits) ∧ (0 ≤ τ → t * (1 - bits r.tailBits) ≤ b) ∧
      (-((2 ^ 22 / r.cells * r.k₀ : ℕ) : ℤ) ≤ τ → τ ≤ 0 → b = 1) := by
  intro b t
  have ht : 0 < t := Real.exp_pos _
  have e0 := bits_pos r.tailBits
  have near (h0 : 0 ≤ τ) : |(r.coin.toOuterMeasure {E | τ ≤ r.total E}).toReal / t - 1| ≤ bits r.tailBits := by
    obtain ⟨y, rfl⟩ := Int.eq_ofNat_of_zero_le h0
    simpa only [t, Nat.cast_le, Int.cast_natCast] using (h r).2 y (by exact_mod_cast hτ)
  have up : b ≤ (r.coin.toOuterMeasure {E | τ ≤ r.total E}).toReal := chance_mono _ fun E _ hs => Row.At.le hs hτ
  have down (h0 : -((2 ^ 22 / r.cells * r.k₀ : ℕ) : ℤ) ≤ τ) : (r.coin.toOuterMeasure {E | τ ≤ r.total E}).toReal ≤ b :=
    chance_mono _ fun E hE hs => Row.At.of_le hs ((h r).1 E hE).1 hτ h0
  have one : b ≤ 1 := MoulinCores.Threshold.chance_real_le_one _ _
  refine ⟨?_, fun h0 => ?_, fun h0 h1 => le_antisymm one (le_trans ?_ (down h0))⟩
  · rcases le_total 0 τ with h0 | h0
    · have := (abs_le.1 (near h0)).2
      refine up.trans ?_
      rw [mul_comm, ← div_le_iff₀ ht]; linarith
    · have hy0 : (τ : ℝ) ≤ 0 := by exact_mod_cast h0
      have : 1 ≤ t := Real.one_le_exp (neg_nonneg.2 (div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg hy0 r.circle_pos.le) (by norm_num)))
      nlinarith
  · have := (abs_le.1 (near h0)).1
    refine le_trans ?_ (down (le_trans (neg_nonpos.2 (Int.natCast_nonneg _)) h0))
    rw [mul_comm, ← le_div_iff₀ ht]; linarith
  · rw [(r.coin.toOuterMeasure_apply_eq_one_iff {E | τ ≤ r.total E}).2 fun E _ => h1.trans (Int.natCast_nonneg _), ENNReal.toReal_one]

/-- **The last step of Lemma 5.** The threshold reads a hidden value through an error `X`, whose exponential has a mean in `[lo, hi]`. -/
theorem last_step (h : CoinTail) (r : Row) {Ω : Type} (p : PMF Ω) (τ : Ω → ℤ) (X : Ω → ℝ) {ω ω₀ θ ε lo hi : ℝ}
    (e : ∀ υ, τ υ * r.circle / 2 ^ 22 = r.level + ω - θ - X υ) (small : ∀ υ, |X υ| ≤ bits 15) (w0 : 0 ≤ ω) (w1 : ω ≤ ω₀)
    (low : .ofReal lo ≤ mean p fun υ => .ofReal (Real.exp (X υ))) (high : (mean p fun υ => .ofReal (Real.exp (X υ))) ≤ .ofReal hi)
    (h0 : 0 ≤ hi) (up : (1 + bits r.tailBits) * hi ≤ 1 + ε) (down : 1 - ε ≤ (1 - bits r.tailBits) * lo)
    (most : bits r.tailBits ≤ ε) (far : -r.farEnd ω₀ ≤ θ) :
    let rate := Real.exp (-r.level - ω)
    let b := (mean p fun υ => r.coin.toOuterMeasure {E | r.At (τ υ) E}).toReal
    b ≤ rate * Real.exp θ * (1 + ε) ∧ (θ ≤ r.level - bits 15 → rate * Real.exp θ * (1 - ε) ≤ b) ∧
      (r.level - bits 15 ≤ θ → θ ≤ r.topEnd → rate * Real.exp (r.level - bits 14) * (1 - ε) ≤ b) := by
  intro rate b
  have L0 := r.circle_pos
  have G0 := r.cells_pos
  have b14 : bits 14 = 1 / 2 ^ 14 := by exact_mod_cast bits_nat 14
  have b15 : bits 15 = 1 / 2 ^ 15 := by exact_mod_cast bits_nat 15
  have e0 := bits_pos r.tailBits
  have e1 : bits r.tailBits ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by cases r <;> norm_num [Row.tailBits])
  have X' (υ) := abs_le.1 (small υ)
  have scale {x y : ℝ} (hxy : x * r.circle / 2 ^ 22 ≤ y * r.circle / 2 ^ 22) : x ≤ y :=
    le_of_mul_le_mul_right ((div_le_div_iff_of_pos_right (by norm_num)).1 hxy) L0
  have hτ (υ) : τ υ ≤ (2 ^ 22 / r.cells * r.top : ℕ) := by
    have : (τ υ : ℝ) ≤ (2 ^ 22 / r.cells * r.top : ℕ) := scale (by
      rw [e, Nat.cast_mul, r.width_cast, show (2 : ℝ) ^ 22 / r.cells * r.top * r.circle / 2 ^ 22 = r.top * r.circle / r.cells by field_simp]
      rw [Row.farEnd] at far
      linarith [(X' υ).1])
    exact Int.cast_le (R := ℝ).1 (by rwa [Int.cast_natCast])
  have et (υ) : Real.exp (-(τ υ * r.circle / 2 ^ 22)) = rate * Real.exp θ * Real.exp (X υ) := by
    rw [e, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have pp : 0 < rate * Real.exp θ := by positivity
  have top (υ) : r.coin.toOuterMeasure {E | r.At (τ υ) E} ≠ ⊤ := ((chance_le_one _ _).trans_lt ENNReal.one_lt_top).ne
  have fin : (mean p fun υ => r.coin.toOuterMeasure {E | r.At (τ υ) E}) ≠ ⊤ := mean_ne_top _ fun _ => chance_le_one _ _
  have below {c : ℝ} (g : Ω → ℝ≥0∞) (hc : .ofReal c ≤ mean p g) (hg : ∀ υ, g υ ≤ r.coin.toOuterMeasure {E | r.At (τ υ) E}) : c ≤ b :=
    (ENNReal.ofReal_le_iff_le_toReal fin).1 (hc.trans (mean_mono _ fun υ _ => hg υ))
  refine ⟨?_, fun mid => ?_, fun mid hi' => ?_⟩
  · refine ENNReal.toReal_le_of_le_ofReal (by have := e0.le.trans most; positivity) ?_
    refine (mean_mono (g' := fun υ => .ofReal (rate * Real.exp θ * (1 + bits r.tailBits)) * .ofReal (Real.exp (X υ))) _
      fun υ _ => ?_).trans ?_
    · rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_toReal (top υ)]
      refine ENNReal.ofReal_le_ofReal ((chance_at h r (hτ υ)).1.trans_eq ?_)
      rw [et]; ring
    · rw [mean_mul]
      refine (mul_le_mul_right high _).trans ?_
      rw [← ENNReal.ofReal_mul (by positivity), mul_assoc]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left up pp.le)
  · refine below (fun υ => .ofReal (rate * Real.exp θ * (1 - bits r.tailBits)) * .ofReal (Real.exp (X υ))) ?_ fun υ => ?_
    · have : 0 ≤ rate * Real.exp θ * (1 - bits r.tailBits) := mul_nonneg pp.le (by linarith)
      rw [mean_mul]
      refine le_trans ?_ (mul_le_mul_right low _)
      rw [← ENNReal.ofReal_mul this, mul_assoc (rate * Real.exp θ)]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left down pp.le)
    · have t0 : 0 ≤ τ υ := by
        have : (0 : ℝ) ≤ τ υ := scale (by rw [e]; linarith [(X' υ).2])
        exact_mod_cast this
      rw [← ENNReal.ofReal_mul (mul_nonneg pp.le (by linarith))]
      refine ENNReal.ofReal_le_of_le_toReal (le_trans (le_of_eq ?_) ((chance_at h r (hτ υ)).2.1 t0))
      rw [et]; ring
  · refine below (fun _ => .ofReal (rate * Real.exp (r.level - bits 14) * (1 - ε))) (mean_const _ _).ge fun υ => ?_
    refine ENNReal.ofReal_le_of_le_toReal ?_
    have ec : rate * Real.exp (r.level - bits 14) = Real.exp (-ω - bits 14) := by rw [← Real.exp_add]; congr 1; ring
    have c0 := Real.exp_pos (-ω - bits 14)
    rw [ec]
    rcases le_total 0 (τ υ) with t0 | t0
    · refine le_trans ?_ ((chance_at h r (hτ υ)).2.1 t0)
      refine (mul_le_mul_of_nonneg_left (show 1 - ε ≤ 1 - bits r.tailBits by linarith) c0.le).trans
        (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (by linarith))
      rw [e]; linarith [(X' υ).1]
    · have : -((2 ^ 22 / r.cells * r.k₀ : ℕ) : ℝ) ≤ τ υ := scale (by
        rw [e, Nat.cast_mul, r.width_cast,
          show -((2 : ℝ) ^ 22 / r.cells * r.k₀) * r.circle / 2 ^ 22 = -(r.k₀ * r.circle / r.cells) by field_simp]
        rw [Row.topEnd] at hi'
        linarith [(X' υ).2])
      rw [(chance_at h r (hτ υ)).2.2 (Int.cast_le (R := ℝ).1 (by rwa [Int.cast_neg, Int.cast_natCast])) t0]
      have : Real.exp (-ω - bits 14) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      nlinarith

end MoulinTables
