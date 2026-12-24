import Sylvanite.Proof.Math.Renyi.Keygen
import Sylvanite.Proof.Math.Privacy.Close
import Sylvanite.Proof.Math.Sample.Prob
import Sylvanite.Proof.Math.Projection.Main
/-!
# The loss as a number

`lossOk` is a check on rationals. When it passes, an event of probability `ε ≥ 2 ^ (-L)` for
the simulator has probability at most `c * ε` for one real attempt.
-/

namespace Sylvanite.Math.Renyi

open ENNReal Projection Privacy PMF

/-- `D` gives every test in [0, 1] at most `C` times its mean under `D₀`, plus `δ`. -/
def Approx {α} (C δ : ℝ≥0∞) (D D₀ : PMF α) : Prop :=
  ∀ g : α → ℝ≥0∞, (∀ a, g a ≤ 1) → Ex D g ≤ C * Ex D₀ g + δ

theorem Approx.of_dom {α} {C δ : ℝ≥0∞} {D D₀ : PMF α} (h : Sample.Dom C δ D D₀) :
    Approx C δ D D₀ := fun _ hg => h.tsum_le hg

/-- With `x` an upper bound on `π a (a - 1) F2 / σ²`: `x < 1` and
`4 ^ L ≤ c ^ (2a) (1 - x) ^ k`. Here `σ2` is a lower bound on `σ²`. -/
def lossOk (k a L : ℕ) (σ2 F2 c : ℚ) : Bool :=
  let x : ℚ := 3141593 / 1000000 * a * (a - 1) / σ2 * F2
  1 ≤ a && 0 < σ2 && 0 ≤ F2 && 0 ≤ c && x < 1 && 4 ^ L ≤ c ^ (2 * a) * (1 - x) ^ k

theorem lossOk_spec {k a L : ℕ} {σ2 F2 c : ℚ} (h : lossOk k a L σ2 F2 c = true) {σ : ℝ}
    (hσ : (σ2 : ℝ) ≤ σ ^ 2) :
    1 ≤ a ∧ Real.pi * a * (a - 1) / σ ^ 2 * F2 < 1 ∧
      maskMoment k a σ F2 * 2 ^ L ≤ ENNReal.ofReal c ^ a := by
  simp only [lossOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨ha, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩ := h
  have ha' : (0 : ℝ) ≤ a - 1 := by
    have : (1 : ℝ) ≤ a := by exact_mod_cast ha
    linarith
  have h1' : (0 : ℝ) < σ2 := by exact_mod_cast h1
  have h2' : (0 : ℝ) ≤ F2 := by exact_mod_cast h2
  have h3' : (0 : ℝ) ≤ c := by exact_mod_cast h3
  have h4' : (3141593 / 1000000 * a * (a - 1) / σ2 * F2 : ℝ) < 1 := by
    have := (Rat.cast_lt (K := ℝ)).2 h4
    push_cast at this; exact this
  have h5' : (4 : ℝ) ^ L ≤
      (c : ℝ) ^ (2 * a) * (1 - 3141593 / 1000000 * a * (a - 1) / σ2 * F2 : ℝ) ^ k := by
    have := (Rat.cast_le (K := ℝ)).2 h5
    push_cast at this; exact this
  have hx : Real.pi * a * (a - 1) / σ ^ 2 * F2 ≤ 3141593 / 1000000 * a * (a - 1) / σ2 * F2 := by
    have := Real.pi_lt_d6
    gcongr
    linarith
  refine ⟨ha, hx.trans_lt h4', ?_⟩
  set x := Real.pi * a * (a - 1) / σ ^ 2 * F2
  have hx1 : 0 < 1 - x := by linarith
  have hs : 0 < √(1 - x) := Real.sqrt_pos.2 hx1
  have key : (1 / √(1 - x)) ^ k * 2 ^ L ≤ (c : ℝ) ^ a := by
    rw [one_div_pow, one_div_mul_eq_div, div_le_iff₀ (by positivity)]
    refine le_of_sq_le_sq ?_ (by positivity)
    calc ((2 : ℝ) ^ L) ^ 2 = 4 ^ L := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      _ ≤ _ := h5'
      _ ≤ (c : ℝ) ^ (2 * a) * (1 - x) ^ k := by gcongr
      _ = _ := by
        rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm k, pow_mul _ 2 k, Real.sq_sqrt hx1.le,
          mul_comm a]
  have := ENNReal.ofReal_le_ofReal key
  rwa [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2),
    ENNReal.ofReal_pow h3', ENNReal.ofReal_ofNat] at this

theorem le_mul_max {a L : ℕ} (ha : 1 ≤ a) {p M q c : ℝ≥0∞} (h : p ^ a ≤ M * q ^ (a - 1))
    (hM : M * 2 ^ L ≤ c ^ a) : p ≤ c * max q (2 ^ L)⁻¹ := by
  obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
  refine (ENNReal.pow_le_pow_left_iff (n := b + 1) (by omega)).1 (h.trans ?_)
  have h2 : (2 : ℝ≥0∞) ^ L * (2 ^ L)⁻¹ = 1 := ENNReal.mul_inv_cancel (by simp) (by simp)
  calc M * q ^ b = M * 2 ^ L * (q ^ b * (2 ^ L)⁻¹) := by
        rw [mul_comm (q ^ b), mul_assoc, ← mul_assoc (2 ^ L), h2, one_mul]
    _ ≤ c ^ (b + 1) * (max q (2 ^ L)⁻¹ ^ b * max q (2 ^ L)⁻¹) := by
        gcongr <;> simp
    _ = _ := by rw [mul_pow, pow_succ (max _ _)]

variable {Ω ι κ Key : Type} [Fintype Ω] [Nonempty Ω] [Fintype ι] [DecidableEq ι] [Fintype κ]
  [DecidableEq κ] {e : Ω → ℤ}

/-- Sample figures (deviation 7412.46, so width² = 2π · 7412.46²): under 3.4 bits
at 2^-200. -/
example : lossOk 288 100 200 345226000 5200 (21 / 2) = true := by decide +kernel

/-- A loss claimed too small is refused. -/
example : lossOk 288 100 200 345226000 5200 9 = false := by decide +kernel

end Sylvanite.Math.Renyi
