import MoulinTables.Proof.Moment.Program
import MoulinTables.Proof.Moment.Defs
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

/-! # What the program bounds -/
noncomputable section
namespace MoulinTables.Moment
open Finset Real MeasureTheory
open scoped ENNReal
set_option exponentiation.threshold 1000

theorem force_eq {α : Type} (x : ℕ) (k : ℕ → α) : force x k = k x := by cases x <;> rfl
theorem forceI_eq {α : Type} (x : ℤ) (k : ℤ → α) : forceI x k = k x := by cases x <;> simp only [forceI, force_eq]
theorem forceL_eq {α : Type} : ∀ (l : List ℤ) (k : List ℤ → α), forceL l k = k l
  | [], _ => rfl
  | a :: l, k => by rw [forceL, forceI_eq, forceL_eq l]
theorem forceN_eq {α : Type} : ∀ (l : List ℕ) (k : List ℕ → α), forceN l k = k l
  | [], _ => rfl
  | a :: l, k => by rw [forceN, force_eq, forceN_eq l]
/-- The unit, as a real number. -/
def U : ℝ := 2 ^ 320
theorem U_pos : 0 < U := by unfold U; positivity
theorem one_cast : (one : ℝ) = U := by rw [one, U, Nat.cast_pow, Nat.cast_ofNat]
theorem le_div_succ (a d : ℕ) (hd : 0 < d) : (a : ℝ) / d ≤ (a / d + 1 : ℕ) := by
  rw [div_le_iff₀ (by exact_mod_cast hd)]
  exact_mod_cast (Nat.lt_div_mul_add hd (a := a)).le.trans (by rw [add_mul, one_mul])

/-- The value of a polynomial, low coefficients first. -/
def ev : List ℤ → ℝ → ℝ | [], _ => 0 | a :: l, η => a + η * ev l η
/-- The excess of the power 256 over its tangent at 1. -/
def bend (l : ℝ) : ℝ := l ^ 256 - 1 - 256 * (l - 1)
/-- The excess over the square of the distance to 1. -/
def phi (y : ℝ) : ℝ := ∑ j ∈ range 255, (255 - j : ℝ) * y ^ j

namespace Setup
variable (S : Setup)
def a₁ : ℝ := S.a₁n / S.a₁d
def a₂ : ℝ := S.a₂n / S.a₂d
def c : ℝ := S.cn / S.cd
/-- Weights within the factor `1 ± 2^-250` of the masses. -/
def Near (μ : ℤ → ℝ) : Prop := ∀ x, |μ x - massOf S.masses S.bits x| ≤ massOf S.masses S.bits x / 2 ^ 250
/-- The smoothed table over its envelope. -/
def ripple (μ : ℤ → ℝ) (m : ℝ) : ℝ := ∑ x ∈ Icc (-S.last : ℤ) S.last, μ x * exp (S.a₁ * x ^ 2 - S.a₂ * (x - m) ^ 2)
/-- The cost of the shift `δ` at the point `m`. -/
def cost (μ : ℤ → ℝ) (δ m : ℝ) : ℝ := exp (-(S.c * m ^ 2)) * S.ripple μ m * bend (S.ripple μ (m - δ) / S.ripple μ m)
/-- The largest cost within one spacing of the grid to the left. -/
def peak (μ : ℤ → ℝ) (δ t : ℝ) : ℝ≥0∞ := ⨆ m ∈ Set.Icc (t - S.gap / 2 ^ 14) t, .ofReal (S.cost μ δ m)
/-- The sizes that the program needs. -/
def Ok : Prop := 0 < S.a₁d ∧ 0 < S.a₂d ∧ 0 < S.cd ∧ S.a₂n ≤ S.a₂d ∧ S.wide ≤ S.left + 1024 ∧ ∀ s ∈ S.spans, 0 < s.n₀ ∧ 0 < s.d ∧ 0 < s.mid ∧
  s.mid * s.d ≤ s.n₀ * 2 ^ 14 + s.rad * s.d ∧ s.n₁ * 2 ^ 14 ≤ (s.mid + s.rad) * s.d ∧ S.left + S.gap + s.mid + s.rad ≤ 1024
instance : Decidable S.Ok := by unfold Ok; infer_instance
/-- The polynomial `a` gives the smoothed table around the centre `j`, up to `E`. -/
def Models (j : ℤ) (a : List ℤ) (E : ℕ) : Prop := a.length = 12 ∧ ∀ μ, S.Near μ → ∀ η : ℝ, |η| ≤ 1 →
  |U * S.ripple μ (j / 2 ^ 14 + η / 16) - ev a η| ≤ E
/-- The cost over `I` is at most `δ² T_i 2^-200` for each shift `δ` of the range `i`. -/
def Covers (I : Set ℝ) (T : List ℕ) : Prop := List.Forall₂ (fun (s : Span) (k : ℕ) => ∀ μ, S.Near μ → ∀ δ : ℝ, (s.n₀ : ℝ) / s.d ≤ δ →
  δ ≤ s.n₁ / s.d → ∫⁻ t in I, S.peak μ δ t ≤ .ofReal (δ ^ 2 * k / 2 ^ 200)) S.spans T
end Setup

/-! ## The parts -/
def ExpSound : Prop := ∀ p n d : ℕ, 0 < d → lower p n d ≤ U * exp ((p - n) / d) ∧ (fits p n d = true → U * exp ((p - n) / d) ≤ upper p n d)
def WeightSound : Prop := ∀ (S : Setup) (i X out : ℕ) (k : ℕ → ℕ → Bool), S.Ok → S.weight i X out k = true → ∃ lo hi : ℕ, k lo hi = true ∧
  ∀ μ, S.Near μ → let w := U * (μ (i - S.last) * exp (S.a₁ * ((i : ℝ) - S.last) ^ 2 - S.a₂ * (X / 2 ^ 14) ^ 2)); lo ≤ w ∧ w ≤ hi
def PhiSound : Prop := (∀ l, bend l = (l - 1) ^ 2 * phi l) ∧ ∀ (X : ℤ) (l : ℝ), 0 ≤ l → l ≤ 1 + X / 2 ^ 128 → phi l ≤ phiHi X
def ModelSound : Prop := ∀ (S : Setup) (j : ℤ) (k : List ℤ → ℕ → Bool), S.Ok → S.model j k = true → ∃ a E, k a E = true ∧ S.Models j a E
/-- A run that passes covers its cells. -/
def RunSound : Prop := ∀ (S : Setup) (v n : ℕ) (t : ℤ) (T : List ℕ), S.Ok → 0 < v → 2 * v ∣ S.wide → T.length = S.spans.length →
  S.run v T n t (S.spans.map fun _ => 0) = true → S.Covers (Set.Ico (t / 2 ^ 14) ((t + n * S.wide) / 2 ^ 14)) T

end MoulinTables.Moment
