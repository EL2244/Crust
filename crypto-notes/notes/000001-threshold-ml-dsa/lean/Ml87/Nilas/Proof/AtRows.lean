import Ml87.Nilas.Statement.Rows
import Ml87.ShortLived.Proof.AtRows
import Ml87.Common.Tools.Calls
-- A copy of `Nilas.Proof.AtRows` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # Numbers for the bounds at the rows -/
set_option exponentiation.threshold 1100
noncomputable section
namespace Nilas.Rows
open Common ShortLived ShortLived.Rows Finset Real

/-- Stock ML-DSA-87 makes at most `2 L + 4` calls of `H` in each algorithm. -/
theorem stock_bounded (L : ℕ) : Bounded (stock L) (2 * L + 4) := by
  have h : ∀ x : Bytes, (World.rom.hash x).Calls (fun _ => true) 1 := fun _ => ⟨le_rfl, fun _ => trivial⟩
  exact ⟨fun _ _ => trivial, fun sk m => (Prog.Calls.sign h 75 L sk.1 sk.2 m).mono (by omega),
    fun pk m s => (Prog.Calls.accepts h 75 _ m s).mono (by omega)⟩

variable {w : Row} (hw : w ∈ rows) (T : ℕ)
include hw
theorem fit : (signer (rowParams w T)).Fit w.widths (1 / 2 ^ 77) (16 / 2 ^ 1000) := (rowsFit w hw w.cap).1
theorem lattice_row (x : ℝ) {y : ℝ} (hy : 0 ≤ y) : keyFactor (signer (rowParams w T)) w.widths (1 / 2 ^ 77) * x +
    endFactor (signer (rowParams w T)) w.widths (1 / 2 ^ 77) * y ≤ 1.004 * (max 0 x + y) :=
  lattice_le ((rowsFit w hw w.cap).2.2.2 le_rfl) x hy
theorem cap_row : ((rowParams w T).cap : ℝ) ≤ 3963 := by exact_mod_cast cap_le w hw
omit hw

theorem sum_le {U : ℕ} {f : ℕ → ℝ} (g : ℕ → ℝ) (k e : ℝ) (h : ∀ u, f u ≤ k * g u + e) :
    ∑ u ∈ range U, f u ≤ k * ∑ u ∈ range U, g u + U * e := by
  refine (sum_le_sum fun u _ => h u).trans ?_
  rw [sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul]

/-- The root form costs a factor 1.001 and a thousand times the square of the added term. -/
theorem root_le {a y x : ℝ} (h : a ≤ y) (hy : 0 ≤ y) (hx : 0 ≤ x) : (√a + x) ^ 2 ≤ 1.001 * y + 1001 * x ^ 2 := by
  have h1 := sqrt_le_sqrt h
  have h2 := sq_sqrt hy
  have h3 : (√a + x) ^ 2 ≤ (√y + x) ^ 2 := by gcongr
  nlinarith [sq_nonneg (√y - 1000 * x)]

section Gains
variable {q d h o N : ℕ} (hN : q + h + o ≤ N)
include hN
theorem factor_le : (Rules.quantum q d h).factor 1 o (2 ^ 512) ≤ 27 * N ^ 3 / 2 ^ 512 := by
  have c : (q + h + o : ℝ) ≤ N := by exact_mod_cast hN
  have : (0 : ℝ) ≤ h := Nat.cast_nonneg _
  have : (0 : ℝ) ≤ o := Nat.cast_nonneg _
  have : (0 : ℝ) ≤ N ^ 3 := by positivity
  simp only [Rules.quantum, Gains.quantum, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
  calc _ ≤ (3.15 ^ 2 * (2 * N) ^ 3 / (3 * 2 ^ 512) : ℝ) := by
        gcongr
        · exact pi_lt_d2.le
        · linarith
    _ ≤ _ := by rw [mul_pow]; linarith
theorem collide_le (hd : d ≤ q) : (Rules.quantum q d h).collide 1 o (1 / 2 ^ 512) ≤ 15 * N ^ 3 / 2 ^ 512 := by
  have c : (q + h + o : ℝ) ≤ N := by exact_mod_cast hN
  have c' : (d : ℝ) ≤ q := by exact_mod_cast hd
  have : (0 : ℝ) ≤ q := Nat.cast_nonneg _
  have : (0 : ℝ) ≤ h := Nat.cast_nonneg _
  have : (0 : ℝ) ≤ o := Nat.cast_nonneg _
  have : (0 : ℝ) ≤ N ^ 3 := by positivity
  simp only [Rules.quantum, Gains.quantum]
  rw [show max (2 * ((1 : ℕ) : ℝ) - 1) 0 = 1 by norm_num, Nat.cast_one]
  have r : √(2 * (1 * d + 1 * h) * (1 * q + 1 * h)) ≤ (1.415 * N : ℝ) := by
    refine sqrt_le_iff.2 ⟨by positivity, ?_⟩
    calc _ ≤ (2 * N * N : ℝ) := by gcongr <;> linarith
      _ ≤ _ := by nlinarith [sq_nonneg (N : ℝ)]
  calc _ ≤ ((2 * (1.415 * N) + N) ^ 2 * (N * (1 / 2 ^ 512)) : ℝ) := by gcongr <;> linarith
    _ = 14.6689 * N ^ 3 / 2 ^ 512 := by ring
    _ ≤ _ := by linarith
theorem hideX_sq {μ : ℝ} (h0 : 0 ≤ μ) : (Rules.quantum q d h).hideX 1 o μ ^ 2 ≤ 4 * (d * N * μ) := by
  have c : (q : ℝ) ≤ N := by exact_mod_cast (show q ≤ N by omega)
  simp only [Rules.quantum, Gains.quantum]
  rw [mul_pow, sq_sqrt (by positivity), Nat.cast_one, one_mul, show (2 : ℝ) ^ 2 = 4 by norm_num]
  gcongr
theorem hideE_le {μ : ℝ} (h0 : 0 ≤ μ) : (Rules.quantum q d h).hideE 1 o μ ≤ N * μ := by
  have c : (o + 1 * h : ℝ) ≤ N := by exact_mod_cast (show o + 1 * h ≤ N by omega)
  simp only [Rules.quantum, Gains.quantum, Nat.cast_one]
  gcongr
end Gains

end Nilas.Rows
