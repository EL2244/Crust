import Moulin.Proof.First.Mean.Base
open Common Moulin.Base
noncomputable section
namespace MoulinUnaided.Whole.LatticeCommit
open Classical Finset
open scoped ENNReal
variable {X Y κ : Type} [Fintype X] [Fintype Y] [DecidableEq Y]

def dist (f : X → Y) : ℝ := (∑ y : Y, |#{x | f x = y} / Fintype.card X - (1 : ℝ) / Fintype.card Y|) / 2
def pairs (f : X → Y) : ℝ := ∑ x, ∑ x', if f x = f x' then 1 else 0

theorem sum_fibers (f : X → Y) : ∑ y : Y, (#{x | f x = y} : ℝ) = Fintype.card X := by
  rw [← card_univ, card_eq_sum_card_fiberwise (f := f) (t := univ) (by simp)]
  push_cast; rfl
theorem sum_sq_fibers (f : X → Y) : ∑ y : Y, (#{x | f x = y} : ℝ) ^ 2 = pairs f := by
  have e (y : Y) : (#{x | f x = y} : ℝ) = ∑ x, if f x = y then 1 else 0 := by rw [sum_boole]
  simp only [e, sq, sum_mul_sum, pairs]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun x' _ => ?_
  rw [sum_eq_single (f x) (fun y _ hy => by rw [if_neg hy.symm, zero_mul]) (by simp), if_pos rfl, one_mul]
  exact if_congr eq_comm rfl rfl
theorem dist_le [Nonempty X] [Nonempty Y] (f : X → Y) {t : ℝ} (ht : 0 < t) :
    dist f + 1 / (4 * t) ≤ Fintype.card Y / (4 * t * Fintype.card X ^ 2) * pairs f + t / 4 := by
  have hN : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
  have hM : (0 : ℝ) < Fintype.card Y := by exact_mod_cast Fintype.card_pos
  have h1 := sum_fibers f
  have h2 := sum_sq_fibers f
  have h3 : ∑ _y : Y, (1 : ℝ) = Fintype.card Y := by simp
  unfold dist
  generalize (Fintype.card X : ℝ) = N at *
  generalize (Fintype.card Y : ℝ) = M at *
  have each (a : ℝ) : |a / N - 1 / M| ≤ M / (2 * t * N ^ 2) * a ^ 2 - 1 / (t * N) * a + (1 / (2 * t * M) + t / (2 * M)) * 1 := by
    have e : M / (2 * t * N ^ 2) * a ^ 2 - 1 / (t * N) * a + (1 / (2 * t * M) + t / (2 * M)) * 1 =
        (M / t * (a / N - 1 / M) ^ 2 + t / M) / 2 := by field_simp; ring
    rw [e, ← sq_abs]
    generalize |a / N - 1 / M| = d
    have : 0 ≤ M / t * (d - t / M) ^ 2 := by positivity
    have e' : M / t * (d - t / M) ^ 2 = M / t * d ^ 2 + t / M - 2 * d := by field_simp; ring
    linarith
  have := sum_le_sum fun y (_ : y ∈ univ) => each (#{x | f x = y} : ℝ)
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, ← mul_sum, h1, h2, h3] at this
  have e1 : 1 / (t * N) * N = 1 / t := by field_simp
  have e2 : (1 / (2 * t * M) + t / (2 * M)) * M = 1 / (2 * t) + t / 2 := by field_simp
  have e3 : M / (2 * t * N ^ 2) * pairs f = 2 * (M / (4 * t * N ^ 2) * pairs f) := by field_simp; ring
  have e4 : 1 / t = 4 * (1 / (4 * t)) ∧ 1 / (2 * t) = 2 * (1 / (4 * t)) := by constructor <;> (field_simp; try ring)
  rw [e1, e2, e3, e4.1, e4.2] at this
  linarith
omit [Fintype Y] in
theorem ofReal_pairs (f : X → Y) : ENNReal.ofReal (pairs f) = ∑ x, ∑ x', if f x = f x' then 1 else 0 := by
  rw [pairs, ENNReal.ofReal_sum_of_nonneg fun _ _ => sum_nonneg fun _ _ => by split_ifs <;> norm_num]
  refine sum_congr rfl fun x _ => ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => by split_ifs <;> norm_num]
  exact sum_congr rfl fun x' _ => by split_ifs <;> simp

theorem leftover [Nonempty X] [Nonempty Y] (μ : PMF κ) (f : κ → X → Y) {t : ℝ} (ht : 0 < t)
    (hM : (Fintype.card Y : ℝ) ≤ t ^ 2 * Fintype.card X)
    (hf : ∀ x x', x ≠ x' → (mean μ fun k => if f k x = f k x' then 1 else 0) ≤ (Fintype.card Y : ℝ≥0∞)⁻¹) :
    (mean μ fun k => .ofReal (dist (f k))) ≤ .ofReal (t / 2) := by
  have hN : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
  have hY : (0 : ℝ) < Fintype.card Y := by exact_mod_cast Fintype.card_pos
  have d0 (k : κ) : 0 ≤ dist (f k) := div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) zero_le_two
  have p0 (k : κ) : 0 ≤ pairs (f k) := sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split_ifs <;> norm_num
  have hp : (mean μ fun k => .ofReal (pairs (f k))) ≤
      .ofReal (Fintype.card X + Fintype.card X ^ 2 / Fintype.card Y) := by
    simp only [ofReal_pairs, mean_sum]
    calc _ ≤ ∑ x : X, ∑ x' : X, ((if x = x' then 1 else 0) + (Fintype.card Y : ℝ≥0∞)⁻¹) :=
          sum_le_sum fun x _ => sum_le_sum fun x' _ => by
            by_cases h : x = x'
            · rw [if_pos h]; exact le_add_right (mean_le_one _ fun _ => by split_ifs <;> simp)
            · rw [if_neg h, zero_add]; exact hf x x' h
      _ = _ := by
          rw [ENNReal.ofReal_add hN.le (by positivity), ENNReal.ofReal_div_of_pos hY, ENNReal.ofReal_pow hN.le,
            ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
          simp only [sum_add_distrib, sum_ite_eq, mem_univ, if_true, sum_const, card_univ, nsmul_eq_mul, mul_one]
          rw [sq, div_eq_mul_inv, mul_assoc]
  have hd (k : κ) := dist_le (f k) ht
  clear hf
  generalize (Fintype.card X : ℝ) = N at *
  generalize (Fintype.card Y : ℝ) = M at *
  have hc : 0 ≤ M / (4 * t * N ^ 2) := by positivity
  have last : M / (4 * t * N ^ 2) * (N + N ^ 2 / M) + t / 4 ≤ t / 2 + 1 / (4 * t) := by
    have e : M / (4 * t * N ^ 2) * (N + N ^ 2 / M) = M / (4 * t * N) + 1 / (4 * t) := by field_simp
    have : M / (4 * t * N) ≤ t / 4 := by rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    linarith
  refine ENNReal.le_of_add_le_add_right (a := .ofReal (1 / (4 * t))) ENNReal.ofReal_ne_top ?_
  calc _ = mean μ fun k => .ofReal (dist (f k)) + .ofReal (1 / (4 * t)) := by rw [mean_add, mean_const]
    _ ≤ mean μ fun k => .ofReal (M / (4 * t * N ^ 2)) * .ofReal (pairs (f k)) + .ofReal (t / 4) :=
        mean_mono _ fun k _ => by
          rw [← ENNReal.ofReal_add (d0 k) (by positivity), ← ENNReal.ofReal_mul hc,
            ← ENNReal.ofReal_add (mul_nonneg hc (p0 k)) (by positivity)]
          exact ENNReal.ofReal_le_ofReal (hd k)
    _ ≤ .ofReal (M / (4 * t * N ^ 2)) * .ofReal (N + N ^ 2 / M) + .ofReal (t / 4) := by
        rw [mean_add, mean_const, mean_mul]; gcongr
    _ ≤ _ := by
        rw [← ENNReal.ofReal_mul hc, ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        exact ENNReal.ofReal_le_ofReal last
end MoulinUnaided.Whole.LatticeCommit
