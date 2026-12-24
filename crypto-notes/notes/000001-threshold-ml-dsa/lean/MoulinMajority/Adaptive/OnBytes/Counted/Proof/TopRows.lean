import MoulinMajority.Adaptive.Counted.Proof.TopRows
import MoulinMajority.Adaptive.OnBytes.Counted.Numbers
/-! # The rows of the table of numbers -/
set_option exponentiation.threshold 30000
set_option maxRecDepth 8000
namespace MoulinMajority.Adaptive.OnBytes.Counted.Numbers
open MoulinMajority.Counted (Caps Prices Forgery.steps)
open MoulinMajority.Adaptive.Counted.Numbers (plateau From plateau_le plateau_mul passes stays)

theorem bill_le {x : Caps} {y : Prices} {b s : ℕ} (h : Priced x { y with σ := 0 }) (l : x.B ≤ b) (a : y.σ ≤ s) (c : ℕ → ℕ) (i : ℕ) :
    bill x y 0 c i ≤ bill ⟨0, b, 0⟩ ⟨2 ^ 24, s, 0, 2 ^ 18, 0⟩ 0 c i := by
  obtain ⟨-, -, d, e⟩ := h
  unfold bill Adaptive.Counted.bill; gcongr
theorem Priced.free {x : Caps} {y : Prices} (h : Priced x y) : Priced x { y with σ := 0 } := ⟨h.1, Nat.zero_le _, h.2.2⟩
/-- The own steps grow with the caps and the prices, so their values at the largest ones bound them. -/
theorem spent_le {G : Setup} {k : Kit G} {x : Caps} {y : Prices} {s m T U : ℕ} (h : Priced x { y with σ := 0 }) (a : y.σ ≤ s) (n : G.n ≤ 2 ^ 32)
    (w : width k ≤ 2 ^ 16) (hm : x.M ≤ m) (c : ℕ → ℕ) (η : ℕ)
    (e : (let b := bill ⟨0, 2 ^ 33, 0⟩ ⟨2 ^ 24, s, 0, 2 ^ 18, 0⟩ 0 c; b 8 + 2 ^ 32 * b 16 + (m + 1) * (b 24 + 2 ^ 16 * b 40) ≤ T) ∧
      c 12 + 2 ^ 32 * c 20 + (m + 1) * (c 28 + 2 ^ 16 * c 44) ≤ U) : spent k x y η c ≤ T + U * η + c 32 * y.κ + c 33 * y.ζ := by
  have v : spent k x y η c = bill x y 0 c 8 + G.n * bill x y 0 c 16 + (x.M + 1) * (bill x y 0 c 24 + width k * bill x y 0 c 40) +
      (c 12 + G.n * c 20 + (x.M + 1) * (c 28 + width k * c 44)) * η + c 32 * y.κ + c 33 * y.ζ := by simp only [spent, bill]; ring
  rw [v]
  exact add_le_add (add_le_add (add_le_add (e.1.trans' (by gcongr <;> exact bill_le h h.1 a ..)) (Nat.mul_le_mul_right η (e.2.trans' (by gcongr)))) le_rfl) le_rfl
theorem steps_le {y : Prices} (g : y.g ≤ 2 ^ 18) (c : ℕ → ℕ) (j : ℕ) {ℓ m : ℕ} (l : ℓ ≤ m) :
    Forgery.steps y c j ℓ ≤ Forgery.steps ⟨0, 0, 0, 2 ^ 18, 0⟩ c j m := by unfold Forgery.steps; gcongr
theorem queries {j ℓ d q q' : ℕ} {s s' : ℝ} (r r' : ℝ) (e : price 1 j ℓ = q ∧ price (2 ^ 9) j ℓ = q' ∧ From q (115 * 2 ^ 151) d ∧ From q (29 * 2 ^ 153) d)
    (h : (0 ≤ r ∧ ((85 * 2 ^ 128 + 2 ^ 128 * (q : ℝ)) / 2 ^ 181) ^ 511 ≤ r ^ 512 ∧ 2 ^ 23 * (1.07 * r + 1 / 2 ^ 133) ≤ s) ∧
      0 ≤ r' ∧ ((2 ^ 9 * (85 * 2 ^ 128) + 2 ^ 128 * (q' : ℝ)) / 2 ^ 181) ^ 511 ≤ r' ^ 512 ∧ 2 ^ 23 * (1.07 * r' + 1 / 2 ^ 133) ≤ s') : Queries j ℓ d s s' := by
  simp only [Queries, total, e.1, e.2.1, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  exact ⟨e.2.2, stays r (by positivity) (by positivity) h.1.1 h.1.2.1 h.1.2.2, stays r' (by positivity) (by positivity) h.2.1 h.2.2.1 h.2.2.2⟩
theorem voids : Voids := by
  refine ⟨fun W => have h := Adaptive.Counted.Numbers.voids.1 W W.cast_nonneg; ⟨fun w => h.1 (by exact_mod_cast w), fun w => h.2.1 (by exact_mod_cast w)⟩,
    ⟨queries (q := 538934) (q' := 8023040) (1.1 / 2 ^ 34) (1.02 / 2 ^ 30) ?_ ?_, queries (q := 78836606) (q' := 177667072) (1.22 / 2 ^ 27) (1.4 / 2 ^ 26) ?_ ?_,
    queries (q := 5335954) (q' := 454763520) (1.4 / 2 ^ 31) (0.9 / 2 ^ 24) ?_ ?_, queries (q := 8484938) (q' := 593531904) (1.06 / 2 ^ 30) (1.145 / 2 ^ 24) ?_ ?_,
    queries (q := 25307290) (q' := 1169241088) (1.58 / 2 ^ 29) (1.13 / 2 ^ 23) ?_ ?_, queries (q := 1017123626) (q' := 4234564608) (0.98 / 2 ^ 23) (4.1 / 2 ^ 23) ?_ ?_⟩,
    by decide +kernel, by decide +kernel, passes (by norm_num) (by norm_num) (by norm_num)⟩
  all_goals first | (unfold From; decide +kernel) | norm_num
theorem rows : Rows := by
  refine ⟨fun G k x y n w m hm a => ⟨fun h η i hi => spent_le h.free h.2.1 n w a _ η ?_, fun h s η i hi => spent_le h s n w a _ η ?_⟩, fun x y h i hi => ?_,
    by norm_num, fun y g i hi => ⟨fun ℓ l => (steps_le g _ 1 (m := 1087) (by omega)).trans ?_, fun j hj ℓ l => (steps_le g _ j l).trans ?_⟩, by norm_num,
    fun k hk => ⟨plateau_mul hk (1.44 / 2 ^ 55) ?_ ?_ ?_ ?_, plateau_mul hk (1.42 / 2 ^ 47) ?_ ?_ ?_ ?_, plateau_mul hk (1.26 / 2 ^ 27) ?_ ?_ ?_ ?_⟩,
    ⟨plateau_le (0.9 / 2 ^ 133) ?_ ?_ ?_ ?_, plateau_le (0.9 / 2 ^ 133) ?_ ?_ ?_ ?_⟩, by decide +kernel, voids⟩
  iterate 2 clear a; revert i m; decide +kernel
  · refine ⟨?_, ?_, ?_, ?_, fun l => (bill_le h.free l h.2.1 ..).trans (by revert i; decide +kernel), by revert i; decide +kernel⟩ <;>
      exact (bill_le h.free h.1 h.2.1 ..).trans (by revert i; decide +kernel)
  · revert i; decide +kernel
  · revert i j; decide +kernel
  all_goals norm_num
end MoulinMajority.Adaptive.OnBytes.Counted.Numbers
