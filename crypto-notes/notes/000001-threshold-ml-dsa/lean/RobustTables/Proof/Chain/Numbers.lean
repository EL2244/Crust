import RobustTables.Statement.Chain.Translator
import RobustTables.Proof.Batches.Numbers

/-! # Batches and the run for `u` on messages: the added terms in numbers -/
noncomputable section
namespace RobustTables.Chain
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting MoulinTables MoulinTables.Wire
open MoulinTables.Run (Frame)
open MoulinCores (bits)
open RobustTools (Committing)
open Firm Firm.Course
open scoped ENNReal

set_option exponentiation.threshold 600 in
/-- The price of the run at the counts of the translator is at most `18 · 2^-128`. -/
theorem price_le {p : Profile} {X : Firm p} (Y : X.Course) [Fintype X.R.Slot] [Fintype X.R.R₁] (C : Finset p.Party) (hN : p.N ≤ 25)
    (hl : 2 ^ 256 ≤ Y.least) (hd : 2 ^ 512 ≤ Fintype.card Y.Dg) {h m : ℕ} (hh : h ≤ 2 ^ 128 + 26 * 2 ^ 120) (hm : m ≤ 5 * 2 ^ 120) :
    Y.price C h m ≤ 18 / 2 ^ 128 := by
  have l : (2 : ℝ) ^ 256 ≤ Y.least := by exact_mod_cast hl
  have d : (2 : ℝ) ^ 512 ≤ Fintype.card Y.Dg := by exact_mod_cast hd
  have x : (h : ℝ) ≤ 2 ^ 128 + 26 * 2 ^ 120 := by exact_mod_cast hh
  have y : (m : ℝ) ≤ 5 * 2 ^ 120 := by exact_mod_cast hm
  have n : Fintype.card p.Party ≤ 25 := by simpa using hN
  have s : Fintype.card Salt = 2 ^ 256 := by simp only [Fintype.card_fun, Fintype.card_fin]; norm_num
  have b : (Y.tallying C).commits.bound ⟨h, h, m, m, m⟩ ≤ .ofReal (2 / 2 ^ 128) := by
    have t : (Y.tallying C).commits.tries ⟨h, h, m, m, m⟩ ≤ 2 ^ 128 + 26 * 2 ^ 120 + 25 * (5 * 2 ^ 120) := by
      unfold Committing.tries; dsimp only; gcongr
    have a : (Y.tallying C).commits.all ⟨h, h, m, m, m⟩ ≤ 2 ^ 133 := by
      unfold Committing.all; dsimp only
      calc _ ≤ (2 ^ 128 + 26 * 2 ^ 120 + 25 * (5 * 2 ^ 120)) + 5 * 2 ^ 120 + (25 + 1) * (2 ^ 128 + 26 * 2 ^ 120 + 5 * 2 ^ 120) + 5 * 2 ^ 120 := by gcongr
        _ ≤ _ := by norm_num
    unfold Committing.bound
    calc _ ≤ ((5 * 2 ^ 120 : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) + (2 ^ 128 + 26 * 2 ^ 120 + 25 * (5 * 2 ^ 120) : ℕ) / (2 ^ 256 : ℕ) +
          ((2 ^ 133 : ℕ) : ℝ≥0∞) ^ 2 / (2 ^ 512 : ℕ) := by
          refine add_le_add (add_le_add (ENNReal.div_le_div (Nat.cast_le.2 hm) (Nat.cast_le.2 hl)) (ENNReal.div_le_div (Nat.cast_le.2 t) (Nat.cast_le.2 s.ge)))
            (ENNReal.div_le_div (pow_le_pow_left' (Nat.cast_le.2 a) 2) (Nat.cast_le.2 hd))
      _ ≤ _ := by
          rw [← Nat.cast_pow, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast (2 ^ 256), ← ENNReal.ofReal_natCast (_ + _),
            ← ENNReal.ofReal_natCast (_ ^ 2), ← ENNReal.ofReal_natCast (2 ^ 512), ← ENNReal.ofReal_div_of_pos (by positivity),
            ← ENNReal.ofReal_div_of_pos (by positivity), ← ENNReal.ofReal_div_of_pos (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
          exact ENNReal.ofReal_le_ofReal (by norm_num)
  rw [price]
  calc _ ≤ (2 ^ 128 + 26 * 2 ^ 120 + 5 * 2 ^ 120 : ℝ) * (14 / 2 ^ 256) + 3 * (2 ^ 128 + 26 * 2 ^ 120 + 5 * 2 ^ 120) ^ 2 / 2 ^ 512 + 2 / 2 ^ 128 := by
        have z := add_le_add x y
        have z0 : (0 : ℝ) ≤ h + m := add_nonneg (Nat.cast_nonneg h) (Nat.cast_nonneg m)
        clear hl hd hh hm n s hN
        refine add_le_add (add_le_add (mul_le_mul z ?_ (div_nonneg (by norm_num) (Nat.cast_nonneg _)) (z0.trans z)) ?_)
          (ENNReal.toReal_le_of_le_ofReal (by positivity) b)
        · exact div_le_div_of_nonneg_left (by norm_num) (by positivity) l
        · exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ z0 z 2) (by norm_num)) (by positivity) d
    _ ≤ _ := by norm_num

set_option exponentiation.threshold 600 in
theorem chainNumbers : ChainNumbers := by
  intro p F Y C C' E R _ _ X _ _ _ _ h' h'' m b a hN hD hS hZ hk hr hl hd hh' hh'' hm ha hb
  have e := Batch.Numbers.error_lt (X := X) hN hD.ge hS hZ hk hr hh'' hm
  have x : (h' : ℝ) ≤ 2 ^ 128 := by exact_mod_cast hh'
  have r := price_le R C hN hl hd (h := h' + (p.N + 1) * a) (m := 2 * m + 3 * F.most * b)
    (Nat.add_le_add hh' (Nat.mul_le_mul (by omega) (ha.trans hm))) (by rw [mul_assoc 3 F.most]; omega)
  have y := mul_le_mul_of_nonneg_right x (show (0 : ℝ) ≤ 1 / 2 ^ 256 by positivity)
  rw [Batch.Numbers.b 256, Batch.Numbers.b 121]
  exact (add_le_add (add_le_add y e.le) r).trans (by norm_num)

end RobustTables.Chain
