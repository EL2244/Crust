import RobustTables.Statement.Progress

/-! # The terms of progress in numbers

All bounds are read at `ε = 2^-256`, for a field of `q^11` elements and at most 8 cheaters. -/
noncomputable section
namespace RobustTables.Witness
open Common MoulinTables
open MoulinCores (bits)
variable {p : Profile} {X : Firm p}

theorem Rows.bits_nat (n : ℕ) : bits n = 1 / 2 ^ n := by
  rw [bits, Real.rpow_neg two_pos.le, Real.rpow_natCast, one_div]
set_option exponentiation.threshold 600 in
theorem Rows.slip_eq (hF : Fintype.card X.F = q ^ 11) (h' m : ℕ) : X.slip (bits 256) h' m =
    (h' + 17 * m) / 2 ^ 127 + (10 * h' + 38 * m) / 2 ^ 256 + p.f * h' / 8380417 ^ 11 + (h' + 1) ^ 2 / 2 ^ 510 := by
  have a := Rows.bits_nat 127; have b := Rows.bits_nat 256; have c := Rows.bits_nat 510
  push_cast at a b c
  rw [Firm.slip, hF, a, b, c]; push_cast; ring
theorem Rows.slip_le (hF : Fintype.card X.F = q ^ 11) (hf : p.f ≤ 8) {h' m a b : ℕ} (x : h' ≤ 2 ^ a) (y : m ≤ 2 ^ b) : X.slip (bits 256) h' m ≤
    (2 ^ a + 17 * 2 ^ b) / 2 ^ 127 + (10 * 2 ^ a + 38 * 2 ^ b) / 2 ^ 256 + 8 * 2 ^ a / 8380417 ^ 11 + (2 ^ a + 1) ^ 2 / 2 ^ 510 := by
  have x : (h' : ℝ) ≤ 2 ^ a := by exact_mod_cast x
  have y : (m : ℝ) ≤ 2 ^ b := by exact_mod_cast y
  have f : (p.f : ℝ) ≤ 8 := by exact_mod_cast hf
  rw [Rows.slip_eq hF]; gcongr
theorem Rows.luck_eq (hF : Fintype.card X.F = q ^ 11) : X.luck (bits 256) = 1 / 2 ^ 64 + 1 / 8380417 ^ 11 + 1 / 2 ^ 256 := by
  have a := Rows.bits_nat 64; have b := Rows.bits_nat 256
  push_cast at a b
  rw [Firm.luck, hF, a, b]; push_cast; ring
set_option exponentiation.threshold 600 in
theorem Rows.levy_le {R h' m : ℕ} (hR : R ≤ 2 ^ 65) (a : h' ≤ 2 ^ 100) (b : m ≤ 2 ^ 100) : R * Firm.levy (bits 256) h' m ≤ 0.0001 := by
  have c := Rows.bits_nat 256; have e := Rows.bits_nat 511
  push_cast at c e
  have q : (R : ℝ) ≤ 2 ^ 65 := by exact_mod_cast hR
  have a : (h' : ℝ) ≤ 2 ^ 100 := by exact_mod_cast a
  have b : (m : ℝ) ≤ 2 ^ 100 := by exact_mod_cast b
  rw [Firm.levy, c, e]
  exact le_trans (by gcongr) (show (2 : ℝ) ^ 65 * ((2 ^ 100 + 2 ^ 100) * (1 / 2 ^ 256) + (2 ^ 100 + 1) ^ 2 * (1 / 2 ^ 511)) ≤ _ by norm_num)

set_option exponentiation.threshold 600 in
/-- **The term of progress in numbers.** Up to `2^64` calls of oracles it is under `2^-62`, `2^-61` or `2^-52` with at most `2^59`, `2^61` or `2^70` moves. Up to `2^100` calls and `2^70`
moves it is under `2^-26`. From `2^128` calls on it is above 1, since tags have 128 bits. -/
theorem slip_numbers (hF : Fintype.card X.F = q ^ 11) (hf : p.f ≤ 8) (h' m : ℕ) : let s := X.slip (bits 256) h' m
    (h' ≤ 2 ^ 64 → (m ≤ 2 ^ 59 → s < bits 62) ∧ (m ≤ 2 ^ 61 → s < bits 61) ∧ (m ≤ 2 ^ 70 → s < bits 52)) ∧ (h' ≤ 2 ^ 100 → m ≤ 2 ^ 70 → s < bits 26) ∧
      (2 ^ 128 ≤ h' → 1 < s) := by
  have a := Rows.bits_nat 62; have b := Rows.bits_nat 61; have c := Rows.bits_nat 52; have d := Rows.bits_nat 26
  push_cast at a b c d
  refine ⟨fun x => ⟨fun y => (Rows.slip_le hF hf x y).trans_lt ?_, fun y => (Rows.slip_le hF hf x y).trans_lt ?_,
    fun y => (Rows.slip_le hF hf x y).trans_lt ?_⟩, fun x y => (Rows.slip_le hF hf x y).trans_lt ?_, fun x => ?_⟩
  · rw [a]; norm_num
  · rw [b]; norm_num
  · rw [c]; norm_num
  · rw [d]; norm_num
  · have x : (2 : ℝ) ^ 128 ≤ h' := by exact_mod_cast x
    have : 1 < (h' + 17 * m : ℝ) / 2 ^ 127 := (one_lt_div (by positivity)).2 (by linarith [show (0 : ℝ) ≤ m from Nat.cast_nonneg m])
    rw [Rows.slip_eq hF, add_assoc, add_assoc]
    exact this.trans_le (le_add_of_nonneg_right (by positivity))
/-- **One false claim passes the sums with a chance under `2^-63`.** -/
theorem luck_numbers (hF : Fintype.card X.F = q ^ 11) : X.luck (bits 256) < bits 63 := by
  have a := Rows.bits_nat 63
  push_cast at a
  rw [Rows.luck_eq hF, a]; norm_num
set_option exponentiation.threshold 600 in
/-- **The bound on attempts that are not clean, for one of 36 audited.** It is at most `35 f + 0.4`, for at most `2^50` attempts that the steps can give, `2^65` more under the cap, `2^64` calls of oracles and
`2^61` moves. -/
theorem foul_numbers (hF : Fintype.card X.F = q ^ 11) (hf : p.f ≤ 8) {L R h' m : ℕ} (hL : L ≤ 2 ^ 50) (hR : R ≤ 2 ^ 65) (hh : h' ≤ 2 ^ 64) (hm : m ≤ 2 ^ 61) :
    let ε := bits 256
    X.luck ε < 1 ∧ p.f * (35 + (36 : ℕ) * X.luck ε) / (1 - X.luck ε) + L * X.slip ε h' m + R * Firm.levy ε h' m ≤ 35 * p.f + 0.4 := by
  intro ε
  have s : X.slip ε h' m ≤ 25.01 / 2 ^ 66 := (Rows.slip_le hF hf hh hm).trans (by norm_num)
  have s0 : 0 ≤ X.slip ε h' m := by rw [Rows.slip_eq hF]; positivity
  have l : X.luck ε ≤ 1 / 2 ^ 63 := by rw [Rows.luck_eq hF]; norm_num
  have l0 : 0 ≤ X.luck ε := by rw [Rows.luck_eq hF]; positivity
  have f : (p.f : ℝ) ≤ 8 := by exact_mod_cast hf
  have f0 : (0 : ℝ) ≤ p.f := Nat.cast_nonneg _
  have t : L * X.slip ε h' m ≤ 2 ^ 60 * (25.01 / 2 ^ 66) := mul_le_mul (by exact_mod_cast hL.trans (by norm_num)) s s0 (by positivity)
  have v := Rows.levy_le hR (hh.trans (by norm_num)) (hm.trans (by norm_num))
  have u : p.f * (35 + (36 : ℕ) * X.luck ε) / (1 - X.luck ε) ≤ 35 * p.f + 0.0001 := by
    rw [div_le_iff₀ (by linarith [show (1 : ℝ) / 2 ^ 63 < 1 by norm_num])]
    push_cast
    nlinarith [mul_le_mul f l l0 (by norm_num)]
  exact ⟨l.trans_lt (by norm_num), by linarith [show (2 : ℝ) ^ 60 * (25.01 / 2 ^ 66) ≤ 0.3998 by norm_num]⟩

end RobustTables.Witness
