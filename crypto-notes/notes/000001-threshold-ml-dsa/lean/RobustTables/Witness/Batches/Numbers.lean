import RobustTables.Proof.Batches.Numbers

/-! # The terms for batches in numbers: sharper bounds, and the floor -/
noncomputable section
namespace RobustTables.Batch.Witness
open Common Finset Function Classical SeedEngine SeedEngine.Setting MoulinTables
open MoulinTables.Run (Frame)
open RobustTools (Extra)
open MoulinCores (bits)
open scoped ENNReal
open Numbers
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} {X : Rules F C C'} {E : Extra (F.setting C C')}
set_option exponentiation.threshold 1100

/-- **The error of batches in numbers.** Take at most 25 holders, digests of 64 bytes, salts and strings of locks of 32 bytes and residue fields of `2^256` elements, or more of
each. At `2^128` calls of the hashes of batches and `2^120` other moves the error is under `2^-122`. -/
theorem error_numbers (hN : p.N ≤ 25) (hD : 2 ^ 512 ≤ Fintype.card F.Dg) (hS : 2 ^ 256 ≤ Fintype.card E.Salt) (hZ : 2 ^ 256 ≤ Fintype.card E.Seed)
    (hk : 2 ^ 256 ≤ E.least) (hr : ∀ c, 2 ^ 256 ≤ residues ((F.setting C C').ring c).Λ) {h m : ℕ} (hh : h ≤ 2 ^ 128) (hm : m ≤ 2 ^ 120) :
    error X E h m < bits 122 := (error_lt hN hD hS hZ hk hr hh hm).trans (by rw [b 122]; norm_num)
/-- **No smaller power of two serves.** With residue fields of exactly `2^256` elements, `2^128` calls of the hashes of batches give an error above `2^-123`. -/
theorem error_above (one : 1 ≤ E.least) (hK : residues F.R.K = 2 ^ 256) (hL : residues F.words.check.Λ = 2 ^ 256) (hS : residues F.small.check.Λ = 2 ^ 256) (m : ℕ) :
    bits 123 < error X E (2 ^ 128) m := by
  rw [error_eq X E one, b 123, hK, hL, hS, add_comm (3 * _ / _), add_assoc]
  refine lt_of_lt_of_le ?_ (le_add_of_nonneg_right (by positivity))
  have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  push_cast
  nlinarith
theorem factors_le (hN : p.N ≤ 25) : factors p.N ≤ 1.002 := by
  have N : (p.N : ℝ) ≤ 25 := by exact_mod_cast hN
  have c : bits 23.4 ≤ 1 / 2 ^ 23 := by
    rw [MoulinCores.bits, show (1 : ℝ) / 2 ^ 23 = 2 ^ (-23 : ℝ) by rw [Real.rpow_neg two_pos.le]; norm_num]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
  have c0 : 0 ≤ bits 23.4 := (Real.rpow_pos_of_pos two_pos _).le
  have d : p.N * bits 23.4 ≤ 25 / 2 ^ 23 := (mul_le_mul N c c0 (by norm_num)).trans_eq (by norm_num)
  have x : Real.exp (p.N * bits 23.4) ≤ 1 / (1 - p.N * bits 23.4) := Real.exp_bound_div_one_sub_of_interval (by positivity) (by linarith)
  unfold factors
  exact (mul_le_mul_of_nonneg_left (x.trans (one_div_le_one_div_of_le (show (0 : ℝ) < 1 - 25 / 2 ^ 23 by norm_num) (by linarith))) (by norm_num)).trans (by norm_num)
/-- **The other terms of `OnBatches` in numbers.** Take at most 25 holders, `ε = 2^-256`, `2^128` calls of `H` and of the oracles of the holders, `2^120` other moves, `2^120` audits and
`most · b ≤ 2^120`. The term for leaves and the term for messages, with its factor, are under `2^-125` together. Up to `2^65` attempts the floor with its factor is under `2^-93`. -/
theorem terms_numbers (hN : p.N ≤ 25) {N h h' m b' a : ℕ} (hQ : N ≤ 2 ^ 65) (hh : h ≤ 2 ^ 128) (hh' : h' ≤ 2 ^ 128) (hm : m ≤ 2 ^ 120) (ha : a ≤ 2 ^ 120)
    (hb : F.most * b' ≤ 2 ^ 120) : let n' := h' + (p.N + 1) * a; let n := 2 * m + 3 * F.most * b'
    h' * bits 256 + factors p.N * ((3 * n' + 34 * n) * bits 256) < bits 125 ∧ factors p.N * floor N (h + 1088 * n) (66 * n) < bits 93 := by
  intro n' n
  have f := factors_le hN
  have x : (n' : ℝ) ≤ 2 ^ 128 + 26 * 2 ^ 120 := by
    have : n' ≤ 2 ^ 128 + 26 * 2 ^ 120 := Nat.add_le_add hh' (Nat.mul_le_mul (by omega) ha)
    exact_mod_cast this
  have y : (n : ℝ) ≤ 5 * 2 ^ 120 := by
    have : n ≤ 5 * 2 ^ 120 := by rw [show n = 2 * m + 3 * (F.most * b') from by simp only [n, mul_assoc]]; omega
    exact_mod_cast this
  have z : (h' : ℝ) ≤ 2 ^ 128 := by exact_mod_cast hh'
  have u : (h : ℝ) ≤ 2 ^ 128 := by exact_mod_cast hh
  have v : (N : ℝ) ≤ 2 ^ 65 := by exact_mod_cast hQ
  refine ⟨?_, ?_⟩
  · rw [b 256, b 125]
    calc _ ≤ (2 : ℝ) ^ 128 * (1 / 2 ^ 256) + 1.002 * ((3 * (2 ^ 128 + 26 * 2 ^ 120) + 34 * (5 * 2 ^ 120)) * (1 / 2 ^ 256)) := by gcongr
      _ < _ := by norm_num
  · have far : bits Row.three.farBits = 1 / 2 ^ 160 := by
      simp only [Row.farBits]; exact b 160
    simp only [MoulinTables.floor, Row.floor, far, b 217, b 299, b 333, b 490, b 93]
    push_cast
    calc _ ≤ (1.002 : ℝ) * (1 / 2 ^ 217 + 1 / 2 ^ 299 + (66 * (5 * 2 ^ 120) + 1) * (1 / 2 ^ 333) +
          (2 ^ 128 + 1088 * (5 * 2 ^ 120) + 2 ^ 18 * (66 * (5 * 2 ^ 120) + 1)) * (66 * (5 * 2 ^ 120) + 1) * (1 / 2 ^ 490) + 2 * 2 ^ 65 * (1 / 2 ^ 160)) := by gcongr
      _ < _ := by norm_num

end RobustTables.Batch.Witness
