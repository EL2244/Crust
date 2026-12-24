import Rust.Proof.Math.Defs

/-! Lemmas of Lean's core on division and remainders, carried over to `div` and `mod`, and powers of two. -/

set_option linter.unusedVariables false

namespace FrodoAsm.Verus.Kem

variable [Unspecified]

namespace Div

theorem mod_range (a b : Int) (hb : 0 < b) : 0 ≤ mod a b ∧ mod a b < b := by
  rw [mod_ne hb.ne']
  exact ⟨Int.emod_nonneg a hb.ne', Int.emod_lt_of_pos a hb⟩

theorem mod_le (a b : Int) (ha : 0 ≤ a) (hb : 0 < b) : mod a b ≤ a := by
  rw [mod_ne hb.ne']
  have h1 := Int.mul_ediv_add_emod a b
  have h2 := Int.ediv_nonneg ha hb.le
  have h3 := mul_nonneg hb.le h2
  linarith

theorem mod_eq_of_lt (a b : Int) (h1 : 0 ≤ a) (h2 : a < b) : mod a b = a := by
  have hb : b ≠ 0 := by omega
  rw [mod_ne hb]
  exact Int.emod_eq_of_lt h1 h2

theorem mod_mod (a b : Int) (hb : 0 < b) : mod (mod a b) b = mod a b := by
  simp only [mod_ne hb.ne']
  exact Int.emod_emod ..

theorem mod_mul_mod (a b c : Int) (hb : 0 < b) (hc : 0 < c) :
    mod (mod a (b * c)) b = mod a b := by
  simp only [mod_ne hb.ne', mod_ne (mul_pos hb hc).ne']
  exact Int.emod_emod_of_dvd a (dvd_mul_right b c)

theorem add_mod (a b n : Int) (hn : 0 < n) : mod (a + b) n = mod (mod a n + mod b n) n := by
  simp only [mod_ne hn.ne']
  exact Int.add_emod ..

theorem add_mod_mod (m n k : Int) (hk : 0 < k) : mod (m + mod n k) k = mod (m + n) k := by
  simp only [mod_ne hk.ne']
  exact Int.add_emod_emod ..

theorem add_mod_left (a b : Int) (hb : 0 < b) : mod (b + a) b = mod a b := by
  simp only [mod_ne hb.ne']
  exact Int.add_emod_left ..

theorem sub_mod (a b n : Int) (hn : 0 < n) : mod (a - b) n = mod (mod a n - mod b n) n := by
  simp only [mod_ne hn.ne']
  exact Int.sub_emod ..

theorem sub_mod_right (a b : Int) (hb : 0 < b) : mod (a - b) b = mod a b := by
  simp only [mod_ne hb.ne']
  exact Int.sub_emod_right ..

theorem mul_mod (a b n : Int) (hn : 0 < n) : mod (a * b) n = mod (mod a n * mod b n) n := by
  simp only [mod_ne hn.ne']
  exact Int.mul_emod ..

theorem mul_mod_left (a b : Int) (hb : 0 < b) : mod (a * b) b = 0 := by
  rw [mod_ne hb.ne']
  exact Int.mul_emod_left ..

theorem mul_add_mod_self_left (a b c : Int) (hb : 0 < b) : mod (b * c + a) b = mod a b := by
  simp only [mod_ne hb.ne']
  rw [Int.add_comm, Int.add_mul_emod_self_left]

theorem div_mod_unique (a b q r : Int) (h : a = b * q + r) (hr0 : 0 ≤ r) (hrb : r < b) :
    div a b = q ∧ mod a b = r := by
  have hb : b ≠ 0 := by omega
  rw [div_ne hb, mod_ne hb]
  exact (Int.ediv_emod_unique (by omega)).2 ⟨by linarith, hr0, hrb⟩

theorem mul_div_add_mod (a b : Int) (hb : 0 < b) : b * div a b + mod a b = a := by
  rw [div_ne hb.ne', mod_ne hb.ne']
  exact Int.mul_ediv_add_emod ..

theorem add_mul_div_right (a b c : Int) (hc : 0 < c) : div (a + b * c) c = div a c + b := by
  simp only [div_ne hc.ne']
  exact Int.add_mul_ediv_right a b hc.ne'

theorem add_div_left (a b : Int) (hb : 0 < b) : div (b + a) b = div a b + 1 := by
  rw [show b + a = a + 1 * b by ring]
  exact add_mul_div_right a 1 b hb

theorem div_div_of_nonneg (x y z : Int) (hy : 0 < y) (hz : 0 < z) :
    div (div x y) z = div x (y * z) := by
  rw [div_ne hy.ne', div_ne hz.ne', div_ne (Int.mul_pos hy hz).ne']
  exact Int.ediv_ediv_of_nonneg hy.le

theorem div_eq_zero_of_lt (a b : Int) (h1 : 0 ≤ a) (h2 : a < b) : div a b = 0 := by
  have hb : b ≠ 0 := by omega
  rw [div_ne hb]
  exact Int.ediv_eq_zero_of_lt h1 h2

theorem div_nonneg (a b : Int) (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ div a b := by
  rw [div_ne hb.ne']
  exact Int.ediv_nonneg ha hb.le

end Div

theorem pow_eq (b : Int) (e : Nat) : pow b e = b ^ e := by
  induction e with
  | zero => rw [pow, if_pos rfl, pow_zero]
  | succ n ih =>
    rw [pow, if_neg (Nat.succ_ne_zero n)]
    have h : ((n + 1 : Nat) : Int) - 1 = (n : Int) := by omega
    rw [h, asNat_natCast, ih]
    ring

theorem pow2_eq (e : Nat) : pow2 e = 2 ^ e := by
  rw [pow2, pow_eq]
  have h : (2 : Int) ^ e = ((2 ^ e : Nat) : Int) := by norm_num
  rw [h, asNat_natCast]

theorem pow2_values :
    pow2 0 = 1 ∧ pow2 1 = 2 ∧ pow2 2 = 4 ∧ pow2 3 = 8 ∧ pow2 4 = 16 ∧
    pow2 5 = 32 ∧ pow2 6 = 64 ∧ pow2 7 = 128 ∧ pow2 8 = 256 ∧ pow2 9 = 512 ∧
    pow2 10 = 1024 ∧ pow2 11 = 2048 ∧ pow2 12 = 4096 ∧ pow2 13 = 8192 ∧
    pow2 14 = 16384 ∧ pow2 15 = 32768 ∧ pow2 16 = 65536 := by
  simp only [pow2_eq]
  decide

theorem pow2_add (a b : Nat) : pow2 (a + b) = pow2 a * pow2 b := by
  rw [pow2_eq, pow2_eq, pow2_eq, pow_add]

theorem pow2_succ (e : Nat) : pow2 (e + 1) = 2 * pow2 e := by
  rw [pow2_eq, pow2_eq, pow_succ, mul_comm]

theorem pow2_pos (e : Nat) : 0 < pow2 e := by
  rw [pow2_eq]
  positivity

theorem shiftRight_eq_div (w : Nat) (x : BitVec w) (n : Nat) :
    ((x >>> n).toNat : Int) = div (x.toNat : Int) (pow2 n : Int) := by
  have hp : ((pow2 n : Nat) : Int) ≠ 0 := by
    have := pow2_pos n
    omega
  rw [div_ne hp, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, pow2_eq]
  norm_cast

end FrodoAsm.Verus.Kem
