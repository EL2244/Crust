import Small.Bridge.Rel
/-! Operations on words against operations on numbers. -/
namespace Small.Bridge
open Isa Isa.Core

/-- The low w bits. -/
def lo (w : Nat) (x : W) : W := if w < 64 then x.ext 0 w else x
theorem eval_trunc (w : Nat) (e : E) (y nx ρ ld) : (e.trunc w).eval y nx ρ ld = lo w (e.eval y nx ρ ld) := by
  unfold E.trunc lo; split <;> rfl
theorem ext_toNat (x : W) (k n : Nat) : (x.ext k n).toNat = x.toNat >>> k % 2 ^ n := by
  unfold W.ext
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  exact Nat.lt_of_le_of_lt (Nat.le_trans (Nat.mod_le ..) (Nat.shiftRight_le ..)) x.isLt
theorem lo_toNat {w : Nat} (h : w ≤ 64) (x : W) : (lo w x).toNat = x.toNat % 2 ^ w := by
  unfold lo; split
  · rw [ext_toNat]; rfl
  · obtain rfl : w = 64 := by omega
    exact (Nat.mod_eq_of_lt x.isLt).symm
theorem mod_mod_pow {w : Nat} (h : w ≤ 64) (a : Nat) : a % 2 ^ 64 % 2 ^ w = a % 2 ^ w := Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 h)
variable {w : Nat} (h : w ≤ 64) (x y : W)
include h
theorem add_mod : (x + y).toNat % 2 ^ w = Alu.add.eval w (x.toNat % 2 ^ w) (y.toNat % 2 ^ w) := by
  rw [BitVec.toNat_add, mod_mod_pow h, Alu.eval, ← Nat.add_mod]
theorem mul_mod : (x * y).toNat % 2 ^ w = Alu.mul.eval w (x.toNat % 2 ^ w) (y.toNat % 2 ^ w) := by
  rw [BitVec.toNat_mul, mod_mod_pow h, Alu.eval, ← Nat.mul_mod]
theorem sub_mod : (x - y).toNat % 2 ^ w = Alu.sub.eval w (x.toNat % 2 ^ w) (y.toNat % 2 ^ w) := by
  rw [BitVec.toNat_sub, mod_mod_pow h, Alu.eval]
  obtain ⟨k, e⟩ : ∃ k, 2 ^ 64 = 2 ^ w * k := Nat.pow_dvd_pow 2 h
  have p := Nat.two_pow_pos w
  have hy := y.isLt
  have a := Nat.div_add_mod y.toNat (2 ^ w)
  have b := Nat.mod_lt y.toNat p
  have c := Nat.div_add_mod x.toNat (2 ^ w)
  have d : y.toNat / 2 ^ w < k := Nat.div_lt_of_lt_mul (e ▸ hy)
  obtain ⟨j, rfl⟩ : ∃ j, k = y.toNat / 2 ^ w + 1 + j := ⟨k - (y.toNat / 2 ^ w + 1), by omega⟩
  have : 2 ^ 64 - y.toNat + x.toNat = x.toNat % 2 ^ w + 2 ^ w - y.toNat % 2 ^ w + 2 ^ w * (j + x.toNat / 2 ^ w) := by
    rw [e, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_one]; omega
  rw [this, Nat.add_mul_mod_self_left]
omit h
theorem and_mod : (x &&& y).toNat % 2 ^ w = Alu.and.eval w (x.toNat % 2 ^ w) (y.toNat % 2 ^ w) := by
  rw [BitVec.toNat_and, Nat.and_mod_two_pow, Alu.eval]
theorem or_mod : (x ||| y).toNat % 2 ^ w = Alu.or.eval w (x.toNat % 2 ^ w) (y.toNat % 2 ^ w) := by
  rw [BitVec.toNat_or, Nat.or_mod_two_pow, Alu.eval]
theorem xor_mod : (x ^^^ y).toNat % 2 ^ w = Alu.xor.eval w (x.toNat % 2 ^ w) (y.toNat % 2 ^ w) := by
  rw [BitVec.toNat_xor, Nat.xor_mod_two_pow, Alu.eval]
theorem shl_toNat {n : W} (k : n.toNat < 64) (z : W) : (Op.eval .shl x n z).toNat = x.toNat <<< n.toNat % 2 ^ 64 := by
  simp only [Op.eval, k, if_true, BitVec.toNat_shiftLeft]
theorem shr_toNat {n : W} (k : n.toNat < 64) (z : W) : (Op.eval .shr x n z).toNat = x.toNat >>> n.toNat := by
  simp only [Op.eval, k, if_true, BitVec.toNat_ushiftRight]
theorem nat_toNat {n : Nat} (k : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt k]
theorem ofBool_toNat (p : Bool) : (W.ofBool p).toNat = p.toNat := by cases p <;> rfl
theorem ofBool_eq_zero (p : Bool) : W.ofBool p = 0 ↔ p = false := by cases p <;> decide
/-- The flags that a subtraction of words sets. -/
theorem compared_zf (c : Bool) : compared c x.toNat y.toNat .zf = W.ofBool (x - y = 0) := by
  have : (x - y = 0) ↔ x.toNat = y.toNat := ⟨fun e => congrArg _ (by bv_omega), fun e => by rw [BitVec.eq_of_toNat_eq e]; simp⟩
  simp only [this]; simp [compared, Loc.zf, Loc.cf]
theorem compared_sf (c : Bool) : compared c x.toNat y.toNat .sf = (x - y).ext 63 1 := by simp [compared, Loc.zf, Loc.cf, Loc.sf]
theorem compared_of (c : Bool) : compared c x.toNat y.toNat .of = Op.eval (.ovfSub 64) x y 0 := by
  simp [compared, Loc.zf, Loc.cf, Loc.sf, Loc.of, Machine.parity]
theorem compared_cf : compared true x.toNat y.toNat .cf = Op.eval (.borrow 64) x y 0 := by
  simp [compared, Op.eval, Nat.mod_eq_of_lt x.isLt, Nat.mod_eq_of_lt y.isLt]

end Small.Bridge
