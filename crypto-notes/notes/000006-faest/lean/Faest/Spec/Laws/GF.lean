import Faest.Spec.Laws.Poly
/-! The ring laws of `GF n`. -/
namespace Faest

set_option exponentiation.threshold 1000 in
theorem modulus_bounds (n : Nat) : 2 ^ n ≤ modulus n ∧ modulus n < 2 ^ (n + 1) := by
  unfold modulus
  have := Nat.two_pow_pos n
  refine ⟨by omega, ?_⟩
  split <;> first | decide | omega

theorem modulus_ne_zero (n : Nat) : modulus n ≠ 0 := by
  have := modulus_bounds n; have := Nat.two_pow_pos n; omega

theorem log2_modulus (n : Nat) : (modulus n).log2 = n :=
  (Nat.log2_eq_iff (modulus_ne_zero n)).2 (modulus_bounds n)

namespace GF
variable {n : Nat}

@[ext] theorem ext {a b : GF n} (h : a.val = b.val) : a = b := by cases a; cases b; simp_all

theorem ext_toNat {a b : GF n} (h : a.val.toNat = b.val.toNat) : a = b := ext (BitVec.eq_of_toNat_eq h)

@[simp] theorem val_zero : (0 : GF n).val = 0 := rfl
@[simp] theorem val_one : (1 : GF n).val = 1 := rfl
@[simp] theorem val_add (a b : GF n) : (a + b).val = a.val ^^^ b.val := rfl
theorem mk_xor (a b : BitVec n) : (⟨a ^^^ b⟩ : GF n) = ⟨a⟩ + ⟨b⟩ := rfl

theorem toNat_lt (a : GF n) : a.val.toNat < 2 ^ (modulus n).log2 := by
  rw [log2_modulus]; exact a.val.isLt

theorem toNat_mul (a b : GF n) :
    (a * b).val.toNat = pmod (clmul a.val.toNat b.val.toNat) (modulus n) := by
  show (BitVec.ofNat n _).toNat = _
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  have := pmod_lt (modulus_ne_zero n) (clmul a.val.toNat b.val.toNat)
  rwa [log2_modulus] at this

theorem toNat_add (a b : GF n) : (a + b).val.toNat = a.val.toNat ^^^ b.val.toNat := by simp

theorem mul_cong (a b : GF n) :
    Cong (modulus n) (a * b).val.toNat (clmul a.val.toNat b.val.toNat) := by
  rw [toNat_mul]; exact Cong.pmod (modulus_ne_zero n) _

theorem eq_of_cong {a b : GF n} (h : Cong (modulus n) a.val.toNat b.val.toNat) : a = b :=
  ext_toNat (h.eq_of_lt (modulus_ne_zero n) a.toNat_lt b.toNat_lt)

theorem one_cong : Cong (modulus n) (1 : GF n).val.toNat 1 := by
  cases n with
  | zero => exact ⟨1, by decide⟩
  | succ n =>
    apply Cong.of_eq
    have : 1 < 2 ^ (n + 1) := Nat.one_lt_two_pow (by omega)
    simp [Nat.mod_eq_of_lt this]

protected theorem add_self (a : GF n) : a + a = 0 := ext (by simp)
protected theorem add_zero (a : GF n) : a + 0 = a := ext (by simp)
protected theorem zero_add (a : GF n) : 0 + a = a := ext (by simp)
protected theorem add_comm (a b : GF n) : a + b = b + a := ext (BitVec.xor_comm _ _)
protected theorem add_assoc (a b c : GF n) : a + b + c = a + (b + c) := ext (BitVec.xor_assoc _ _ _)
protected theorem mul_comm (a b : GF n) : a * b = b * a :=
  ext_toNat (by rw [toNat_mul, toNat_mul, clmul_comm])
protected theorem mul_assoc (a b c : GF n) : a * b * c = a * (b * c) :=
  eq_of_cong <| (mul_cong _ _).trans <| ((mul_cong a b).mul_right _).trans <|
    (Cong.of_eq (clmul_assoc _ _ _)).trans <| ((mul_cong _ _).trans ((mul_cong b c).mul_left _)).symm
protected theorem mul_one (a : GF n) : a * 1 = a :=
  eq_of_cong <| (mul_cong _ _).trans <| (one_cong.mul_left _).trans (Cong.of_eq (clmul_one _))
protected theorem mul_add (a b c : GF n) : a * (b + c) = a * b + a * c :=
  ext_toNat (by rw [toNat_add, toNat_mul, toNat_mul, toNat_mul, toNat_add, clmul_xor_right,
    pmod_xor (modulus_ne_zero n)])
protected theorem zero_mul (a : GF n) : 0 * a = 0 := ext_toNat (by rw [toNat_mul]; simp)
protected theorem one_mul (a : GF n) : 1 * a = a := by rw [GF.mul_comm, GF.mul_one]
protected theorem mul_zero (a : GF n) : a * 0 = 0 := by rw [GF.mul_comm, GF.zero_mul]
protected theorem add_mul (a b c : GF n) : (a + b) * c = a * c + b * c := by
  rw [GF.mul_comm, GF.mul_add, GF.mul_comm c, GF.mul_comm c]
protected theorem pow_zero (a : GF n) : a ^ 0 = 1 := rfl
protected theorem pow_succ (a : GF n) (k : Nat) : a ^ (k + 1) = a ^ k * a := rfl

@[simp] theorem ofBool_false : (ofBool false : GF n) = 0 := rfl
@[simp] theorem ofBool_true : (ofBool true : GF n) = 1 := rfl
theorem ofBool_xor (a b : Bool) : (ofBool (a ^^ b) : GF n) = ofBool a + ofBool b := by
  cases a <;> cases b <;> simp [GF.add_self, GF.add_zero, GF.zero_add]
theorem ofBool_and (a b : Bool) : (ofBool (a && b) : GF n) = ofBool a * ofBool b := by
  cases a <;> cases b <;> simp [GF.mul_one, GF.mul_zero]

end GF
end Faest
