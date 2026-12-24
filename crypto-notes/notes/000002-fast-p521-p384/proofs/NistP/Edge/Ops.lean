import NistP.Edge.Core
/-!
# Operations in plain arithmetic

`Op.eval` on unsigned types, and on signed ones for values in range, as arithmetic on `Nat`.
-/
set_option linter.deprecated false
namespace NistP.Edge
namespace Ty

theorem val_unsigned {t : Ty} (h : t.signed = false) (n : Nat) : t.val n = n := by simp [val, h]

theorem val_small {t : Ty} {n : Nat} (h : 2 * n < 2 ^ t.bits) : t.val n = n := by
  simp only [val]; split
  · rename_i h2; omega
  · rfl

theorem two_pow (w : Nat) : (2 : Int) ^ w = ((2 ^ w : Nat) : Int) := by simp

theorem pat_nat (t : Ty) (z : Nat) : t.pat z = z % 2 ^ t.bits := by
  simp only [pat]; rw [two_pow, ← Int.natCast_emod, Int.toNat_natCast]

theorem pat_sub {t : Ty} {a b : Nat} (h : b ≤ a) : t.pat ((a : Int) - b) = (a - b) % 2 ^ t.bits := by
  rw [← Int.natCast_sub h, pat_nat]

theorem fit_wraps {t : Ty} (h : t.wraps = true) (z : Int) : t.fit z = some (t.pat z) := by simp [fit, h]

theorem fit_nat {t : Ty} (hs : t.signed = false) {z : Nat} (hz : z < 2 ^ t.bits) : t.fit z = some z := by
  simp only [fit, pat_nat, Nat.mod_eq_of_lt hz, val_unsigned hs, or_true, ite_true]

theorem fit_small {t : Ty} {z : Nat} (hz : 2 * z < 2 ^ t.bits) : t.fit z = some z := by
  have : z < 2 ^ t.bits := by omega
  simp only [fit, pat_nat, Nat.mod_eq_of_lt this, val_small hz, or_true, ite_true]

end Ty

namespace Op
variable {t : Ty} {a b : Nat}

theorem add_wrap (hs : t.signed = false) (hw : t.wraps = true) : Op.eval .add t a b = some ((a + b) % 2 ^ t.bits) := by
  simp [Op.eval, Ty.val_unsigned hs, Ty.fit_wraps hw, ← Int.natCast_add, Ty.pat_nat]
theorem add_lt (hs : t.signed = false) (h : a + b < 2 ^ t.bits) : Op.eval .add t a b = some (a + b) := by
  simp only [Op.eval, Ty.val_unsigned hs, ← Int.natCast_add, Ty.fit_nat hs h]
theorem add_small (ha : 2 * a < 2 ^ t.bits) (hb : 2 * b < 2 ^ t.bits) (h : 2 * (a + b) < 2 ^ t.bits) :
    Op.eval .add t a b = some (a + b) := by
  simp only [Op.eval, Ty.val_small ha, Ty.val_small hb, ← Int.natCast_add, Ty.fit_small h]

theorem sub_le (hs : t.signed = false) (hba : b ≤ a) (ha : a < 2 ^ t.bits) : Op.eval .sub t a b = some (a - b) := by
  simp only [Op.eval, Ty.val_unsigned hs, ← Int.natCast_sub hba, Ty.fit_nat hs (show a - b < 2 ^ t.bits by omega)]
theorem sub_wrap (hs : t.signed = false) (hw : t.wraps = true) (hb : b < 2 ^ t.bits) :
    Op.eval .sub t a b = some ((a + (2 ^ t.bits - b)) % 2 ^ t.bits) := by
  simp only [Op.eval, Ty.val_unsigned hs, Ty.fit_wraps hw, Option.some.injEq]
  rw [← Ty.pat_nat]
  simp only [Ty.pat]
  congr 1
  rw [Ty.two_pow, Int.natCast_add, Int.natCast_sub (Nat.le_of_lt hb), show (a : Int) + ((2 ^ t.bits : Nat) - b) = (a - b) + ((2 ^ t.bits : Nat) : Int) by omega,
    Int.add_emod_right]
theorem sub_small (ha : 2 * a < 2 ^ t.bits) (hb : 2 * b < 2 ^ t.bits) (hba : b ≤ a) : Op.eval .sub t a b = some (a - b) := by
  simp only [Op.eval, Ty.val_small ha, Ty.val_small hb, ← Int.natCast_sub hba, Ty.fit_small (show 2 * (a - b) < 2 ^ t.bits by omega)]

theorem mul_wrap (hs : t.signed = false) (hw : t.wraps = true) : Op.eval .mul t a b = some (a * b % 2 ^ t.bits) := by
  simp [Op.eval, Ty.val_unsigned hs, Ty.fit_wraps hw, ← Int.natCast_mul, Ty.pat_nat]
theorem mul_lt (hs : t.signed = false) (h : a * b < 2 ^ t.bits) : Op.eval .mul t a b = some (a * b) := by
  simp only [Op.eval, Ty.val_unsigned hs, ← Int.natCast_mul, Ty.fit_nat hs h]
theorem mul_small (ha : 2 * a < 2 ^ t.bits) (hb : 2 * b < 2 ^ t.bits) (h : 2 * (a * b) < 2 ^ t.bits) :
    Op.eval .mul t a b = some (a * b) := by
  simp only [Op.eval, Ty.val_small ha, Ty.val_small hb, ← Int.natCast_mul, Ty.fit_small h]

theorem div_unsigned (hs : t.signed = false) (hb : b ≠ 0) (ha : a < 2 ^ t.bits) : Op.eval .div t a b = some (a / b) := by
  simp only [Op.eval, hb, ite_false, Ty.val_unsigned hs, Int.tdiv_eq_ediv_of_nonneg (Int.natCast_nonneg a), ← Int.natCast_ediv,
    Ty.fit_nat hs (show a / b < 2 ^ t.bits from Nat.lt_of_le_of_lt (Nat.div_le_self _ _) ha)]
theorem mod_unsigned (hs : t.signed = false) (hb : b ≠ 0) (ha : a < 2 ^ t.bits) : Op.eval .mod t a b = some (a % b) := by
  simp only [Op.eval, hb, ite_false, Ty.val_unsigned hs, Int.tdiv_eq_ediv_of_nonneg (Int.natCast_nonneg a), ← Int.natCast_ediv,
    Ty.fit_nat hs (show a / b < 2 ^ t.bits from Nat.lt_of_le_of_lt (Nat.div_le_self _ _) ha), Option.map_some,
    Int.tmod_eq_emod_of_nonneg (Int.natCast_nonneg a), ← Int.natCast_emod, Ty.pat_nat]
  congr 1; exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mod_le _ _) ha)

theorem and' : Op.eval .and t a b = some (a &&& b) := rfl
theorem or' : Op.eval .or t a b = some (a ||| b) := rfl
theorem xor' : Op.eval .xor t a b = some (a ^^^ b) := rfl

theorem shl_wrap (hs : t.signed = false) (hw : t.wraps = true) (hb : b < t.bits) :
    Op.eval .shl t a b = some ((a <<< b) % 2 ^ t.bits) := by
  simp only [Op.eval, hb, hw, Ty.val_unsigned hs, true_or, and_self, ite_true, Ty.fit_wraps hw, Option.some.injEq]
  rw [show (a : Int) * 2 ^ b = ((a <<< b : Nat) : Int) by simp [Nat.shiftLeft_eq], Ty.pat_nat]
theorem shl_lt (hs : t.signed = false) (hb : b < t.bits) (h : a <<< b < 2 ^ t.bits) : Op.eval .shl t a b = some (a <<< b) := by
  simp only [Op.eval, hb, Ty.val_unsigned hs, Int.natCast_nonneg, or_true, and_self, ite_true]
  rw [show (a : Int) * 2 ^ b = ((a <<< b : Nat) : Int) by simp [Nat.shiftLeft_eq], Ty.fit_nat hs h]
theorem shr_unsigned (hs : t.signed = false) (hb : b < t.bits) (ha : a < 2 ^ t.bits) : Op.eval .shr t a b = some (a >>> b) := by
  simp only [Op.eval, hb, ite_true, Ty.val_unsigned hs, Option.some.injEq, ← Int.natCast_shiftRight, Ty.pat_nat]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) ha)

theorem lt_unsigned (hs : t.signed = false) : Op.eval .lt t a b = some (decide (a < b)).toNat := by
  simp [Op.eval, Ty.val_unsigned hs]
theorem le_unsigned (hs : t.signed = false) : Op.eval .le t a b = some (decide (a ≤ b)).toNat := by
  simp [Op.eval, Ty.val_unsigned hs]
theorem gt_unsigned (hs : t.signed = false) : Op.eval .gt t a b = some (decide (a > b)).toNat := by
  simp [Op.eval, Ty.val_unsigned hs]
theorem ge_unsigned (hs : t.signed = false) : Op.eval .ge t a b = some (decide (a ≥ b)).toNat := by
  simp [Op.eval, Ty.val_unsigned hs]
theorem lt_small (ha : 2 * a < 2 ^ t.bits) (hb : 2 * b < 2 ^ t.bits) : Op.eval .lt t a b = some (decide (a < b)).toNat := by
  simp [Op.eval, Ty.val_small ha, Ty.val_small hb]
theorem le_small (ha : 2 * a < 2 ^ t.bits) (hb : 2 * b < 2 ^ t.bits) : Op.eval .le t a b = some (decide (a ≤ b)).toNat := by
  simp [Op.eval, Ty.val_small ha, Ty.val_small hb]
theorem gt_small (ha : 2 * a < 2 ^ t.bits) (hb : 2 * b < 2 ^ t.bits) : Op.eval .gt t a b = some (decide (a > b)).toNat := by
  simp [Op.eval, Ty.val_small ha, Ty.val_small hb]
theorem ge_small (ha : 2 * a < 2 ^ t.bits) (hb : 2 * b < 2 ^ t.bits) : Op.eval .ge t a b = some (decide (a ≥ b)).toNat := by
  simp [Op.eval, Ty.val_small ha, Ty.val_small hb]
theorem eq' : Op.eval .eq t a b = some (a == b).toNat := rfl
theorem ne' : Op.eval .ne t a b = some (a != b).toNat := rfl

end Op

theorem cast_unsigned {s : Ty} (hs : s.signed = false) (t : Ty) (a : Nat) : t.pat (s.val a) = a % 2 ^ t.bits := by
  rw [Ty.val_unsigned hs, Ty.pat_nat]
theorem cast_small {s : Ty} {a : Nat} (ha : 2 * a < 2 ^ s.bits) (t : Ty) : t.pat (s.val a) = a % 2 ^ t.bits := by
  rw [Ty.val_small ha, Ty.pat_nat]

end NistP.Edge
