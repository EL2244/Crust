import Gyre.Band.Proof.Plan
/-! # Coordinates: the pair of a commitment and four low bits, against the pair of a scaled value and its high bits -/
noncomputable section
namespace Gyre.Band
open Classical Common
open Gyre.Online (offset)

theorem offset_le (d : Fq) : offset d ≤ 0 := by
  have := ZMod.val_lt d
  simp only [offset, q] at *; omega
theorem lt_offset (d : Fq) : -256 < offset d := by
  have := ZMod.val_lt d
  simp only [offset, q] at *; omega
theorem lift_cast (d x : Fq) : ((Online.lift d x : ℤ) : Fq) = x := by simp [Online.lift]
theorem lift_bounds (d x : Fq) : offset d ≤ Online.lift d x ∧ Online.lift d x < offset d + q := by
  have := ZMod.val_lt (x - ((offset d : ℤ) : Fq))
  simp only [Online.lift]; omega
theorem lift_of (d : Fq) {n : ℤ} (h0 : offset d ≤ n) (h1 : n < offset d + q) : Online.lift d (n : Fq) = n := by
  have e : ((n : Fq) - (offset d : ℤ)) = ((n - offset d : ℤ) : Fq) := by push_cast; rfl
  have h := ZMod.val_intCast (n := q) (n - offset d)
  rw [Int.emod_eq_of_lt (by omega) (by omega)] at h
  rw [Online.lift, e, h]; ring
theorem sixteen_ne : (16 : Fq) ≠ 0 := by
  have : ((16 : ℕ) : Fq) ≠ 0 := by rw [Ne, ZMod.natCast_eq_zero_iff]; norm_num [q]
  exact_mod_cast this

/-- `x = 16 (w + 261880) + u`. -/
def scaledOf (w : Fq) (u : ZMod 16) : Fq := 16 * (w + 261880) + (u.val : Fq)
theorem commitOf_scaled (d w : Fq) (u : ZMod 16) :
    commitOf d (u - (Online.lift d (scaledOf w u) : ℤ)) (scaledOf w u) = w := by
  rw [commitOf, sub_add_cancel, scaledOf, add_sub_cancel_right, mul_div_cancel_left₀ _ sixteen_ne, add_sub_cancel_right]
theorem scaled_commitOf (d x : Fq) (w1 : ZMod 16) :
    scaledOf (commitOf d w1 x) (w1 + (Online.lift d x : ℤ)) = x := by
  rw [scaledOf, commitOf, sub_add_cancel, mul_div_cancel₀ _ sixteen_ne, sub_add_cancel]
/-- The map from `(w, u)` to `(w₁, x)` is a bijection. -/
def coords (d : Fq) : Fq × ZMod 16 ≃ ZMod 16 × Fq where
  toFun p := (p.2 - (Online.lift d (scaledOf p.1 p.2) : ℤ), scaledOf p.1 p.2)
  invFun p := (commitOf d p.1 p.2, p.1 + (Online.lift d p.2 : ℤ))
  left_inv p := Prod.ext (commitOf_scaled d p.1 p.2) (sub_add_cancel _ _)
  right_inv p := by
    have e := scaled_commitOf d p.2 p.1
    exact Prod.ext (by dsimp only; rw [e, add_sub_cancel_right]) e
/-- The same for vectors. -/
def coordsVec (d : Vec 6 Fq) : Vec 6 Fq × Vec 6 (ZMod 16) ≃ Vec 6 (ZMod 16) × Vec 6 Fq where
  toFun p := (fun k => (coords (d k) (p.1 k, p.2 k)).1, fun k => (coords (d k) (p.1 k, p.2 k)).2)
  invFun p := (fun k => ((coords (d k)).symm (p.1 k, p.2 k)).1, fun k => ((coords (d k)).symm (p.1 k, p.2 k)).2)
  left_inv p := by simp
  right_inv p := by simp
theorem coordsVec_symm_fst (d : Vec 6 Fq) (p : Vec 6 (ZMod 16) × Vec 6 Fq) :
    ((coordsVec d).symm p).1 = fun k => commitOf (d k) (p.1 k) (p.2 k) := rfl

/-- If the window below `x` does not cross the end of the lift, the commitment falls by the mask. -/
theorem commitOf_sub (d x : Fq) (w1 : ZMod 16) (a : ℕ) (h : offset d ≤ Online.lift d x - 16 * a) :
    commitOf d w1 (x - 16 * (a : Fq)) = commitOf d w1 x - a := by
  have hb := lift_bounds d x
  have e : x - 16 * (a : Fq) = ((Online.lift d x - 16 * a : ℤ) : Fq) := by push_cast; rw [lift_cast]
  have hl : Online.lift d (x - 16 * (a : Fq)) = Online.lift d x - 16 * a := by rw [e]; exact lift_of d h (by omega)
  have h16 : ((Online.lift d x - 16 * a : ℤ) : ZMod 16) = (Online.lift d x : ℤ) := by
    push_cast
    rw [show (16 : ZMod 16) = 0 from rfl, zero_mul, sub_zero]
  rw [commitOf, commitOf, hl, h16]
  have := sixteen_ne
  field_simp
  ring
/-- If the window below `x` does not cross 0, the nonce falls by the mask. -/
theorem nonceOf_sub (x : Fq) (a : ℕ) (h : 8 * a ≤ x.val) : nonceOf (x - 8 * (a : Fq)) = nonceOf x - a := by
  have hx := ZMod.val_lt x
  have e : x - 8 * (a : Fq) = ((x.val - 8 * a : ℕ) : Fq) := by rw [Nat.cast_sub h]; simp
  rw [nonceOf, nonceOf, e, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega),
    show (x.val - 8 * a) / 8 = x.val / 8 - a by omega, Nat.cast_sub (by omega)]
  ring
/-- Masks under `2^15` give distinct nonces. -/
theorem nonceOf_inj (x : Fq) : Function.Injective fun a : Fin 32768 => nonceOf (x - 8 * (a.val : Fq)) := by
  intro a b h
  have key (c : Fin 32768) : (((x - 8 * (c.val : Fq)).val : ℕ) : ℤ) = ((x.val : ℤ) - 8 * c.val) % q := by
    rw [← ZMod.val_intCast]; congr 2; push_cast; simp
  have ha := key a; have hb := key b
  have h1 : (((x - 8 * (a.val : Fq)).val / 8 : ℕ) : Fq) = (((x - 8 * (b.val : Fq)).val / 8 : ℕ) : Fq) :=
    sub_left_injective h
  have la := ZMod.val_lt (x - 8 * (a.val : Fq)); have lb := ZMod.val_lt (x - 8 * (b.val : Fq))
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1
  have hx := ZMod.val_lt x
  have := a.isLt; have := b.isLt
  generalize (x - 8 * (a.val : Fq)).val = m at *
  generalize (x - 8 * (b.val : Fq)).val = n at *
  generalize x.val = y at *
  simp only [q, Nat.cast_ofNat] at *
  have ca : (m : ℤ) = y - 8 * a.val ∨ (m : ℤ) = y - 8 * a.val + 8380417 := by omega
  have cb : (n : ℤ) = y - 8 * b.val ∨ (n : ℤ) = y - 8 * b.val + 8380417 := by omega
  clear ha hb
  exact Fin.ext (by omega)
end Gyre.Band
