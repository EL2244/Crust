import Faest.Spec.Laws.GF
namespace Faest
open Lean.Grind
namespace GF
variable {n : Nat}

@[reducible] def ofNat' : (k : Nat) → OfNat (GF n) k
  | 0 => ⟨0⟩
  | 1 => ⟨1⟩
  | k + 2 => ⟨if k % 2 = 1 then 1 else 0⟩

def castN (k : Nat) : GF n := if k % 2 = 1 then 1 else 0

theorem ofNat'_eq (k : Nat) : (ofNat' (n := n) k).ofNat = castN k := by
  match k with
  | 0 => rfl
  | 1 => rfl
  | k + 2 => show (if k % 2 = 1 then (1 : GF n) else 0) = castN (k + 2)
             simp [castN]

theorem castN_succ (k : Nat) : (castN (k + 1) : GF n) = castN k + 1 := by
  unfold castN
  by_cases h : k % 2 = 1
  · rw [ite_eq_left h, ite_eq_right (by omega), GF.add_self]
  · rw [ite_eq_right h, ite_eq_left (by omega), GF.zero_add]

instance : Neg (GF n) := ⟨fun a => a⟩
instance : Sub (GF n) := ⟨fun a b => a + b⟩

instance instCommRing : CommRing (GF n) where
  natCast := ⟨castN⟩
  ofNat := ofNat'
  nsmul := ⟨fun k a => castN k * a⟩
  npow := inferInstanceAs (HPow (GF n) Nat (GF n))
  add_zero := GF.add_zero
  add_comm := GF.add_comm
  add_assoc := GF.add_assoc
  mul_assoc := GF.mul_assoc
  mul_one := GF.mul_one
  left_distrib := GF.mul_add
  zero_mul := GF.zero_mul
  pow_zero := GF.pow_zero
  pow_succ := GF.pow_succ
  ofNat_succ := fun a => by
    show (ofNat' (a + 1)).ofNat = (ofNat' a).ofNat + 1
    rw [ofNat'_eq, ofNat'_eq, castN_succ]
  ofNat_eq_natCast := fun a => ofNat'_eq a
  intCast := ⟨fun i => castN i.natAbs⟩
  zsmul := ⟨fun i a => castN i.natAbs * a⟩
  neg_add_cancel := GF.add_self
  sub_eq_add_neg := fun _ _ => rfl
  neg_zsmul := fun i a => by
    show castN (-i).natAbs * a = castN i.natAbs * a
    rw [Int.natAbs_neg]
  intCast_ofNat := fun a => (ofNat'_eq a).symm
  intCast_neg := fun i => by
    show castN (-i).natAbs = castN i.natAbs
    rw [Int.natAbs_neg]
  mul_comm := GF.mul_comm
  one_mul := GF.one_mul
  mul_zero := GF.mul_zero
  right_distrib := GF.add_mul

@[simp] theorem neg_eq (a : GF n) : -a = a := rfl
@[simp] theorem sub_eq_add (a b : GF n) : a - b = a + b := rfl
theorem add_eq_zero_iff {a b : GF n} : a + b = 0 ↔ a = b := by
  constructor
  · intro h
    have : a + (a + b) = a := by rw [h, GF.add_zero]
    rw [← GF.add_assoc, GF.add_self, GF.zero_add] at this; exact this.symm
  · rintro rfl; exact GF.add_self _

/-- `GF n` is a field. -/
class IsField (n : Nat) : Prop where
  pos : 0 < n
  noZeroDiv : ∀ a b : GF n, a * b = 0 → a = 0 ∨ b = 0

theorem zero_ne_one_of_pos (h : 0 < n) : (0 : GF n) ≠ 1 := by
  intro e
  have := congrArg (fun a : GF n => a.val.getLsbD 0) e
  simp [h] at this

theorem isCharP_of_pos (h : 0 < n) : IsCharP (GF n) 2 where
  ofNat_ext_iff := fun {x y} => by
    show (ofNat' x).ofNat = (ofNat' y).ofNat ↔ _
    rw [ofNat'_eq, ofNat'_eq]; unfold castN
    have := zero_ne_one_of_pos h
    by_cases hx : x % 2 = 1 <;> by_cases hy : y % 2 = 1 <;> simp [hx, hy, this, this.symm] <;> omega

instance [h : IsField n] : IsCharP (GF n) 2 := isCharP_of_pos h.pos

theorem ofBool_mul (b : Bool) (a : GF n) : ofBool b * a = if b then a else 0 := by
  cases b
  · simp [GF.zero_mul]
  · simp [GF.mul_comm 1 a, GF.mul_one]
theorem bit_of_mul [h : IsField n] {w : GF n} (e : w * (1 + w) = 0) : ∃ b, w = ofBool b := by
  rcases h.noZeroDiv _ _ e with h0 | h1
  · exact ⟨false, h0⟩
  · exact ⟨true, (add_eq_zero_iff.1 h1).symm⟩

example [IsField n] (a b : GF n) : (a + b) * (a + b) = a ^ 2 + b * b + 0 := by grind
example (a b : GF n) : (a + b) * 1 = b + a := by grind

end GF
end Faest
