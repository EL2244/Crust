import Shamir.Spec.Polynomials
import Faest.Spec.Laws.Poly
import Faest.Proof.Bits
/-! The small fields. -/
namespace Faest.Shamir.Small
open Lean.Grind
open List (range)
variable {ν : Nat}

def all (ν : Nat) : List (Small ν) := (range (2 ^ ν)).map ofNat
theorem mem_all (a : Small ν) : a ∈ all ν :=
  List.mem_map.2 ⟨a.val.toNat, List.mem_range.2 a.val.isLt, by cases a; simp [ofNat]⟩

def facts (ν : Nat) : Bool :=
  (modulus ν).log2 = ν && modulus ν ≠ 0 &&
  ((all ν).all fun a => (a = ofNat 0 || mul a (inverse a) = ofNat 1) && mul (root a) (root a) = a &&
    sumOf (range ν) (fun p => if trace (mul (basis ν p) a) then basis ν p else ofNat 0) = a &&
    trace (mul a a) = trace a &&
    (all ν).all fun b => trace (add a b) = (trace a ^^ trace b)) &&
  ((range ν).all fun p => (range ν).all fun q => trace (mul (basis ν p) (basis ν q)) = decide (p = q)) &&
  sumOf (range ν) (basis ν) = ofNat 1

class Ok (ν : Nat) : Prop where
  two : 2 ≤ ν
  facts : facts ν = true

theorem ok {ν} (h : 2 ≤ ν) (h' : ν ≤ 6) : Ok ν := by
  refine ⟨h, ?_⟩
  have : ν = 2 ∨ ν = 3 ∨ ν = 4 ∨ ν = 5 ∨ ν = 6 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

instance : Zero (Small ν) := ⟨ofNat 0⟩
instance : One (Small ν) := ⟨ofNat 1⟩
instance : Add (Small ν) := ⟨add⟩
instance : Mul (Small ν) := ⟨mul⟩
instance : Neg (Small ν) := ⟨fun a => a⟩
instance : Sub (Small ν) := ⟨add⟩
def npow (a : Small ν) : Nat → Small ν | 0 => 1 | k + 1 => npow a k * a
instance : HPow (Small ν) Nat (Small ν) := ⟨npow⟩

@[simp] theorem add_eq (a b : Small ν) : add a b = a + b := rfl
@[simp] theorem mul_eq (a b : Small ν) : mul a b = a * b := rfl
@[simp] theorem zero_eq : (ofNat 0 : Small ν) = 0 := rfl
@[simp] theorem one_eq : (ofNat 1 : Small ν) = 1 := rfl

theorem ext {a b : Small ν} (h : a.val = b.val) : a = b := by cases a; cases b; simp_all
theorem ext_toNat {a b : Small ν} (h : a.val.toNat = b.val.toNat) : a = b := ext (BitVec.eq_of_toNat_eq h)
theorem val_add (a b : Small ν) : (a + b).val = a.val ^^^ b.val := rfl
theorem val_zero : (0 : Small ν).val = 0#ν := rfl
protected theorem add_self (a : Small ν) : a + a = 0 := ext (by simp [val_add, val_zero])
protected theorem add_zero (a : Small ν) : a + 0 = a := ext (by simp [val_add, val_zero])
protected theorem add_comm (a b : Small ν) : a + b = b + a := ext (BitVec.xor_comm _ _)
protected theorem add_assoc (a b c : Small ν) : a + b + c = a + (b + c) := ext (BitVec.xor_assoc _ _ _)
protected theorem zero_add (a : Small ν) : 0 + a = a := by rw [Small.add_comm, Small.add_zero]

variable [h : Ok ν]

theorem mod_log : (modulus ν).log2 = ν := by have := h.facts; simp only [facts, Bool.and_eq_true, decide_eq_true_eq] at this; exact this.1.1.1.1
theorem mod_ne : modulus ν ≠ 0 := by have := h.facts; simp only [facts, Bool.and_eq_true, decide_eq_true_eq] at this; exact this.1.1.1.2
theorem toNat_lt (a : Small ν) : a.val.toNat < 2 ^ (modulus ν).log2 := by rw [mod_log]; exact a.val.isLt
theorem toNat_mul (a b : Small ν) : (a * b).val.toNat = pmod (clmul a.val.toNat b.val.toNat) (modulus ν) := by
  show (BitVec.ofNat ν _).toNat = _
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  have := pmod_lt (mod_ne (ν := ν)) (clmul a.val.toNat b.val.toNat)
  rwa [mod_log] at this
omit h in
theorem toNat_add (a b : Small ν) : (a + b).val.toNat = a.val.toNat ^^^ b.val.toNat := by simp [val_add]
theorem mul_cong (a b : Small ν) : Cong (modulus ν) (a * b).val.toNat (clmul a.val.toNat b.val.toNat) := by
  rw [toNat_mul]; exact Cong.pmod mod_ne _
theorem eq_of_cong {a b : Small ν} (e : Cong (modulus ν) a.val.toNat b.val.toNat) : a = b :=
  ext_toNat (e.eq_of_lt mod_ne a.toNat_lt b.toNat_lt)
theorem toNat_one : (1 : Small ν).val.toNat = 1 := by
  have : 1 < 2 ^ ν := Nat.one_lt_two_pow (by have := h.two; omega)
  show (BitVec.ofNat ν 1).toNat = 1
  simp [Nat.mod_eq_of_lt this]
protected theorem mul_comm (a b : Small ν) : a * b = b * a := ext_toNat (by rw [toNat_mul, toNat_mul, clmul_comm])
protected theorem mul_assoc (a b c : Small ν) : a * b * c = a * (b * c) :=
  eq_of_cong <| (mul_cong _ _).trans <| ((mul_cong a b).mul_right _).trans <|
    (Cong.of_eq (clmul_assoc _ _ _)).trans <| ((mul_cong _ _).trans ((mul_cong b c).mul_left _)).symm
protected theorem mul_one (a : Small ν) : a * 1 = a :=
  eq_of_cong <| (mul_cong _ _).trans <| Cong.of_eq (by rw [toNat_one, clmul_one])
protected theorem mul_add (a b c : Small ν) : a * (b + c) = a * b + a * c :=
  ext_toNat (by rw [toNat_add, toNat_mul, toNat_mul, toNat_mul, toNat_add, clmul_xor_right, pmod_xor mod_ne])
protected theorem zero_mul (a : Small ν) : 0 * a = 0 := ext_toNat (by rw [toNat_mul]; simp [val_zero])
protected theorem one_mul (a : Small ν) : 1 * a = a := by rw [Small.mul_comm, Small.mul_one]
protected theorem mul_zero (a : Small ν) : a * 0 = 0 := by rw [Small.mul_comm, Small.zero_mul]
protected theorem add_mul (a b c : Small ν) : (a + b) * c = a * c + b * c := by
  rw [Small.mul_comm, Small.mul_add, Small.mul_comm c, Small.mul_comm c]
theorem zero_ne_one : (0 : Small ν) ≠ 1 := fun e => by
  have := congrArg (·.val.toNat) e
  simp only [toNat_one, val_zero] at this
  simp at this

@[reducible] def ofNat' : (k : Nat) → OfNat (Small ν) k
  | 0 => ⟨0⟩
  | 1 => ⟨1⟩
  | k + 2 => ⟨if k % 2 = 1 then 1 else 0⟩
def castN (k : Nat) : Small ν := if k % 2 = 1 then 1 else 0
omit h in
theorem ofNat'_eq (k : Nat) : (ofNat' (ν := ν) k).ofNat = castN k := by
  match k with
  | 0 => rfl
  | 1 => rfl
  | k + 2 => show (if k % 2 = 1 then (1 : Small ν) else 0) = castN (k + 2)
             simp [castN]
omit h in
theorem castN_succ (k : Nat) : (castN (k + 1) : Small ν) = castN k + 1 := by
  unfold castN
  by_cases h : k % 2 = 1
  · rw [ite_eq_left h, ite_eq_right (by omega), Small.add_self]
  · rw [ite_eq_right h, ite_eq_left (by omega), Small.zero_add]

instance : CommRing (Small ν) where
  natCast := ⟨castN⟩
  ofNat := ofNat'
  nsmul := ⟨fun k a => castN k * a⟩
  npow := inferInstanceAs (HPow (Small ν) Nat (Small ν))
  add_zero := Small.add_zero
  add_comm := Small.add_comm
  add_assoc := Small.add_assoc
  mul_assoc := Small.mul_assoc
  mul_one := Small.mul_one
  left_distrib := Small.mul_add
  zero_mul := Small.zero_mul
  pow_zero := fun _ => rfl
  pow_succ := fun _ _ => rfl
  ofNat_succ := fun a => by
    show (ofNat' (a + 1)).ofNat = (ofNat' a).ofNat + 1
    rw [ofNat'_eq, ofNat'_eq, castN_succ]
  ofNat_eq_natCast := fun a => ofNat'_eq a
  intCast := ⟨fun i => castN i.natAbs⟩
  zsmul := ⟨fun i a => castN i.natAbs * a⟩
  neg_add_cancel := Small.add_self
  sub_eq_add_neg := fun _ _ => rfl
  neg_zsmul := fun i a => by
    show castN (-i).natAbs * a = castN i.natAbs * a
    rw [Int.natAbs_neg]
  intCast_ofNat := fun a => (ofNat'_eq a).symm
  intCast_neg := fun i => by
    show castN (-i).natAbs = castN i.natAbs
    rw [Int.natAbs_neg]
  mul_comm := Small.mul_comm
  one_mul := Small.one_mul
  mul_zero := Small.mul_zero
  right_distrib := Small.add_mul

instance : IsCharP (Small ν) 2 where
  ofNat_ext_iff := fun {x y} => by
    show (ofNat' x).ofNat = (ofNat' y).ofNat ↔ _
    rw [ofNat'_eq, ofNat'_eq]; unfold castN
    have := zero_ne_one (ν := ν)
    by_cases hx : x % 2 = 1 <;> by_cases hy : y % 2 = 1 <;> simp [hx, hy, this, this.symm] <;> omega

theorem per (a : Small ν) : ((a = 0 ∨ a * inverse a = 1) ∧ root a * root a = a) ∧
    sumOf (range ν) (fun p => if trace (basis ν p * a) then basis ν p else 0) = a ∧ trace (a * a) = trace a ∧
    ∀ b, trace (a + b) = (trace a ^^ trace b) := by
  have := h.facts
  simp only [facts, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at this
  obtain ⟨⟨⟨a, b⟩, c⟩, d⟩ := this.1.1.2 a (mem_all a)
  exact ⟨a, b, c, fun x => d x (mem_all x)⟩

theorem mul_inverse {a : Small ν} (n : a ≠ 0) : a * inverse a = 1 := (per a).1.1.resolve_left n
theorem root_sq (a : Small ν) : root a * root a = a := (per a).1.2
theorem expand (a : Small ν) : sumOf (range ν) (fun p => if trace (basis ν p * a) then basis ν p else 0) = a := (per a).2.1
theorem trace_sq (a : Small ν) : trace (a * a) = trace a := (per a).2.2.1
theorem trace_add (a b : Small ν) : trace (a + b) = (trace a ^^ trace b) := (per a).2.2.2 b
theorem trace_zero : trace (0 : Small ν) = false := by
  have := trace_add (0 : Small ν) 0; rw [Small.add_zero] at this; simpa using this
theorem dual {p q} (hp : p < ν) (hq : q < ν) : trace (basis ν p * basis ν q) = decide (p = q) := by
  have := h.facts
  simp only [facts, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at this
  exact this.1.2 p hp q hq
theorem trace_basis {p} (hp : p < ν) : trace (basis ν p) = true := by rw [← trace_sq, dual hp hp]; simp
theorem eq_zero_of_mul {a b : Small ν} (e : a * b = 0) (n : a ≠ 0) : b = 0 := by
  have := mul_inverse n; grind
theorem mul_ne_zero {a b : Small ν} (n : a ≠ 0) (m : b ≠ 0) : a * b ≠ 0 := fun e => m (eq_zero_of_mul e n)
theorem inverse_ne {a : Small ν} (n : a ≠ 0) : inverse a ≠ 0 := fun e => by
  have := mul_inverse n; rw [e, Small.mul_zero] at this; exact zero_ne_one this
theorem add_ne {a b : Small ν} (n : a ≠ b) : a + b ≠ 0 := fun e => n (by grind)

end Faest.Shamir.Small
