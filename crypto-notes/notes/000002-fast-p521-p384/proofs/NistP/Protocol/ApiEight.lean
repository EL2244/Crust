import NistP.Protocol.ApiMoreExec
import NistP.Protocol.ShellFormulas
import NistP.Field.Batch

/-!
# Eight operations at once

Routines that work on eight inputs together share inversions, so that one zero scalar or invalid point
could spoil all eight results. Their contracts here ask that all eight scalars be non-zero and all
eight points finite. The model replaces the inputs of
each lane by stand-ins on its own; it computes the specification, in which the lanes are independent.
As in `NistP.Protocol.Shell`, points are elements of the group; `toAffine_all` is the conversion to affine
form for cores that return Jacobian coordinates. Cores that return affine points invert inside, which is
part of their contract here.
-/
namespace NistP
open Api Curve

namespace Api

theorem Status.code_lt (s : Status) : s.code < 4 := by cases s <;> decide

theorem packStatus_shift (l : List Status) {i : ℕ} (hi : i < l.length) :
    packStatus l >>> (2 * i) % 4 = l[i].code := by
  induction l generalizing i with
  | nil => simp at hi
  | cons s r ih =>
    have := s.code_lt
    cases i with
    | zero => simp only [packStatus, List.getElem_cons_zero, Nat.mul_zero, Nat.shiftRight_zero]; omega
    | succ i =>
      rw [List.getElem_cons_succ, ← ih (by simpa using hi), show 2 * (i + 1) = 2 + 2 * i by ring,
        Nat.shiftRight_add, packStatus, Nat.shiftRight_eq_div_pow _ 2]
      congr 2; omega

theorem lane_flatten {len : ℕ} (l : List Bytes) (h : ∀ b ∈ l, b.length = len) {i : ℕ}
    (hi : i < l.length) : lane len i l.flatten = l[i] := by
  induction l generalizing i with
  | nil => simp at hi
  | cons b l ih =>
    obtain ⟨hb, h⟩ := List.forall_mem_cons.1 h
    cases i with
    | zero => simp [lane, List.take_left' hb]
    | succ i =>
      rw [List.getElem_cons_succ, ← ih h (by simpa using hi), lane, lane, List.flatten_cons,
        Nat.mul_succ, Nat.add_comm, ← List.drop_drop, List.drop_left' hb]

/-- STATUS: In the result of eight operations whose outputs have `len` bytes, bits `2 i` and `2 i + 1`
of the returned number are the status of operation `i`, and element `i` of the output is its output. -/
theorem eight_lane {f : ℕ → Status × Bytes} {len : ℕ} (h : ∀ i, (f i).2.length = len) {i : ℕ}
    (hi : i < 8) : (eight f).1 >>> (2 * i) % 4 = (f i).1.code ∧ lane len i (eight f).2 = (f i).2 := by
  refine ⟨(packStatus_shift _ (by simpa using hi)).trans (by simp), ?_⟩
  refine (lane_flatten _ (fun b hb => ?_) (by simpa using hi)).trans (by simp)
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 hb
  exact h j

theorem eight_congr {f g : ℕ → Status × Bytes} (h : ∀ i < 8, f i = g i) : eight f = eight g := by
  unfold eight
  congr 2 <;> exact List.map_congr_left fun i hi => by rw [h i (List.mem_range.1 hi)]

/-- STATUS: Status and output of lane `i` of each function on eight inputs are those of the single
function on element `i` of the inputs. -/
theorem x8_lane (c : Params) (a b e : Bytes) {i : ℕ} (hi : i < 8) :
    let Lane := fun (len : ℕ) (r : ℕ × Bytes) (s : Status × Bytes) =>
      r.1 >>> (2 * i) % 4 = s.1.code ∧ lane len i r.2 = s.2
    let L := c.bytes
    Lane (2 * L) (mulBaseX8 c a) (mulBase c (lane L i a)) ∧
    Lane (2 * L) (mulX8 c a b) (mul c (lane L i a) (lane (2 * L) i b)) ∧
    Lane L (ecdhX8 c a b) (ecdh c (lane L i a) (lane (2 * L) i b)) ∧
    Lane (2 * L) (ecdsaSignX8 c a b e) (ecdsaSign c (lane L i a) (lane L i b) (lane L i e)) :=
  ⟨eight_lane (fun _ => (output_lengths c _ [] []).1) hi,
    eight_lane (fun _ => (output_lengths c _ _ []).2.1) hi,
    eight_lane (fun _ => (output_lengths c _ _ []).2.2.2.2.2.2.1) hi,
    eight_lane (fun _ => (output_lengths c _ _ _).2.2.2.2.2.1) hi⟩

end Api

/-- Routines on eight inputs, right if no scalar is zero and no point infinite. `base` and `mul` include
the conversion to affine form with its shared inversion. -/
structure Shell8 (C : Curve) where
  base : (ℕ → C.S) → ℕ → C.Point
  base_eq : ∀ k, (∀ i < 8, k i ≠ 0) → ∀ i < 8, base k i = k i • C.G
  mul : (ℕ → C.S) → (ℕ → C.Point) → ℕ → C.Point
  mul_eq : ∀ k P, (∀ i < 8, k i ≠ 0 ∧ P i ≠ 0) → ∀ i < 8, mul k P i = k i • P i
  inv : (ℕ → C.S) → ℕ → C.S
  inv_eq : ∀ k, (∀ i < 8, k i ≠ 0) → ∀ i < 8, inv k i = (k i)⁻¹

namespace Shell8
open Shell
variable {C : Curve} (sh : Shell C) (x : Shell8 C)

def mulBase (k : Bytes) : ℕ × Bytes :=
  let s := fun i => sh.nonzero (C.scalar (lane C.bytes i k))
  let R := x.base fun i => (s i).1
  eight fun i => finish true (!(s i).2) (2 * C.bytes) (C.encodeXY (R i))

noncomputable def mulPoint (k P : Bytes) : ℕ × Bytes :=
  let s := fun i => sh.nonzero (C.scalar (lane C.bytes i k))
  let Q := fun i => loadPoint C (lane (2 * C.bytes) i P)
  let R := x.mul (fun i => (s i).1) fun i => (Q i).1
  eight fun i => finish (Q i).2 (!(s i).2) (2 * C.bytes) (C.encodeXY (R i))

noncomputable def ecdh (k P : Bytes) : ℕ × Bytes :=
  let s := fun i => sh.nonzero (C.scalar (lane C.bytes i k))
  let Q := fun i => loadPoint C (lane (2 * C.bytes) i P)
  let R := x.mul (fun i => (s i).1) fun i => (Q i).1
  eight fun i => finish (Q i).2 (!(s i).2) C.bytes (beBytes C.bytes (C.xNat (R i)))

def ecdsaSign (d k e : Bytes) : ℕ × Bytes :=
  let key := fun i => sh.loadStrict (lane C.bytes i d)
  let nonce := fun i => sh.loadStrict (lane C.bytes i k)
  let R := x.base fun i => (nonce i).1
  let kinv := x.inv fun i => (nonce i).1
  eight fun i =>
    let r : C.S := C.xNat (R i)
    let s := (r * (key i).1 + C.scalar (lane C.bytes i e)) * kinv i
    finish ((key i).2 && (nonce i).2) (!(r = 0 || s = 0)) (2 * C.bytes)
      (beBytes C.bytes r.val ++ beBytes C.bytes s.val)

/-- STATUS: The models of `mul_base_x8`, `mul_x8`, `ecdh_x8` and `ecdsa_sign_x8` equal eight independent
calls for all strings, given routines on eight inputs that are right when all eight scalars are
non-zero and all eight points finite. So a zero scalar or an invalid input in one lane does not disturb
the others. -/
theorem eq_api (a b e : Bytes) :
    mulBase sh x a = Api.mulBaseX8 C.toParams a ∧ mulPoint sh x a b = Api.mulX8 C.toParams a b ∧
    ecdh sh x a b = Api.ecdhX8 C.toParams a b ∧
    ecdsaSign sh x a b e = Api.ecdsaSignX8 C.toParams a b e := by
  refine ⟨eight_congr fun i hi => ?_, eight_congr fun i hi => ?_, eight_congr fun i hi => ?_,
    eight_congr fun i hi => ?_⟩
  · rw [← sh.mulBase_eq, x.base_eq _ (fun j _ => sh.nonzero_ne _) i hi, Shell.mulBase,
      sh.base_eq _ (sh.nonzero_ne _)]
  · rw [← sh.mulPoint_eq, x.mul_eq _ _ (fun j _ => ⟨sh.nonzero_ne _, loadPoint_ne _⟩) i hi,
      Shell.mulPoint, sh.mul_eq _ _ (sh.nonzero_ne _) (loadPoint_ne _)]
  · rw [← sh.ecdh_eq, x.mul_eq _ _ (fun j _ => ⟨sh.nonzero_ne _, loadPoint_ne _⟩) i hi,
      Shell.ecdh, sh.mul_eq _ _ (sh.nonzero_ne _) (loadPoint_ne _)]
  · rw [← sh.ecdsaSign_eq, x.base_eq _ (fun j _ => sh.loadStrict_ne _) i hi,
      x.inv_eq _ (fun j _ => sh.loadStrict_ne _) i hi, Shell.ecdsaSign,
      sh.base_eq _ (sh.loadStrict_ne _), sh.inv_eq _ (sh.loadStrict_ne _)]

/-- Eight inverses from one inversion, by Montgomery's trick (`NistP.Field.Batch`). -/
def invertAll {F : Type} [Mul F] [Zero F] (inv : F → F) (a : ℕ → F) (i : ℕ) : F :=
  (Limbs.batchInv inv ((List.range 8).map a)).getD i 0

/-- STATUS: Montgomery's trick on eight non-zero elements of a field gives their inverses. -/
theorem invertAll_eq {F : Type} [Field F] {inv : F → F} (h : ∀ k ≠ 0, inv k = k⁻¹) (a : ℕ → F)
    (ha : ∀ i < 8, a i ≠ 0) : ∀ i < 8, invertAll inv a i = (a i)⁻¹ := fun i hi => by
  rw [invertAll, Limbs.batchInv_eq h (by simpa using ha)]
  simp [hi]

/-- STATUS: Eight finite points in Jacobian coordinates are made affine with one inversion. -/
theorem toAffine_all {inv : C.F → C.F} (h : ∀ k ≠ 0, inv k = k⁻¹) {P : ℕ → C.Point} {X Y Z : ℕ → C.F}
    (hP : ∀ i < 8, IsJac (P i) (X i) (Y i) (Z i)) : ∀ i < 8,
    let e := invertAll inv Z i
    IsAff (P i) (X i * e ^ 2) (Y i * e * e ^ 2) := fun i hi =>
  (hP i hi).toAffine (by rw [invertAll_eq h Z (fun j hj => (hP j hj).1) i hi, inv_mul_cancel₀ (hP i hi).1])

open Classical in
/-- The contracts can be met by routines that one bad lane spoils for all. -/
noncomputable example : Shell8 C where
  base k i := if ∀ j < 8, k j ≠ 0 then k i • C.G else C.G
  base_eq _ h _ _ := ite_eq_left h
  mul k P i := if ∀ j < 8, k j ≠ 0 ∧ P j ≠ 0 then k i • P i else C.G
  mul_eq _ _ h _ _ := ite_eq_left h
  inv := invertAll sh.inv
  inv_eq := invertAll_eq sh.inv_eq

end Shell8
end NistP
