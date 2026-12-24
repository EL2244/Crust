import NistP.Protocol.Api

/-!
# A model of the public functions with stand-ins and masks

One way not to branch on the validity of inputs: a zero scalar is replaced by a fixed non-zero
one and an invalid point by `G`; the multiplications run on these stand-ins; status and output are
corrected at the end by masks. This file is a hand-written model of that organisation in the group,
with masks as Booleans, over arbitrary routines that are only known to be right on ordinary inputs.
It proves that the model computes the functions of `NistP.Protocol.ApiExec` on all strings, over four
routines (two multiplications, addition, inversion modulo `n`), and that the stand-ins are not zero. Points are elements of the group here, so the inversion modulo `p`
of the last coordinate does not appear. That it gets `Z ≠ 0` is owed by the
multiplications and proved of the join in `join_Z_ne`.
The file says nothing of code, nor of time.

Modelled are `mul_base`, `mul`, `ecdh`, `mul2`, `add`, `point_check`, `ecdsa_sign`, `ecdsa_verify` and
`scalar_inv`, in their forms without branches; `NistP.Protocol.VartimeApi` has the forms for public
inputs. `NistP.Protocol.ShellFormulas` has the field-level tests and formulas: the addition that
meets the contract of `add`, validation, decompression, conversion to affine form and the comparison
with `r`. The other scalar functions have no masks.
-/
namespace NistP
open Api Curve

/-- The routines that the public functions call. Nothing is known of them outside their contracts. -/
structure Shell (C : Curve) where
  /-- replaces a scalar that the multiplications must not see -/
  standIn : C.S
  standIn_ne : standIn ≠ 0
  base : C.S → C.Point
  base_eq : ∀ k, k ≠ 0 → base k = k • C.G
  mul : C.S → C.Point → C.Point
  mul_eq : ∀ k P, k ≠ 0 → P ≠ 0 → mul k P = k • P
  /-- the sum of two finite points, and whether it is the point at infinity -/
  add : C.Point → C.Point → C.Point × Bool
  add_flag : ∀ P Q, P ≠ 0 → Q ≠ 0 → ((add P Q).2 = true ↔ P + Q = 0)
  add_eq : ∀ P Q, P ≠ 0 → Q ≠ 0 → P + Q ≠ 0 → (add P Q).1 = P + Q
  inv : C.S → C.S
  inv_eq : ∀ k, k ≠ 0 → inv k = k⁻¹

/-- The x-coordinate as a number below `p` (zero for the point at infinity). -/
def Curve.xNat (C : Curve) (P : C.Point) : ℕ := ((C.toExec P).getD (0, 0)).1

theorem Curve.xNat_of_isAff {C : Curve} {P : C.Point} {x y : C.F} (h : IsAff P x y) :
    C.xNat P = x.val := by
  rw [xNat, toExec_of_isAff h]; rfl

namespace Shell
variable {C : Curve} (sh : Shell C)

/-- The scalar or its stand-in, and whether it was zero. -/
def nonzero (k : C.S) : C.S × Bool := if k = 0 then (sh.standIn, true) else (k, false)

/-- The number if it is in `[1, n-1]`, else the stand-in, and whether it was in range. -/
def loadStrict (b : Bytes) : C.S × Bool :=
  if 0 < beNat b ∧ beNat b < C.n then (C.scalar b, true) else (sh.standIn, false)

/-- The point or `G`, and whether it was valid. -/
noncomputable def loadPoint (C : Curve) (b : Bytes) : C.Point × Bool :=
  ((C.decodeXY b).getD C.G, (C.decodeXY b).isSome)

/-- The sum with either operand taken as infinity by a mask. -/
def join (P : C.Point) (noP : Bool) (Q : C.Point) (noQ : Bool) : C.Point × Bool :=
  let R := sh.add P Q
  (if noQ then P else if noP then Q else R.1, R.2 && !noP && !noQ || noP && noQ)

/-- `a G + b P`, and whether it is the point at infinity. -/
def jacMul2 (a b : C.S) (P : C.Point) : C.Point × Bool :=
  let s := sh.nonzero a
  let t := sh.nonzero b
  sh.join (sh.base s.1) s.2 (sh.mul t.1 P) t.2

/-- The contract of a routine for `a G + b P`. -/
def IsMul2 (f : C.S → C.S → C.Point → C.Point × Bool) : Prop :=
  ∀ a b P, P ≠ 0 → ((f a b P).2 = true ↔ a • C.G + b • P = 0) ∧
    (a • C.G + b • P ≠ 0 → (f a b P).1 = a • C.G + b • P)

/-- Status and masked output. -/
def finish (valid finite : Bool) (len : ℕ) (out : Bytes) : Status × Bytes :=
  (if valid then (if finite then .ok else .infinity) else .invalid,
    if valid && finite then out else zeros len)

def mulBase (k : Bytes) : Status × Bytes :=
  let s := sh.nonzero (C.scalar k)
  finish true (!s.2) (2 * C.bytes) (C.encodeXY (sh.base s.1))

noncomputable def mulPoint (k P : Bytes) : Status × Bytes :=
  let s := sh.nonzero (C.scalar k)
  let Q := loadPoint C P
  finish Q.2 (!s.2) (2 * C.bytes) (C.encodeXY (sh.mul s.1 Q.1))

noncomputable def ecdh (k P : Bytes) : Status × Bytes :=
  let s := sh.nonzero (C.scalar k)
  let Q := loadPoint C P
  finish Q.2 (!s.2) C.bytes (beBytes C.bytes (C.xNat (sh.mul s.1 Q.1)))

noncomputable def mul2 (a b P : Bytes) : Status × Bytes :=
  let s := sh.nonzero (C.scalar a)
  let t := sh.nonzero (C.scalar b)
  let Q := loadPoint C P
  let R := sh.join (sh.base s.1) s.2 (sh.mul t.1 Q.1) t.2
  finish Q.2 (!R.2) (2 * C.bytes) (C.encodeXY R.1)

noncomputable def addPoints (P Q : Bytes) : Status × Bytes :=
  let A := loadPoint C P
  let B := loadPoint C Q
  let R := sh.add A.1 B.1
  finish (A.2 && B.2) (!R.2) (2 * C.bytes) (C.encodeXY R.1)

noncomputable def pointCheck (C : Curve) (P : Bytes) : Status :=
  if (loadPoint C P).2 then .ok else .invalid

def ecdsaSign (d k e : Bytes) : Status × Bytes :=
  let key := sh.loadStrict d
  let nonce := sh.loadStrict k
  let r : C.S := C.xNat (sh.base nonce.1)
  let s := (r * key.1 + C.scalar e) * sh.inv nonce.1
  finish (key.2 && nonce.2) (!(r = 0 || s = 0)) (2 * C.bytes)
    (beBytes C.bytes r.val ++ beBytes C.bytes s.val)

/-- The second multiplier is never zero, so its stand-in is left out here; `ecdsaVerifyWith sh.jacMul2`
has it. -/
noncomputable def ecdsaVerify (rs Q e : Bytes) : Status :=
  let r := sh.loadStrict (rs.take C.bytes)
  let s := sh.loadStrict (rs.drop C.bytes)
  let P := loadPoint C Q
  let w := sh.inv s.1
  let u₁ := sh.nonzero (C.scalar e * w)
  let R := sh.join (sh.base u₁.1) u₁.2 (sh.mul (r.1 * w) P.1) false
  if r.2 && s.2 && P.2 && !R.2 && (C.xNat R.1 : C.S) = r.1 then .ok else .invalid

/-- `mul2` over any routine for `a G + b P`. -/
noncomputable def mul2With (f : C.S → C.S → C.Point → C.Point × Bool) (a b P : Bytes) :
    Status × Bytes :=
  let Q := loadPoint C P
  let R := f (C.scalar a) (C.scalar b) Q.1
  finish Q.2 (!R.2) (2 * C.bytes) (C.encodeXY R.1)

/-- `ecdsa_verify` over any routine for `a G + b P`. -/
noncomputable def ecdsaVerifyWith (f : C.S → C.S → C.Point → C.Point × Bool) (rs Q e : Bytes) :
    Status :=
  let r := sh.loadStrict (rs.take C.bytes)
  let s := sh.loadStrict (rs.drop C.bytes)
  let P := loadPoint C Q
  let w := sh.inv s.1
  let R := f (C.scalar e * w) (r.1 * w) P.1
  if r.2 && s.2 && P.2 && !R.2 && (C.xNat R.1 : C.S) = r.1 then .ok else .invalid

def scalarInv (a : Bytes) : Bytes :=
  let x := sh.nonzero (C.scalar a)
  if x.2 then zeros C.bytes else beBytes C.bytes (sh.inv x.1).val

/-! ## The stand-ins are ordinary inputs -/

theorem nonzero_ne (k : C.S) : (sh.nonzero k).1 ≠ 0 := by
  unfold nonzero; split
  · exact sh.standIn_ne
  · assumption

theorem loadStrict_ne (b : Bytes) : (sh.loadStrict b).1 ≠ 0 := by
  unfold loadStrict; split
  · rename_i h; exact (natCast_S_ne_zero_iff h.2).2 h.1
  · exact sh.standIn_ne

theorem loadPoint_ne (b : Bytes) : (loadPoint C b).1 ≠ 0 := by
  unfold loadPoint
  cases h : C.decodeXY b with
  | none => exact C.G_ne_zero
  | some P => exact (decodeXY_eq_some_iff.1 h).1

theorem finish_eq_result {flag : Bool} {R P : C.Point} (h1 : flag = true ↔ P = 0)
    (h2 : P ≠ 0 → R = P) :
    finish true (!flag) (2 * C.bytes) (C.encodeXY R) = C.result P := by
  by_cases h : P = 0
  · simp [finish, result, h1.2 h, h]
  · have : flag = false := by simpa [h] using h1
    simp [finish, result, this, h, h2 h]

theorem finish_invalid (f : Bool) (len : ℕ) (out : Bytes) :
    finish false f len out = (.invalid, zeros len) := rfl

/-- STATUS: The masked join of two finite points `P`, `Q` gives the sum of `P` or infinity and `Q` or
infinity, as the masks say, and a flag for the sum being infinity. -/
theorem join_spec {P Q : C.Point} (hP : P ≠ 0) (hQ : Q ≠ 0) (noP noQ : Bool) :
    let S := (if noP then 0 else P) + (if noQ then 0 else Q)
    ((sh.join P noP Q noQ).2 = true ↔ S = 0) ∧ (S ≠ 0 → (sh.join P noP Q noQ).1 = S) := by
  cases noP <;> cases noQ <;> simp [join, hP, hQ, sh.add_flag P Q hP hQ]
  exact sh.add_eq P Q hP hQ

theorem base_nonzero (k : C.S) :
    (if (sh.nonzero k).2 then 0 else sh.base (sh.nonzero k).1) = k • C.G := by
  by_cases h : k = 0
  · simp [nonzero, h]
  · simp [nonzero, h, sh.base_eq k h]

theorem mul_nonzero (k : C.S) {P : C.Point} (hP : P ≠ 0) :
    (if (sh.nonzero k).2 then 0 else sh.mul (sh.nonzero k).1 P) = k • P := by
  by_cases h : k = 0
  · simp [nonzero, h]
  · simp [nonzero, h, sh.mul_eq k P h hP]

theorem base_ne {k : C.S} (h : k ≠ 0) : sh.base k ≠ 0 :=
  sh.base_eq k h ▸ smul_ne_zero h C.G_ne_zero

theorem mul_ne {k : C.S} {P : C.Point} (h : k ≠ 0) (hP : P ≠ 0) : sh.mul k P ≠ 0 :=
  sh.mul_eq k P h hP ▸ smul_ne_zero h hP

/-- STATUS: For all strings, a scalar and a point after the replacement by stand-ins are not zero, nor are the
multiples that the two multiplications make of them. -/
theorem calls_in_contract (a b P : Bytes) :
    (sh.nonzero (C.scalar a)).1 ≠ 0 ∧ (loadPoint C P).1 ≠ 0 ∧
    sh.base (sh.nonzero (C.scalar a)).1 ≠ 0 ∧
    sh.mul (sh.nonzero (C.scalar b)).1 (loadPoint C P).1 ≠ 0 :=
  ⟨sh.nonzero_ne _, loadPoint_ne _, sh.base_ne (sh.nonzero_ne _),
    sh.mul_ne (sh.nonzero_ne _) (loadPoint_ne _)⟩

/-- STATUS: The same for the numbers of ECDSA after the replacement by stand-ins: the number that is inverted
(nonce or `s`), its multiple of `G`, both multipliers and both scalar multiples are not zero, for all strings. -/
theorem ecdsa_calls_in_contract (rb sb Q e : Bytes) :
    let r := sh.loadStrict rb
    let s := sh.loadStrict sb
    let w := sh.inv s.1
    let u₁ := sh.nonzero (C.scalar e * w)
    s.1 ≠ 0 ∧ sh.base s.1 ≠ 0 ∧ u₁.1 ≠ 0 ∧ r.1 * w ≠ 0 ∧ (loadPoint C Q).1 ≠ 0 ∧
      sh.base u₁.1 ≠ 0 ∧ sh.mul (r.1 * w) (loadPoint C Q).1 ≠ 0 := by
  intro r s w u₁
  have hu : r.1 * w ≠ 0 := mul_ne_zero (sh.loadStrict_ne rb)
    ((sh.inv_eq _ (sh.loadStrict_ne sb)).trans_ne (inv_ne_zero (sh.loadStrict_ne sb)))
  exact ⟨sh.loadStrict_ne sb, sh.base_ne (sh.loadStrict_ne sb), sh.nonzero_ne _, hu, loadPoint_ne Q,
    sh.base_ne (sh.nonzero_ne _), sh.mul_ne hu (loadPoint_ne Q)⟩

/-- STATUS: If the addition returns a finite point for all finite operands, opposite ones too, then the
result of the masked double multiplication is a finite point for all scalars. -/
theorem results_finite (h : ∀ P Q, P ≠ 0 → Q ≠ 0 → (sh.add P Q).1 ≠ 0) (a b : C.S) {P : C.Point}
    (hP : P ≠ 0) : (sh.jacMul2 a b P).1 ≠ 0 := by
  have h1 := sh.base_ne (sh.nonzero_ne a)
  have h2 := sh.mul_ne (sh.nonzero_ne b) hP
  simp only [jacMul2, join]
  split_ifs
  exacts [h1, h2, h _ _ h1 h2]

/-- STATUS: Two multiplications on stand-ins and the masked join give `a G + b P`, and a flag for
infinity, for all scalars and every finite `P`. -/
theorem jacMul2_isMul2 : IsMul2 sh.jacMul2 := fun a b P hP => by
  have := sh.join_spec (sh.base_ne (sh.nonzero_ne a)) (sh.mul_ne (sh.nonzero_ne b) hP)
    (sh.nonzero a).2 (sh.nonzero b).2
  simp only [sh.base_nonzero, sh.mul_nonzero _ hP] at this
  exact this

/-! ## The public functions -/

/-- STATUS: The model of `mul_base` with stand-ins and masks equals its specification for all strings,
given routines that meet their contracts. -/
theorem mulBase_eq (k : Bytes) : sh.mulBase k = Api.mulBase C.toParams k := by
  rw [api_mulBase, mulBase]
  by_cases h : C.scalar k = 0
  · simp [nonzero, h, finish, result]
  · simp [nonzero, h, finish, result, sh.base_eq _ h, C.G_ne_zero]

/-- STATUS: The model of `mul` with stand-ins and masks equals its specification for all strings,
given routines that meet their contracts. -/
theorem mulPoint_eq (k P : Bytes) : sh.mulPoint k P = Api.mul C.toParams k P := by
  cases hP : C.decodeXY P with
  | none => simp [mulPoint, loadPoint, hP, finish_invalid, (api_invalid hP k []).1]
  | some Q =>
    have hQ := (decodeXY_eq_some_iff.1 hP).1
    rw [api_mul k hP, mulPoint]
    by_cases h : C.scalar k = 0
    · simp [nonzero, h, finish, result, loadPoint, hP]
    · simp [nonzero, h, finish, result, loadPoint, hP, sh.mul_eq _ _ h hQ, hQ]

/-- STATUS: The model of `ecdh` with stand-ins and masks equals its specification for all strings,
given routines that meet their contracts. -/
theorem ecdh_eq (k P : Bytes) : sh.ecdh k P = Api.ecdh C.toParams k P := by
  cases hP : C.decodeXY P with
  | none => simp [ecdh, loadPoint, hP, finish_invalid, (api_invalid hP k []).2.1]
  | some Q =>
    have hQ := (decodeXY_eq_some_iff.1 hP).1
    by_cases h : C.scalar k = 0
    · simp [api_ecdh_zero hP h, ecdh, nonzero, h, finish, loadPoint, hP]
    · obtain ⟨z, y, hz⟩ := (exists_ecdhSecret_iff (C := C)).2 ⟨h, hQ⟩
      simp [api_ecdh k hP ⟨y, hz⟩, ecdh, nonzero, h, finish, loadPoint, hP, sh.mul_eq _ _ h hQ,
        xNat_of_isAff hz]

/-- STATUS: The model of `mul2` over any routine that meets the contract for `a G + b P` equals its
specification for all strings. -/
theorem mul2With_eq {f : C.S → C.S → C.Point → C.Point × Bool} (hf : IsMul2 f) (a b P : Bytes) :
    mul2With f a b P = Api.mul2 C.toParams a b P := by
  cases hP : C.decodeXY P with
  | none => simp [mul2With, loadPoint, hP, finish_invalid, (api_invalid hP a b).2.2.1]
  | some Q =>
    have := hf (C.scalar a) (C.scalar b) Q (decodeXY_eq_some_iff.1 hP).1
    simp only [api_mul2 a b hP, mul2With, loadPoint, hP, Option.getD_some, Option.isSome_some]
    exact finish_eq_result this.1 this.2

/-- STATUS: The model of `mul2` with stand-ins and masks equals its specification for all strings,
given routines that meet their contracts. -/
theorem mul2_eq (a b P : Bytes) : sh.mul2 a b P = Api.mul2 C.toParams a b P :=
  mul2With_eq sh.jacMul2_isMul2 a b P

/-- STATUS: The model of `add` with stand-ins and masks equals its specification for all strings,
given routines that meet their contracts. -/
theorem addPoints_eq (P Q : Bytes) : sh.addPoints P Q = Api.add C.toParams P Q := by
  cases hP : C.decodeXY P with
  | none => simp [addPoints, loadPoint, hP, finish_invalid, (api_invalid hP Q []).2.2.2.1]
  | some A =>
    cases hQ : C.decodeXY Q with
    | none => simp [addPoints, loadPoint, hQ, finish_invalid, (api_invalid hQ P []).2.2.2.2.1]
    | some B =>
      have hA := (decodeXY_eq_some_iff.1 hP).1
      have hB := (decodeXY_eq_some_iff.1 hQ).1
      simp only [api_add hP hQ, addPoints, loadPoint, hP, hQ, Option.getD_some, Option.isSome_some]
      exact finish_eq_result (sh.add_flag A B hA hB) (sh.add_eq A B hA hB)

/-- STATUS: The model of `point_check` equals its specification for all strings. -/
theorem pointCheck_eq (P : Bytes) : pointCheck C P = Api.pointCheck C.toParams P := by
  cases hP : C.decodeXY P with
  | none => simp [pointCheck, loadPoint, hP, (api_invalid hP [] []).2.2.2.2.2.1]
  | some Q =>
    simp [pointCheck, loadPoint, hP, (api_pointCheck P).2 ⟨Q, decodeXY_eq_some_iff.1 hP⟩]

/-- STATUS: The model of `ecdsa_sign` with stand-ins and masks equals its specification for all strings,
given routines that meet their contracts. -/
theorem ecdsaSign_eq (d k e : Bytes) : sh.ecdsaSign d k e = Api.ecdsaSign C.toParams d k e := by
  by_cases hd : 0 < beNat d ∧ beNat d < C.n; swap
  · rw [api_ecdsaSign_invalid (by tauto)]; simp [ecdsaSign, loadStrict, hd, finish_invalid]
  by_cases hk : 0 < beNat k ∧ beNat k < C.n; swap
  · rw [api_ecdsaSign_invalid (by tauto)]; simp [ecdsaSign, loadStrict, hk, finish_invalid]
  have hk0 : C.scalar k ≠ 0 := (natCast_S_ne_zero_iff hk.2).2 hk.1
  obtain ⟨x, y, h⟩ := exists_isAff (smul_ne_zero hk0 C.G_ne_zero)
  simp only [ecdsaSign, loadStrict, hd, hk, and_self, ite_true, sh.base_eq _ hk0, sh.inv_eq _ hk0,
    xNat_of_isAff h, Bool.and_self]
  set r : C.S := (x.val : C.S) with hr
  set s := (r * C.scalar d + C.scalar e) * (C.scalar k)⁻¹ with hs
  by_cases h0 : r = 0 ∨ s = 0
  · rw [api_ecdsaSign_retry hd hk]
    · have : (decide (r = 0) || decide (s = 0)) = true := by simpa using h0
      simp [finish, this]
    · rintro ⟨r', s', ⟨x', y', h', hx⟩, hs', hr0, hs0⟩
      obtain rfl : r = r' := by rw [← hx, hr, (h.unique h').1]
      obtain rfl : s = s' := by rw [hs', hs]; ring
      tauto
  · rw [not_or] at h0
    rw [api_ecdsaSign hd hk (r := r) (s := s) ⟨⟨x, y, h, rfl⟩, by rw [hs]; ring, h0.1, h0.2⟩]
    simp [finish, h0.1, h0.2]

/-- STATUS: The model of `ecdsa_verify` over any routine that meets the contract for `a G + b P` equals
its specification for all strings with a signature of `2 L` bytes. -/
theorem ecdsaVerifyWith_eq {f : C.S → C.S → C.Point → C.Point × Bool} (hf : IsMul2 f)
    {rs : Bytes} (hl : rs.length = 2 * C.bytes) (Q e : Bytes) :
    sh.ecdsaVerifyWith f rs Q e = Api.ecdsaVerify C.toParams rs Q e := by
  cases hP : C.decodeXY Q with
  | none => simp [ecdsaVerifyWith, loadPoint, hP, (api_invalid hP rs e).2.2.2.2.2.2]
  | some A =>
    have hA := (decodeXY_eq_some_iff.1 hP).1
    obtain ⟨h1, h2⟩ := api_ecdsaVerify rs e hP
    suffices h : sh.ecdsaVerifyWith f rs Q e = .ok ↔ Api.ecdsaVerify C.toParams rs Q e = .ok by
      have h3 : sh.ecdsaVerifyWith f rs Q e ≠ .infinity := by
        simp only [ecdsaVerifyWith]; split <;> simp
      revert h h2 h3
      cases sh.ecdsaVerifyWith f rs Q e <;> cases Api.ecdsaVerify C.toParams rs Q e <;> simp
    rw [h1, EcdsaValid, and_iff_right hl]
    generalize hr : rs.take C.bytes = rb
    generalize hs : rs.drop C.bytes = sb
    by_cases hrr : 0 < beNat rb ∧ beNat rb < C.n; swap
    · simp only [ecdsaVerifyWith, loadStrict, hr, hrr, ite_false, Bool.false_and]
      exact ⟨nofun, fun h => absurd ⟨(natCast_S_ne_zero_iff h.1).1 h.2.2.1, h.1⟩ hrr⟩
    by_cases hss : 0 < beNat sb ∧ beNat sb < C.n; swap
    · simp only [ecdsaVerifyWith, loadStrict, hs, hss, ite_false, Bool.false_and, Bool.and_false]
      exact ⟨nofun, fun h => absurd ⟨(natCast_S_ne_zero_iff h.2.1).1 h.2.2.2.1, h.2.1⟩ hss⟩
    have hr0 : C.scalar rb ≠ 0 := (natCast_S_ne_zero_iff hrr.2).2 hrr.1
    have hs0 : C.scalar sb ≠ 0 := (natCast_S_ne_zero_iff hss.2).2 hss.1
    have := hf (C.scalar e * (C.scalar sb)⁻¹) (C.scalar rb * (C.scalar sb)⁻¹) A hA
    simp only [ecdsaVerifyWith, loadStrict, hr, hs, hrr, hss, and_self, ite_true, loadPoint, hP,
      Option.getD_some, Option.isSome_some, sh.inv_eq _ hs0, Bool.true_and, hr0, hs0, ne_eq,
      not_false_eq_true, true_and]
    generalize f _ _ _ = R at this ⊢
    generalize (C.scalar e * (C.scalar sb)⁻¹) • C.G + (C.scalar rb * (C.scalar sb)⁻¹) • A = S
      at this ⊢
    by_cases h0 : S = 0
    · simp only [this.1.2 h0]
      exact ⟨nofun, fun h => absurd h0 h.ne_zero⟩
    · have hf : R.2 = false := by simpa [h0] using this.1
      obtain ⟨x, y, h⟩ := exists_isAff h0
      rw [hf, this.2 h0, xNat_of_isAff h]
      constructor
      · intro hh
        exact ⟨x, y, h, by by_contra hc; simp only [hc] at hh; cases hh⟩
      · rintro ⟨x', y', h', hx⟩
        simp [(h.unique h').1, hx]

/-- STATUS: The model of `ecdsa_verify` with stand-ins and masks equals its specification for all strings
with a signature of `2 L` bytes, given routines that meet their contracts. -/
theorem ecdsaVerify_eq {rs : Bytes} (hl : rs.length = 2 * C.bytes) (Q e : Bytes) :
    sh.ecdsaVerify rs Q e = Api.ecdsaVerify C.toParams rs Q e := by
  have hu := (sh.ecdsa_calls_in_contract (rs.take C.bytes) (rs.drop C.bytes) Q e).2.2.2.1
  rw [← sh.ecdsaVerifyWith_eq sh.jacMul2_isMul2 hl]
  have : sh.nonzero _ = (_, false) := ite_eq_right hu
  simp only [ecdsaVerify, ecdsaVerifyWith, jacMul2, this]

/-- STATUS: The model of `scalar_inv` with stand-ins and masks equals its specification for all strings,
given routines that meet their contracts. -/
theorem scalarInv_eq (a : Bytes) : sh.scalarInv a = Api.scalarInv C.toParams a := by
  rw [(api_scalar a a).2.2.1, scalarInv]
  by_cases h : C.scalar a = 0
  · simp [nonzero, h]
  · simp [nonzero, h, sh.inv_eq _ h]

open Classical in
/-- The contracts can be met, by routines that return nonsense outside them. -/
noncomputable example (C : Curve) : Shell C where
  standIn := 1
  standIn_ne := one_ne_zero
  base k := if k = 0 then C.G else k • C.G
  base_eq k h := by simp [h]
  mul k P := if k = 0 ∨ P = 0 then C.G else k • P
  mul_eq k P h h' := by simp [h, h']
  add P Q := if P + Q = 0 then (C.G, true) else (P + Q, false)
  add_flag P Q _ _ := by split <;> simp [*]
  add_eq P Q _ _ h := by simp [h]
  inv k := if k = 0 then 1 else k⁻¹
  inv_eq k h := by simp [h]

/-- One stand-in, the x-coordinate of `G`, is in `[1, n-1]` on both curves. -/
example : (0 < params521.gx ∧ params521.gx < params521.n) ∧
    0 < params384.gx ∧ params384.gx < params384.n := by decide +kernel

end Shell
end NistP
