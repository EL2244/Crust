import NistP.Protocol.Shell

/-!
# The point formulas of the outer functions

The addition that joins two multiplications, the conversions between coordinates and the tests on
inputs, written over the field with selections for masks. They are written by hand;
nothing here is a statement on an implementation.
-/
namespace NistP.Curve
variable {C : Curve}

/-- `(X, Y, Z)` are Jacobian coordinates of the finite point `P`. -/
def IsJac (P : C.Point) (X Y Z : C.F) : Prop :=
  Z ≠ 0 ∧ ∃ x y, IsAff P x y ∧ X = x * Z ^ 2 ∧ Y = y * Z ^ 3

theorem isJac_iff {P : C.Point} {X Y Z : C.F} :
    IsJac P X Y Z ↔ Z ≠ 0 ∧ IsAff P (X / Z ^ 2) (Y / Z ^ 3) := by
  refine and_congr_right fun hZ => ⟨?_, fun h => ⟨_, _, h, by field_simp, by field_simp⟩⟩
  rintro ⟨x, y, h, rfl, rfl⟩
  rwa [mul_div_cancel_right₀ _ (pow_ne_zero 2 hZ), mul_div_cancel_right₀ _ (pow_ne_zero 3 hZ)]

theorem isJac_of_isAff {P : C.Point} {x y : C.F} (h : IsAff P x y) : IsJac P x y 1 :=
  ⟨one_ne_zero, x, y, h, by ring, by ring⟩

/-- The sum of any two finite points: chord or tangent by selection, over the denominator `Z₁ Z₂`.
The last component says that the points are opposite. -/
def addUnified (X₁ Y₁ Z₁ X₂ Y₂ Z₂ : C.F) : C.F × C.F × C.F × Bool :=
  let u₁ := X₁ * Z₂ ^ 2
  let u₂ := X₂ * Z₁ ^ 2
  let s₁ := Y₁ * (Z₂ ^ 2 * Z₂)
  let s₂ := Y₂ * (Z₁ ^ 2 * Z₁)
  let z := Z₁ * Z₂
  let t := z ^ 2
  let sameX := decide (u₂ - u₁ = 0)
  let sameY := decide (s₂ - s₁ = 0)
  let h := if sameX then s₁ + s₁ else u₂ - u₁
  let r := if sameX then 3 * ((u₁ - t) * (u₁ + t)) else s₂ - s₁
  let X₃ := r ^ 2 - (u₁ + u₂) * h ^ 2
  (X₃, r * (u₁ * h ^ 2 - X₃) - s₁ * (h ^ 2 * h), z * h, sameX && !sameY)

/-- STATUS: For any two finite points in Jacobian coordinates, the unified addition gives `Z ≠ 0`; its
flag is set exactly if the sum is the point at infinity, and then it gives `2 P`; otherwise it gives
the sum. -/
theorem addUnified_spec {P Q : C.Point} {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : C.F} (hP : IsJac P X₁ Y₁ Z₁)
    (hQ : IsJac Q X₂ Y₂ Z₂) :
    let o := addUnified X₁ Y₁ Z₁ X₂ Y₂ Z₂
    o.2.2.1 ≠ 0 ∧ (o.2.2.2 = true ↔ P + Q = 0) ∧ (P + Q ≠ 0 → IsJac (P + Q) o.1 o.2.1 o.2.2.1) ∧
      (P + Q = 0 → IsJac (P + P) o.1 o.2.1 o.2.2.1) := by
  obtain ⟨h₁, x₁, y₁, a₁, rfl, rfl⟩ := hP
  obtain ⟨h₂, x₂, y₂, a₂, rfl, rfl⟩ := hQ
  have hz : Z₁ * Z₂ ≠ 0 := mul_ne_zero h₁ h₂
  have hy : 2 * y₁ ≠ 0 := mul_ne_zero C.two_ne_zero_F (y_ne_zero a₁)
  have ex : x₂ * Z₂ ^ 2 * Z₁ ^ 2 - x₁ * Z₁ ^ 2 * Z₂ ^ 2 = (x₂ - x₁) * (Z₁ * Z₂) ^ 2 := by ring
  have ey : y₂ * Z₂ ^ 3 * (Z₁ ^ 2 * Z₁) - y₁ * Z₁ ^ 3 * (Z₂ ^ 2 * Z₂) = (y₂ - y₁) * (Z₁ * Z₂) ^ 3 := by
    ring
  have es : y₁ * Z₁ ^ 3 * (Z₂ ^ 2 * Z₂) + y₁ * Z₁ ^ 3 * (Z₂ ^ 2 * Z₂) = 2 * y₁ * (Z₁ * Z₂) ^ 3 := by
    ring
  simp only [addUnified, ex, ey, es, mul_eq_zero, pow_eq_zero_iff (two_ne_zero), sub_eq_zero,
    pow_eq_zero_iff (three_ne_zero), h₁, h₂, or_false]
  by_cases hx : x₂ = x₁
  · subst hx
    have hZ : Z₁ * Z₂ * (2 * y₁ * (Z₁ * Z₂) ^ 3) ≠ 0 :=
      mul_ne_zero hz (mul_ne_zero hy (pow_ne_zero _ hz))
    obtain ⟨l, hl⟩ : ∃ l, l * (2 * y₁) = 3 * x₂ ^ 2 + -3 := ⟨_, div_mul_cancel₀ _ hy⟩
    have hd := a₁.double hy hl
    have hr : 3 * ((x₂ * Z₁ ^ 2 * Z₂ ^ 2 - (Z₁ * Z₂) ^ 2) * (x₂ * Z₁ ^ 2 * Z₂ ^ 2 + (Z₁ * Z₂) ^ 2))
        = l * (2 * y₁) * (Z₁ * Z₂) ^ 4 := by rw [hl]; ring
    simp only [decide_true, ite_true, hr]
    refine (fun hJ : IsJac (P + P) _ _ _ => ⟨hZ, ?_, ?_, fun _ => hJ⟩) ⟨hZ, _, _, hd, by ring, by ring⟩
    all_goals rcases (a₁.x_eq_iff a₂).1 rfl with e | e
    · subst e; simp [(a₂.unique a₁).2, hd.ne_zero]
    · have : y₂ ≠ y₁ := by
        rintro rfl
        exact hd.ne_zero (by nth_rw 1 [e]; rw [a₁.point_eq a₂, neg_add_cancel])
      simp [this, e]
    · subst e; exact fun _ => hJ
    · exact fun h => absurd (by rw [e, neg_add_cancel]) h
  · have hd : x₁ - x₂ ≠ 0 := sub_ne_zero.2 (Ne.symm hx)
    obtain ⟨l, hl⟩ : ∃ l, l * (x₁ - x₂) = y₁ - y₂ := ⟨_, div_mul_cancel₀ _ hd⟩
    have ha := a₁.add a₂ (Ne.symm hx) hl
    have hZ : Z₁ * Z₂ * ((x₂ - x₁) * (Z₁ * Z₂) ^ 2) ≠ 0 :=
      mul_ne_zero hz (mul_ne_zero (sub_ne_zero.2 hx) (pow_ne_zero _ hz))
    have hr : y₂ - y₁ = l * (x₂ - x₁) := by linear_combination hl
    simp only [hx, decide_false, Bool.false_and, Bool.false_eq_true, ite_false, hr]
    exact ⟨hZ, by simp [ha.ne_zero], fun _ => ⟨hZ, _, _, ha, by ring, by ring⟩,
      fun h => absurd h ha.ne_zero⟩

open Classical in
/-- The point with given Jacobian coordinates, and `G` if there is none. -/
noncomputable def ofJac (X Y Z : C.F) : C.Point :=
  if h : ∃ P : C.Point, IsJac P X Y Z then h.choose else C.G

theorem IsJac.ofJac_eq {P : C.Point} {X Y Z : C.F} (h : IsJac P X Y Z) : ofJac X Y Z = P := by
  have h' : ∃ P : C.Point, IsJac P X Y Z := ⟨P, h⟩
  rw [ofJac, dite_eq_left h']
  exact (isJac_iff.1 h'.choose_spec).2.point_eq (isJac_iff.1 h).2

/-- STATUS: The unified addition, on any choices of Jacobian coordinates for its two operands, meets the
contract of `add` in `NistP.Shell`. -/
noncomputable def _root_.NistP.Shell.withUnified (sh : Shell C) (co co' : C.Point → C.F × C.F × C.F)
    (hco : ∀ P, P ≠ 0 → IsJac P (co P).1 (co P).2.1 (co P).2.2)
    (hco' : ∀ P, P ≠ 0 → IsJac P (co' P).1 (co' P).2.1 (co' P).2.2) : Shell C :=
  { sh with
    add P Q :=
      let o := addUnified (co P).1 (co P).2.1 (co P).2.2 (co' Q).1 (co' Q).2.1 (co' Q).2.2
      (ofJac o.1 o.2.1 o.2.2.1, o.2.2.2)
    add_flag P Q hP hQ := (addUnified_spec (hco P hP) (hco' Q hQ)).2.1
    add_eq P Q hP hQ h := ((addUnified_spec (hco P hP) (hco' Q hQ)).2.2.1 h).ofJac_eq }

/-- STATUS: The masked join on coordinates, which takes the first operand, the second or their unified sum,
has `Z ≠ 0` whatever the masks are, as the conversion to affine form and the comparison with `r` require. -/
theorem join_Z_ne {P Q : C.Point} {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : C.F} (hP : IsJac P X₁ Y₁ Z₁)
    (hQ : IsJac Q X₂ Y₂ Z₂) (noP noQ : Bool) :
    (if noQ then Z₁ else if noP then Z₂ else (addUnified X₁ Y₁ Z₁ X₂ Y₂ Z₂).2.2.1) ≠ 0 := by
  split_ifs
  exacts [hP.1, hQ.1, (addUnified_spec hP hQ).1]

/-- STATUS: With the inverse `i` of `Z`, the affine coordinates are `X i^2` and `Y i i^2`. -/
theorem IsJac.toAffine {P : C.Point} {X Y Z i : C.F} (h : IsJac P X Y Z) (hi : i * Z = 1) :
    IsAff P (X * i ^ 2) (Y * i * i ^ 2) := by
  obtain ⟨-, x, y, h, rfl, rfl⟩ := h
  have e₂ : x * Z ^ 2 * i ^ 2 = x * (i * Z) ^ 2 := by ring
  have e₃ : y * Z ^ 3 * i * i ^ 2 = y * (i * Z) ^ 3 := by ring
  rwa [e₂, e₃, hi, one_pow, one_pow, mul_one, mul_one]

/-- STATUS: From `x = X / ZZ`, `y = Y / ZZZ` with `ZZ^3 = ZZZ^2 ≠ 0`: `(X ZZ, Y ZZZ, ZZ)` are Jacobian
coordinates, and with the inverse `i` of `ZZZ` the affine ones are `X (ZZ i)^2` and `Y i`. -/
theorem xyzz_spec {P : C.Point} {x y X Y ZZ ZZZ : C.F} (h : IsAff P x y) (hZ : ZZ ^ 3 = ZZZ ^ 2)
    (h0 : ZZZ ≠ 0) (hX : X = x * ZZ) (hY : Y = y * ZZZ) :
    IsJac P (X * ZZ) (Y * ZZZ) ZZ ∧ ∀ i, i * ZZZ = 1 → IsAff P (X * (ZZ * i) ^ 2) (Y * i) := by
  subst hX hY
  have h1 : ZZ ≠ 0 := by
    rintro rfl
    exact h0 (by simpa using hZ.symm)
  refine ⟨⟨h1, x, y, h, by ring, by rw [hZ]; ring⟩, fun i hi => ?_⟩
  have e₂ : x * ZZ * (ZZ * i) ^ 2 = x := by
    linear_combination x * i ^ 2 * hZ + x * (i * ZZZ + 1) * hi
  have e₃ : y * ZZZ * i = y := by linear_combination y * hi
  rwa [e₂, e₃]

/-- STATUS: From `x = X / Z`, `y = Y / Z` with `Z ≠ 0`: `(X Z, Y Z^2, Z)` are Jacobian coordinates, and
with the inverse `i` of `Z` the affine ones are `X i` and `Y i`. -/
theorem hom_spec {P : C.Point} {x y X Y Z : C.F} (h : IsAff P x y) (h0 : Z ≠ 0) (hX : X = x * Z)
    (hY : Y = y * Z) :
    IsJac P (X * Z) (Y * Z ^ 2) Z ∧ ∀ i, i * Z = 1 → IsAff P (X * i) (Y * i) := by
  subst hX hY
  refine ⟨⟨h0, x, y, h, by ring, by ring⟩, fun i hi => ?_⟩
  have e₂ : x * Z * i = x := by linear_combination x * hi
  have e₃ : y * Z * i = y := by linear_combination y * hi
  rwa [e₂, e₃]

/-- STATUS: The comparison at the end of ECDSA verification: for Jacobian coordinates of `P` and
`r < n`, `x(P) = r` modulo `n` exactly if `X = r Z^2`, or `r < p - n` and `X = (r + n) Z^2`. -/
theorem IsJac.compare_iff {P : C.Point} {X Y Z : C.F} (h : IsJac P X Y Z) {r : ℕ} (hr : r < C.n) :
    (C.xNat P : C.S) = r ↔
      X - r * Z ^ 2 = 0 ∨ (r < C.p - C.n ∧ X - ((r + C.n : ℕ) : C.F) * Z ^ 2 = 0) := by
  obtain ⟨hZ, x, y, h, hX, -⟩ := h
  rw [xNat_of_isAff h, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hr, x_mod_n_iff hZ hX hr,
    sub_eq_zero, sub_eq_zero, Nat.lt_sub_iff_add_lt, eq_comm (a := X), eq_comm (a := X)]

/-- STATUS: The validation of a point: for a string of `2 L` bytes, both halves below `p` and
`(x^2 - 3) x + b - y^2 = 0` hold exactly if the string decodes, and then `(x, y)` is the point. -/
theorem decodeXY_test {bs : Bytes} (hl : bs.length = 2 * C.bytes) :
    let x := beNat (bs.take C.bytes)
    let y := beNat (bs.drop C.bytes)
    ((C.decodeXY bs).isSome ↔
      x < C.p ∧ y < C.p ∧ ((x : C.F) ^ 2 - 3) * x + C.b - (y : C.F) ^ 2 = 0) ∧
    ∀ P, C.decodeXY bs = some P → IsAff P (x : C.F) (y : C.F) := by
  intro x y
  have key (P : C.Point) (h : C.decodeXY bs = some P) : C.toExec P = some (x, y) := by
    obtain ⟨A, h1, h2⟩ := exec_decodeXY_of_some h
    simp only [Exec.decodeXY] at h1
    split at h1
    · cases h1; exact h2
    · cases h1
  refine ⟨⟨fun h => ?_, fun ⟨hx, hy, he⟩ => ?_⟩, fun P h => (toExec_eq_some_iff.1 (key P h)).2.2⟩
  · obtain ⟨P, hP⟩ := Option.isSome_iff_exists.1 h
    obtain ⟨hx, hy, hA⟩ := toExec_eq_some_iff.1 (key P hP)
    exact ⟨hx, hy, by linear_combination -hA.eqn⟩
  · obtain ⟨P, hP⟩ := exists_isAff_of_eqn (C := C) (x := x) (y := y) (by linear_combination -he)
    refine Option.isSome_iff_exists.2 ⟨P, decodeXY_eq_some_iff.2 ⟨hP.ne_zero, ?_⟩⟩
    rw [encodeXY_of_isAff hP, ZMod.val_cast_of_lt hx, ZMod.val_cast_of_lt hy,
      beBytes_beNat' (by simp; omega), beBytes_beNat' (by simp; omega), List.take_append_drop]

/-- STATUS: Decompression as a test: for a tag `t` and `L` bytes `x`, with `v = (x^2 - 3) x + b` and
`r = v^((p+1)/4)`, or any proposed `r` whose square is `v`, the conditions `t | 1 = 3`, `x < p` and
`v - r^2 = 0` hold exactly if the string decodes; and then the point is `(x, r)` or `(x, -r)`, by the
lowest bit of `r xor t`.

Remark: `decompress` is the case in which the proposal is this power; other proposals are made, and
tested with a branch, in the design for public inputs. -/
theorem decodeC_test (t : UInt8) {bs : Bytes} (hl : bs.length = C.bytes) (proposal : C.F) :
    let x := beNat bs
    let v : C.F := ((x : C.F) ^ 2 - 3) * x + C.b
    let r := if v - proposal ^ 2 = 0 then proposal else v ^ ((C.p + 1) / 4)
    ((C.decodeC (t :: bs)).isSome ↔ t ||| 1 = 3 ∧ x < C.p ∧ v - r ^ 2 = 0) ∧
    ∀ P, C.decodeC (t :: bs) = some P →
      IsAff P (x : C.F) (if (r.val + t.toNat) % 2 = 1 then -r else r) := by
  intro x v r
  have hv : v = rhs (x : C.F) := by simp only [v, rhs]; ring
  have ht : t ||| 1 = 3 ↔ t = 2 ∨ t = 3 := by
    have : ∀ u : Fin 256, (UInt8.ofFin u ||| 1 = 3 ↔ UInt8.ofFin u = 2 ∨ UInt8.ofFin u = 3) := by
      decide +kernel
    exact this t.toFin
  -- the point that the test yields
  have key (h1 : t = 2 ∨ t = 3) (h2 : x < C.p) (h3 : r ^ 2 = v) : ∃ P : C.Point,
      IsAff P (x : C.F) (if (r.val + t.toNat) % 2 = 1 then -r else r) ∧
        C.decodeC (t :: bs) = some P := by
    obtain ⟨Q, hQ⟩ := exists_isAff_of_eqn (C := C) (x := x) (y := r) (h3.trans hv)
    have hp := val_neg_parity (y_ne_zero hQ)
    have fin {P : C.Point} {y : C.F} (h : IsAff P x y) (hy : y.val % 2 = t.toNat % 2) :
        C.decodeC (t :: bs) = some P := by
      refine decodeC_eq_some_iff.2 ⟨h.ne_zero, ?_⟩
      rw [encodeC_of_isAff h, ZMod.val_cast_of_lt h2, beBytes_beNat' hl, hy]
      rcases h1 with rfl | rfl <;> rfl
    split
    · exact ⟨-Q, hQ.neg, fin hQ.neg (by omega)⟩
    · exact ⟨Q, hQ, fin hQ (by omega)⟩
  have back {P : C.Point} (h : C.decodeC (t :: bs) = some P) :
      (t = 2 ∨ t = 3) ∧ x < C.p ∧ r ^ 2 = v := by
    obtain ⟨h0, he⟩ := decodeC_eq_some_iff.1 h
    obtain ⟨x', y', hP⟩ := exists_isAff h0
    rw [encodeC_of_isAff hP, List.cons.injEq] at he
    have hx : x = x'.val := by simp only [x, he.2, beNat_beBytes (val_lt_bytes x')]
    refine ⟨by rw [he.1]; split <;> simp, hx ▸ ZMod.val_lt x', ?_⟩
    simp only [r]
    split
    · exact (sub_eq_zero.1 ‹_›).symm
    refine (sqrtCand_sq_eq_iff v).2 ?_
    rw [hv, hx, ZMod.natCast_zmod_val]
    exact (exists_point_iff x').1 ⟨P, y', hP⟩
  rw [ht, sub_eq_zero, eq_comm (a := v)]
  refine ⟨⟨fun h => ?_, fun ⟨h1, h2, h3⟩ => ?_⟩, fun P h => ?_⟩
  · obtain ⟨P, hP⟩ := Option.isSome_iff_exists.1 h
    exact back hP
  · obtain ⟨P, -, hP⟩ := key h1 h2 h3
    rw [hP]; rfl
  · obtain ⟨h1, h2, h3⟩ := back h
    obtain ⟨Q, hQ, hd⟩ := key h1 h2 h3
    rw [h] at hd
    cases hd; exact hQ

/-- The model of `decompress`: the test, the choice of the sign, and the masked output. -/
def decompress (t : UInt8) (bs : Bytes) : Api.Status × Bytes :=
  let x := beNat bs
  let v : C.F := ((x : C.F) ^ 2 - 3) * x + C.b
  let r := v ^ ((C.p + 1) / 4)
  let y := if (r.val + t.toNat) % 2 = 1 then -r else r
  Shell.finish (t ||| 1 = 3 ∧ x < C.p ∧ v - r ^ 2 = 0) true (2 * C.bytes)
    (beBytes C.bytes (x : C.F).val ++ beBytes C.bytes y.val)

/-- STATUS: The model of `decompress` on field elements equals its specification for all strings of
`L + 1` bytes. -/
theorem decompress_eq (t : UInt8) {bs : Bytes} (hl : bs.length = C.bytes) :
    decompress (C := C) t bs = Api.decompress C.toParams (t :: bs) := by
  obtain ⟨h1, h2⟩ := decodeC_test (C := C) t hl
    ((((beNat bs : C.F) ^ 2 - 3) * beNat bs + C.b) ^ ((C.p + 1) / 4))
  simp only [ite_self] at h1 h2
  simp only [decompress, api_decompress, ← h1]
  cases h : C.decodeC (t :: bs) with
  | none => rfl
  | some P => simp only [encodeXY_of_isAff (h2 P h)]; rfl

end NistP.Curve
