import NistP.Protocol.Points
import NistP.Protocol.EncodingExec

/-!
# Encodings of points

Each decoder of `NistP.Protocol.EncodingExec` is the exact partial inverse of its encoder: it
accepts a string if and only if the string is the encoding of a point, and returns that point.
So encodings are unique and validation is complete.
-/
namespace NistP.Curve
variable (C : Curve)

/-- `x || y`. -/
def encodeXY (P : C.Point) : Bytes := Exec.encodeXY C.toParams (C.toExec P)
/-- SEC 1 uncompressed form. -/
def encodeU (P : C.Point) : Bytes := Exec.encodeU C.toParams (C.toExec P)
/-- SEC 1 compressed form. -/
def encodeC (P : C.Point) : Bytes := Exec.encodeC C.toParams (C.toExec P)

open Classical in
/-- The point with the given reduced coordinates, if there is one. -/
noncomputable def ofExec (A : EPoint) : Option C.Point :=
  if h : ∃ P : C.Point, C.toExec P = A then some h.choose else none

/-- A finite point from `x || y`. -/
noncomputable def decodeXY (bs : Bytes) : Option C.Point :=
  (Exec.decodeXY C.toParams bs).bind fun A => C.ofExec (some A)
/-- A finite point from the compressed form. -/
noncomputable def decodeC (bs : Bytes) : Option C.Point :=
  (Exec.decodeC C.toParams bs).bind fun A => C.ofExec (some A)
/-- A point from any SEC 1 form. -/
noncomputable def decodeSec1 (bs : Bytes) : Option C.Point :=
  (Exec.decodeSec1 C.toParams bs).bind C.ofExec

variable {C}

theorem ofExec_eq_some_iff {A : EPoint} {P : C.Point} : C.ofExec A = some P ↔ C.toExec P = A := by
  unfold ofExec
  split
  · rename_i h
    rw [Option.some.injEq]
    exact ⟨fun e => e ▸ h.choose_spec, fun e => toExec_injective (h.choose_spec.trans e.symm)⟩
  · rename_i h
    exact ⟨nofun, fun e => absurd ⟨P, e⟩ h⟩

theorem encodeXY_of_isAff {P : C.Point} {x y : C.F} (h : IsAff P x y) :
    C.encodeXY P = beBytes C.bytes x.val ++ beBytes C.bytes y.val := by
  rw [encodeXY, toExec_of_isAff h, Exec.encodeXY]

theorem encodeU_of_isAff {P : C.Point} {x y : C.F} (h : IsAff P x y) :
    C.encodeU P = 4 :: (beBytes C.bytes x.val ++ beBytes C.bytes y.val) := by
  rw [encodeU, toExec_of_isAff h, Exec.encodeU, Exec.encodeXY]

theorem encodeC_of_isAff {P : C.Point} {x y : C.F} (h : IsAff P x y) :
    C.encodeC P = (if y.val % 2 = 1 then 3 else 2) :: beBytes C.bytes x.val := by
  rw [encodeC, toExec_of_isAff h, Exec.encodeC]; simp

@[simp] theorem encodeXY_zero : C.encodeXY 0 = zeros (2 * C.bytes) := rfl
@[simp] theorem encodeU_zero : C.encodeU 0 = [0] := rfl
@[simp] theorem encodeC_zero : C.encodeC 0 = [0] := rfl

@[simp] theorem length_encodeXY (P : C.Point) : (C.encodeXY P).length = 2 * C.bytes := by
  by_cases h : P = 0
  · simp [h]
  · obtain ⟨x, y, h⟩ := exists_isAff h
    simp [encodeXY_of_isAff h, two_mul]

theorem length_encodeC {P : C.Point} (h : P ≠ 0) : (C.encodeC P).length = C.bytes + 1 := by
  obtain ⟨x, y, h⟩ := exists_isAff h
  simp [encodeC_of_isAff h]

theorem val_lt_bytes (x : C.F) : x.val < 256 ^ C.bytes := (ZMod.val_lt x).trans C.p_lt_bytes

theorem val_lt_bytes_S (x : C.S) : x.val < 256 ^ C.bytes := (ZMod.val_lt x).trans C.n_lt_bytes

/-! ## The form `x || y` -/

theorem exec_decodeXY_iff {bs : Bytes} {A : ℕ × ℕ} : Exec.decodeXY C.toParams bs = some A ↔
    ∃ P : C.Point, C.toExec P = some A ∧ bs = C.encodeXY P := by
  obtain ⟨x, y⟩ := A
  constructor
  · intro h
    simp only [Exec.decodeXY] at h
    split at h
    · rename_i hc
      obtain ⟨hl, hc⟩ := hc
      obtain ⟨P, hP⟩ := onCurve_iff.1 hc
      cases h
      refine ⟨P, hP, ?_⟩
      rw [encodeXY, hP, Exec.encodeXY, beBytes_beNat' (by simp; omega),
        beBytes_beNat' (by simp; omega), List.take_append_drop]
    · cases h
  · rintro ⟨P, hP, rfl⟩
    have hc := onCurve_iff.2 ⟨P, hP⟩
    obtain ⟨hx, hy, -⟩ := toExec_eq_some_iff.1 hP
    have hx' := hx.trans C.p_lt_bytes
    have hy' := hy.trans C.p_lt_bytes
    rw [encodeXY, hP, Exec.encodeXY]
    simp [Exec.decodeXY, List.take_left', List.drop_left', beNat_beBytes hx', beNat_beBytes hy', hc,
      two_mul]

private theorem bind_iff {o : Option (ℕ × ℕ)} {bs : Bytes} {enc : C.Point → Bytes}
    (h : ∀ A, o = some A ↔ ∃ P : C.Point, C.toExec P = some A ∧ bs = enc P) (P : C.Point) :
    (o.bind fun A => C.ofExec (some A)) = some P ↔ P ≠ 0 ∧ bs = enc P := by
  rw [Option.bind_eq_some_iff]
  constructor
  · rintro ⟨A, hA, hP⟩
    obtain ⟨Q, hQ, rfl⟩ := (h A).1 hA
    rw [ofExec_eq_some_iff] at hP
    obtain rfl : P = Q := toExec_injective (hP.trans hQ.symm)
    exact ⟨fun e => by simp [e] at hP, rfl⟩
  · rintro ⟨h0, rfl⟩
    obtain ⟨x, y, hP⟩ := exists_isAff h0
    have := toExec_of_isAff hP
    exact ⟨_, (h _).2 ⟨P, this, rfl⟩, ofExec_eq_some_iff.2 this⟩

private theorem map_bind {o : Option (ℕ × ℕ)} {bs : Bytes} {enc : C.Point → Bytes}
    (h : ∀ A, o = some A ↔ ∃ P : C.Point, C.toExec P = some A ∧ bs = enc P) :
    (o.bind fun A => C.ofExec (some A)).map C.toExec = o.map some := by
  cases o with
  | none => rfl
  | some A =>
    obtain ⟨P, hP, -⟩ := (h A).1 rfl
    simp [ofExec_eq_some_iff.2 hP, hP]

/-- STATUS: Decoding `x || y` gives `P` exactly if `P` is a finite point and the string is its
encoding. -/
theorem decodeXY_eq_some_iff {bs : Bytes} {P : C.Point} :
    C.decodeXY bs = some P ↔ P ≠ 0 ∧ bs = C.encodeXY P :=
  bind_iff (fun _ => exec_decodeXY_iff) P

/-- The executable decoder returns the coordinates of the point that `decodeXY` returns. -/
theorem decodeXY_refines (bs : Bytes) :
    (C.decodeXY bs).map C.toExec = (Exec.decodeXY C.toParams bs).map some :=
  map_bind fun _ => exec_decodeXY_iff

/-- STATUS: The string of zeros that stands for "no result" is refused by the decoder. -/
theorem decodeXY_zeros : C.decodeXY (zeros (2 * C.bytes)) = none := by
  have hb := b_ne_zero (C := C)
  have hb' := C.b_lt
  have h1 : (zeros (2 * C.bytes)).take C.bytes = zeros C.bytes := by
    simp [zeros]; omega
  have h2 : (zeros (2 * C.bytes)).drop C.bytes = zeros C.bytes := by
    simp [zeros]; omega
  have h3 : ¬ 0 = C.b % C.p := by rw [Nat.mod_eq_of_lt hb']; omega
  simp [decodeXY, Exec.decodeXY, h1, h2, Params.onCurve, h3]

/-! ## The compressed form -/

theorem exec_rhs_cast (x : ℕ) : ((Exec.rhs C.toParams x : ℕ) : C.F) = rhs (x : C.F) := by
  have h3 : 3 ≤ C.p := C.two_lt_p
  rw [Exec.rhs, ZMod.natCast_mod]
  push_cast [Nat.cast_sub h3]
  rw [ZMod.natCast_self, rhs]; ring

theorem exec_sqrtCand_eq (v : ℕ) : Exec.sqrtCand C.toParams v = (sqrtCand (v : C.F)).val := by
  rw [Exec.sqrtCand, powMod_eq, sqrtCand, ← Nat.cast_pow, ZMod.val_natCast]

/-- STATUS: `liftX x odd` returns the coordinates of the point with x-coordinate `x` and the asked parity
of `y`, and fails exactly if there is none. -/
theorem liftX_iff {x : ℕ} {odd : Bool} {A : ℕ × ℕ} : Exec.liftX C.toParams x odd = some A ↔
    ∃ P : C.Point, C.toExec P = some A ∧ A.1 = x ∧ (A.2 % 2 == 1) = odd := by
  have hr : Exec.rhs C.toParams x = (rhs (x : C.F)).val := by
    rw [← exec_rhs_cast]; exact (ZMod.val_cast_of_lt (Nat.mod_lt _ C.p_prime.pos)).symm
  set w := sqrtCand (rhs (x : C.F)) with hw
  have hs : Exec.sqrtCand C.toParams (rhs (x : C.F)).val = w.val := by
    rw [exec_sqrtCand_eq, ZMod.natCast_zmod_val]
  have hsq : w.val * w.val % C.p = (rhs (x : C.F)).val ↔ w ^ 2 = rhs (x : C.F) := by
    rw [← ZMod.val_mul, (ZMod.val_injective C.p).eq_iff, sq]
  have hneg : (C.p - w.val) % C.p = (-w).val := (ZMod.neg_val' w).symm
  simp only [Exec.liftX, hr, hs, hsq, hneg]
  -- when the test passes, the result is a point with the right parity
  have key : x < C.p → w ^ 2 = rhs (x : C.F) → ∃ P : C.Point, ∃ y : C.F, IsAff P x y ∧
      y.val = (if (w.val % 2 == 1) = odd then w.val else (-w).val) ∧ (y.val % 2 == 1) = odd := by
    intro _ h
    obtain ⟨P, hP⟩ := exists_isAff_of_eqn (C := C) (x := x) (y := w) h
    by_cases ho : (w.val % 2 == 1) = odd
    · exact ⟨P, w, hP, by simp [ho], ho⟩
    · refine ⟨-P, -w, hP.neg, by simp [ho], ?_⟩
      have := val_neg_parity (y_ne_zero hP)
      cases odd <;> simp at ho ⊢ <;> omega
  constructor
  · intro h
    split at h
    · rename_i hc
      obtain ⟨P, y, hP, hy, ho⟩ := key hc.1 hc.2
      cases h
      rw [← hy]
      exact ⟨P, by rw [toExec_of_isAff hP, ZMod.val_cast_of_lt hc.1], rfl, ho⟩
    · cases h
  · obtain ⟨x', y'⟩ := A
    rintro ⟨Q, hQ, rfl, ho'⟩
    obtain ⟨hx, hy', hQ'⟩ := toExec_eq_some_iff.1 hQ
    have h : w ^ 2 = rhs (x' : C.F) :=
      (sqrtCand_sq_eq_iff _).2 ((exists_point_iff _).1 ⟨Q, _, hQ'⟩)
    obtain ⟨P, y, hP, hy, ho⟩ := key hx h
    have hpar : y.val % 2 = (y' : C.F).val % 2 := by
      rw [ZMod.val_cast_of_lt hy']
      cases odd <;> simp at ho ho' <;> omega
    obtain rfl := eq_of_x_of_parity hP hQ' hpar
    rw [ite_eq_left ⟨hx, h⟩, ← hy, (hP.unique hQ').2, ZMod.val_cast_of_lt hy']

theorem exec_decodeC_iff {bs : Bytes} {A : ℕ × ℕ} : Exec.decodeC C.toParams bs = some A ↔
    ∃ P : C.Point, C.toExec P = some A ∧ bs = C.encodeC P := by
  obtain ⟨x, y⟩ := A
  constructor
  · intro h
    cases bs with
    | nil => cases h
    | cons t bs =>
      simp only [Exec.decodeC] at h
      split at h
      · rename_i hc
        obtain ⟨P, hP, hx, ho⟩ := liftX_iff.1 h
        refine ⟨P, hP, ?_⟩
        simp only at hx ho
        rw [encodeC, hP, Exec.encodeC, hx, beBytes_beNat' hc.1, ho]
        rcases hc.2 with rfl | rfl <;> rfl
      · cases h
  · rintro ⟨P, hP, rfl⟩
    obtain ⟨hx, -, -⟩ := toExec_eq_some_iff.1 hP
    rw [encodeC, hP, Exec.encodeC, Exec.decodeC, beNat_beBytes (hx.trans C.p_lt_bytes),
      ite_eq_left ⟨length_beBytes _ _, by split <;> simp⟩]
    refine liftX_iff.2 ⟨P, hP, rfl, ?_⟩
    cases h : y % 2 == 1 <;> rfl

/-- STATUS: Decompression gives `P` exactly if `P` is a finite point and the string is its compressed
encoding. -/
theorem decodeC_eq_some_iff {bs : Bytes} {P : C.Point} :
    C.decodeC bs = some P ↔ P ≠ 0 ∧ bs = C.encodeC P :=
  bind_iff (fun _ => exec_decodeC_iff) P

/-- The executable decoder returns the coordinates of the point that `decodeC` returns. -/
theorem decodeC_refines (bs : Bytes) :
    (C.decodeC bs).map C.toExec = (Exec.decodeC C.toParams bs).map some :=
  map_bind fun _ => exec_decodeC_iff

/-! ## All SEC 1 forms -/

/-- STATUS: The SEC 1 decoder gives `P` exactly if the string is the uncompressed or the compressed
encoding of `P`, the point at infinity included. -/
theorem decodeSec1_eq_some_iff {bs : Bytes} {P : C.Point} :
    C.decodeSec1 bs = some P ↔ bs = C.encodeU P ∨ bs = C.encodeC P := by
  have hm (o : Option (ℕ × ℕ)) :
      (o.map some).bind C.ofExec = o.bind fun A => C.ofExec (some A) := by cases o <;> rfl
  have hU {P : C.Point} (h : P ≠ 0) : C.encodeU P = 4 :: C.encodeXY P := by
    obtain ⟨x, y, h⟩ := exists_isAff h
    rw [encodeU_of_isAff h, encodeXY_of_isAff h]
  have hC {P : C.Point} (h : P ≠ 0) : ∃ t r, C.encodeC P = t :: r ∧ t ≠ 0 ∧ t ≠ 4 := by
    obtain ⟨x, y, h⟩ := exists_isAff h
    exact ⟨_, _, encodeC_of_isAff h, by split <;> decide, by split <;> decide⟩
  cases bs with
  | nil =>
    by_cases h : P = 0
    · simp [decodeSec1, Exec.decodeSec1, h]
    · obtain ⟨t, r, e, -⟩ := hC h
      simp [decodeSec1, Exec.decodeSec1, hU h, e]
  | cons t bs =>
    rw [decodeSec1, Exec.decodeSec1]
    by_cases h : P = 0
    · subst h
      rw [encodeU_zero, encodeC_zero, or_self]
      split_ifs with h0 hb h4
      · simp [h0, hb, ofExec_eq_some_iff]
      · simp [hb]
      · rw [hm, ← decodeXY, decodeXY_eq_some_iff]; simp [h0]
      · rw [hm, ← decodeC, decodeC_eq_some_iff]; simp [h0]
    · obtain ⟨t', r, e, e0, e4⟩ := hC h
      split_ifs with h0 hb h4
      · simp [h0, hb, ofExec_eq_some_iff, toExec_eq_none_iff, h, hU h, e, e0.symm]
      · simp [h0, hU h, e, e0.symm]
      · rw [hm, ← decodeXY, decodeXY_eq_some_iff]; simp [h4, h, hU h, e, e4.symm]
      · rw [hm, ← decodeC, decodeC_eq_some_iff]; simp [h4, h, hU h]

/-- STATUS: Different points have different compressed encodings. -/
theorem encodeC_injective : Function.Injective C.encodeC := by
  intro P Q h
  have : C.decodeSec1 (C.encodeC P) = some Q := decodeSec1_eq_some_iff.2 (.inr h)
  rw [decodeSec1_eq_some_iff.2 (.inr rfl)] at this
  exact Option.some.inj this

/-- STATUS: Different points have different uncompressed encodings. -/
theorem encodeU_injective : Function.Injective C.encodeU := by
  intro P Q h
  have : C.decodeSec1 (C.encodeU P) = some Q := decodeSec1_eq_some_iff.2 (.inl h)
  rw [decodeSec1_eq_some_iff.2 (.inl rfl)] at this
  exact Option.some.inj this

end NistP.Curve
