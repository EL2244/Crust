import NistP.Protocol.Standards.CurveThm
import NistP.Protocol.Api
import Theorems.Sec1.Signatures
import Theorems.Sp80056a.Conversions

/-!
# The public functions compute what SEC 1 and SP 800-56A define
-/
namespace NistP.Tie
open Curve Api Standards Standards.GF Standards.Sec1 Standards.Sp80056a

section
variable {C : Curve} {H : Hash} {M : Standards.Bytes} {h : Bytes}

theorem elementToOctets_element (hL : 8 * C.bytes < C.bits + 8) (x : C.F) :
    ofLib (elementToOctets (K := .prime C.p) (element x)) = beBytes C.bytes x.val := by
  have lt := (Fq.val_lt (K := .prime C.p) (element x)).trans_le (q_le _)
  rw [← mlen_p hL, ← val_element]
  exact ((dif_pos lt).symm.trans (octets_eq lt).1 :)

theorem pointToOctets_coords (hL : 8 * C.bytes < C.bits + 8) (P : C.Point) :
    ofLib (pointToOctets false (toPoint P)) = C.encodeU P ∧ ofLib (pointToOctets true (toPoint P)) = C.encodeC P := by
  by_cases h : P = 0
  · subst h; exact ⟨rfl, rfl⟩
  obtain ⟨x, y, h⟩ := exists_isAff h
  have tag : (compressedY (K := .prime C.p) (element x, element y) = 0) = ¬ y.val % 2 = 1 := by
    rw [compressedY, Fin.ext_iff, val_mod, val_element]; exact propext (by omega)
  rw [coords_of_isAff h, encodeU_of_isAff h, encodeC_of_isAff h, ← elementToOctets_element hL, ← elementToOctets_element hL]
  simp only [pointToOctets, tag, ite_not, ↓reduceIte, Bool.false_eq_true, Vector.toList_append, ← ofLib_append]
  exact ⟨rfl, by split <;> rfl⟩

theorem returns_coords (hL : 8 * C.bytes < C.bits + 8) (P : C.Point) : returns (toPoint P) = C.result P := by
  by_cases h : P = 0
  · subst h; simp [returns, result, mlen_p hL]
  obtain ⟨x, y, hP⟩ := exists_isAff h
  have := (pointToOctets_coords hL P).1
  rw [coords_of_isAff hP] at this ⊢
  simp [returns, result, h, this, encodeU_of_isAff hP, encodeXY_of_isAff hP]

/-- The third case of `octetsToPoint_eq_some_iff` does not occur, since no point but `O` is its own negative. -/
private theorem round_trip (M : Standards.Bytes) (P : Point (.prime C.p)) : octetsToPoint (curve C) M = some P ↔
    (curve C).OnCurve P ∧ (M = pointToOctets false P ∨ M = pointToOctets true P) := by
  rw [octetsToPoint_eq_some_iff, ← or_assoc, or_comm (a := M = _)]
  refine and_congr_right fun on => or_iff_left ?_
  rintro ⟨x, y, rfl, e, -⟩
  obtain ⟨Q, q⟩ := onCurve_iff_coords.1 on
  have := congrArg toZMod (congrArg Prod.snd (Option.some.inj e) : -y = y)
  rw [toZMod_neg] at this
  exact mul_ne_zero C.two_ne_zero_F (y_ne_zero (coords_eq_some.1 q)) (by linear_combination -this)

theorem octetsToPoint_eq (hL : 8 * C.bytes < C.bits + 8) (m : Bytes) :
    octetsToPoint (curve C) (toLib m) = (C.decodeSec1 m).map toPoint := Option.ext fun P => by
  rw [round_trip, onCurve_iff_coords]
  simp only [Option.map_eq_some_iff, decodeSec1_eq_some_iff, ← eq_ofLib, ← (pointToOctets_coords hL _).1, ← (pointToOctets_coords hL _).2]
  exact ⟨fun ⟨⟨Q, e⟩, h⟩ => ⟨Q, e ▸ h, e⟩, fun ⟨Q, h, e⟩ => ⟨⟨Q, e⟩, e ▸ h⟩⟩

theorem point_eq (hL : 8 * C.bytes < C.bits + 8) (m : Bytes) : point (domain C) m = (C.decodeXY m).map toPoint := by
  refine (octetsToPoint_eq hL (4 :: m)).trans (congrArg _ (Option.ext fun P => ?_))
  rw [decodeSec1_eq_some_iff, decodeXY_eq_some_iff]
  by_cases h : P = 0
  · simp [h]
  obtain ⟨x, y, a⟩ := exists_isAff h
  rw [encodeU_of_isAff a, encodeC_of_isAff a, encodeXY_of_isAff a]
  split <;> simp [h]

theorem decodeXY_append {x y : Bytes} (hx : x.length = C.bytes) (hy : y.length = C.bytes) {Q : C.Point} :
    C.decodeXY (x ++ y) = some Q ↔ C.toExec Q = some (beNat x, beNat y) := by
  rw [← (Option.map_injective toExec_injective).eq_iff, decodeXY_refines]
  simp only [Exec.decodeXY, List.take_left' hx, List.drop_left' hx]
  split
  · simp [eq_comm]
  next c => exact iff_of_false nofun fun e => c ⟨by simp [hx, hy, two_mul], onCurve_iff.2 ⟨Q, e⟩⟩

theorem bits2int_eq (h : Bytes) : Rfc6979.bits2int C.n (bitsOfBytesMsb (toLib h)) = Exec.bits2int C.toParams h := by
  rw [(Rfc6979.bits2int_eq_div ..).1, natOfBitsMsb_bitsOfBytesMsb, natOfBytesBE_toLib, qlen_n, (Exec.bits2int_spec _ _).2]
  simp

theorem deriveInteger_eq (h : Bytes) : deriveInteger (domain C) (whole (toLib h)) = Exec.bits2int C.toParams h := by
  rw [← bits2int_eq, Rfc6979.bits2int_eq_take, qlen_n]
  simp only [deriveInteger, octetsToInteger_bitsToOctets, clog2_n, toList_first, List.take_length, octetsToBits_eq]
  split
  next c => rw [List.take_of_length_le (by simpa using c)]
  · rfl

private theorem val_s (k a : ℕ) : ((GF.ofNat C.n k)⁻¹ * .ofNat C.n a).val = invMod k C.n * a % C.n := by
  rw [← val_toZMod, toZMod_mul, toZMod_inv, toZMod_ofNat, toZMod_ofNat, ← ZMod.val_natCast, Nat.cast_mul, invMod_cast_n]

private theorem mul_g (k : ℕ) : C.mul k C.g = ((curve C).mul k (some (base C))).val := by
  rw [mul_G, val_coords, ← toExec_G, toExec_mul]

theorem sign_turn (D : Digest (domain C) H M h) (d : Interval C.n) (draw : ℕ → Interval C.n) (i : ℕ) :
    sign (domain C) H d M draw (fun _ => true) i = match Exec.ecdsaSign C.toParams d (draw i) (Exec.bits2int C.toParams h) with
      | some rs => some (some rs)
      | none => sign (domain C) H d M draw (fun _ => true) (i + 1) := by
  obtain ⟨v, hv, e⟩ := D
  have zero (x : GF C.n) : x = 0 ↔ x.val = 0 := ⟨fun e => e ▸ Nat.zero_mod _, fun e => GF.ext (e.trans (Nat.zero_mod _).symm)⟩
  rw [sign, Exec.ecdsaSign, mul_g, generateKeyPair, hv]
  cases (curve C).mul (draw i) (some (base C)) with
  | none => rfl
  | some R =>
    simp only [Point.val, Option.map, e, deriveInteger_eq, zero, val_s, elementToInteger, not_true, or_false]
    split_ifs <;> first | rfl | tauto

theorem signature_eq (D : Digest (domain C) H M h) (d k : Interval C.n) :
    signature (domain C) H M d k = Exec.ecdsaSign C.toParams d k (Exec.bits2int C.toParams h) := by
  cases e : Exec.ecdsaSign C.toParams d k (Exec.bits2int C.toParams h) with
  | some rs => rw [signature, sign_turn D, e]; rfl
  | none =>
    refine Option.eq_none_iff_forall_ne_some.2 fun (r, s) z => ?_
    obtain ⟨-, -, -, x, y, v, hR, hv, rfl, hr, rfl, hs⟩ := signs_of_sign _ _ _ (Option.join_eq_some_iff.1 z)
    obtain ⟨v', hv', e'⟩ := D
    cases hv.symm.trans hv'
    rw [Exec.ecdsaSign, mul_g, hR] at e
    rw [e', deriveInteger_eq, val_s] at hs
    simp [Point.val, hr, hs] at e

theorem verify_iff (D : Digest (domain C) H M h) (Q : C.Point) (r s : ℕ) : verify (domain C) H (toPoint Q) M r s ↔
    r < C.n ∧ s < C.n ∧ C.EcdsaValid Q (Exec.bits2int C.toParams h) r s := by
  obtain ⟨v, hv, e⟩ := D
  have := C.three_lt_n
  have u (a : ℕ) (P : C.Point) : (curve C).mul (GF.ofNat C.n a * (GF.ofNat C.n s)⁻¹).val (toPoint P) = toPoint (((a : C.S) * (s : C.S)⁻¹) • P) := by
    rw [mul_coords, ← val_toZMod, toZMod_mul, toZMod_inv, toZMod_ofNat, toZMod_ofNat, val_smul]
  simp only [verify, verifyWith_iff, hv, Option.some.injEq, exists_and_left, exists_eq_left', e, deriveInteger_eq, ← coords_G, u, add_coords,
    EcdsaValid]
  generalize ((Exec.bits2int C.toParams h : ℕ) * (s : C.S)⁻¹) • C.G + ((r : C.S) * (s : C.S)⁻¹) • Q = R
  by_cases hr : r < C.n; swap
  · exact iff_of_false (fun h => by omega) fun h => hr h.1
  by_cases hs : s < C.n; swap
  · exact iff_of_false (fun h => by omega) fun h => hs h.2.1
  rw [natCast_S_ne_zero_iff hr, natCast_S_ne_zero_iff hs]
  refine ⟨fun ⟨a, b, x, c, y, z⟩ => ⟨hr, hs, a.1, b.1, (xModN_iff_of_isAff (coords_eq_some.1 z) hr).2 (by rwa [val_toZMod])⟩, fun ⟨_, _, a, b, c⟩ => ?_⟩
  obtain ⟨x, y, z⟩ := exists_isAff c.ne_zero
  exact ⟨by omega, by omega, element x, (congrArg (· % _) (val_element x)).trans ((xModN_iff_of_isAff z hr).1 c), element y, coords_of_isAff z⟩

theorem validate_iff (Q : Option (ℕ × ℕ)) : validatePublicKey (domain C) Q ↔ ∃ P : C.Point, P ≠ 0 ∧ C.toExec P = Q := by
  constructor
  · rcases Q with _ | ⟨x, y⟩
    · nofun
    simp only [validatePublicKey]
    split
    next a b e =>
      intro v
      obtain ⟨P, p⟩ := onCurve_iff_coords.1 (of_decide_eq_true v).1
      obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
      exact ⟨P, fun z => by simp [z] at p, by rw [← val_coords, p, Fq.ofNat?_eq_some.1 e₁, Fq.ofNat?_eq_some.1 e₂]; rfl⟩
    · nofun
  · rintro ⟨P, h, rfl⟩
    obtain ⟨⟨x, y⟩, e⟩ := Option.ne_none_iff_exists'.1 (mt coords_eq_none.1 h)
    simp only [← val_coords, e, Point.val, Option.map, validatePublicKey, Fq.ofNat?_val]
    exact decide_eq_true ⟨onCurve_iff_coords.2 ⟨P, e⟩, by rw [← e, mul_coords, C.n_smul]; rfl⟩

end

variable {K : Fq} {T : Domain K} {c : Params} (h : Nist T c)

/-- STATUS: witness: a hash value is a digest in the sense of `Digest`, and every string, the empty one too, is one for some hash function and message. -/
theorem digests (T : Domain K) (D : Bytes) : (∀ H M v, hash H M = some v → toLib D = v → Digest T H M D) ∧ ∃ H M, Digest T H M D := by
  refine ⟨fun H M v e e' => ⟨v, e, ?_⟩, ?_⟩
  · have {n m} (a : Vector Byte n) (b : Vector Byte m) (e : a.toList = b.toList) : deriveInteger T a = deriveInteger T b := by
      obtain rfl : n = m := by simpa using congrArg List.length e
      rw [Vector.toList_inj.1 e]
    exact this _ _ (by simp [e'])
  · cases D with
    | nil => exact ⟨⟨1, 1, 3, fun _ _ => #v[0], by decide⟩, [], _, rfl, by
        simp only [deriveInteger, octetsToInteger_bitsToOctets, toList_first, List.take_length, octetsToBits_eq]
        split
        · simp; decide +kernel
        · have : clog2 T.n ∈ List.range 8 := List.mem_range.2 (by omega)
          simp; revert this; generalize clog2 T.n = k; revert k; decide +kernel⟩
    | cons b D => exact ⟨⟨_, _, 2 * (toLib (b :: D)).length + 1, fun _ _ => whole (toLib (b :: D)), by simp, le_rfl, by omega⟩, [], _, rfl, rfl⟩

include h

/-- STATUS: The executable encoders write the uncompressed and the compressed form of SEC 1, 2.3.3, for every point. -/
theorem Nist.encode {P : Point K} (hP : T.OnCurve P) :
    toLib (Exec.encodeU c P.val) = pointToOctets false P ∧ toLib (Exec.encodeC c P.val) = pointToOctets true P := by
  obtain ⟨C, rfl, ⟨⟩, hL⟩ := h.exists_curve
  obtain ⟨P, rfl⟩ := onCurve_iff_coords.1 hP
  rw [val_coords, ← eq_ofLib, ← eq_ofLib]
  exact ⟨(pointToOctets_coords hL P).1.symm, (pointToOctets_coords hL P).2.symm⟩

/-- STATUS: On every string the executable decoder gives what SEC 1, 2.3.4, gives. -/
theorem Nist.decode (m : Bytes) : Exec.decodeSec1 c m = (octetsToPoint T.toCurve (toLib m)).map Point.val := by
  obtain ⟨C, rfl, ⟨⟩, hL⟩ := h.exists_curve
  rw [octetsToPoint_eq hL, Option.map_map, show Point.val ∘ toPoint = C.toExec from funext val_coords, decodeSec1]
  cases e : Exec.decodeSec1 C.toParams m with
  | none => rfl
  | some A =>
    obtain ⟨Q, rfl⟩ : ∃ Q : C.Point, C.toExec Q = A := by
      unfold Exec.decodeSec1 at e
      split at e
      · cases e
      split_ifs at e
      · cases e; exact ⟨0, rfl⟩
      · obtain ⟨B, hB, rfl⟩ := Option.map_eq_some_iff.1 e
        exact (exec_decodeXY_iff.1 hB).imp fun _ h => h.1
      · obtain ⟨B, hB, rfl⟩ := Option.map_eq_some_iff.1 e
        exact (exec_decodeC_iff.1 hB).imp fun _ h => h.1
    rw [Option.bind_some, ofExec_eq_some_iff.2 rfl]; rfl

/-- STATUS: Round trips in the terms of SEC 1: the conversion of 2.3.4 gives `P` exactly if `P` is a point
of the curve and the string is one of its two forms by 2.3.3. -/
theorem Nist.round_trip (M : Standards.Bytes) (P : Point K) :
    octetsToPoint T.toCurve M = some P ↔ T.OnCurve P ∧ (M = pointToOctets false P ∨ M = pointToOctets true P) := by
  obtain ⟨C, rfl, ⟨⟩, -⟩ := h.exists_curve
  exact Tie.round_trip M P

omit h in
/-- STATUS: The decompression of SP 800-186, D.2.1, which has one test more than that of SEC 1, is
`liftX`, and it undoes the compression of every point. -/
theorem Nist.liftX {p : ℕ} [NeZero p] {T : Domain (.prime p)} (h : Nist T c) :
    (∀ (x : GF p) (t : Fin 2), (Exec.liftX c x.val (t == 1)).map some =
      (Sp800186.decompressPrime T.weierstrass (some (x, t))).map (Point.val (K := .prime p))) ∧
    ∀ P, T.OnCurve P → Sp800186.decompressPrime T.weierstrass (Sp800186.compressPrime P) = some P := by
  obtain ⟨C, rfl, ⟨⟩, -⟩ := h.exists_curve
  refine ⟨fun x t => Option.ext fun A => ?_, fun P => Sp800186.decompressPrime_compressPrime _⟩
  have tag (y : ℕ) : ((y % 2 == 1) = (t == 1)) ↔ y mod 2 = t := by
    rw [Fin.ext_iff, val_mod, Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, Fin.ext_iff]; omega
  simp only [Option.map_eq_some_iff, liftX_iff, Sp800186.decompressPrime_eq_some_iff, tag]
  constructor
  · rintro ⟨⟨_, _⟩, ⟨P, e, rfl, rfl⟩, rfl⟩
    refine ⟨toPoint P, ⟨onCurve_iff_coords.2 ⟨P, rfl⟩, ?_⟩, (val_coords P).trans e⟩
    rw [← val_coords] at e
    obtain ⟨⟨a, b⟩, p, e⟩ := Option.map_eq_some_iff.1 e
    obtain ⟨u, v⟩ := Prod.mk.inj e
    rw [p, ← GF.ext (x := a) (y := x) u, ← v]; rfl
  · rintro ⟨_ | ⟨a, b⟩, ⟨on, ⟨⟩⟩, rfl⟩
    obtain ⟨P, p⟩ := (onCurve_iff_coords (Q := some (x, b))).1 on
    exact ⟨_, ⟨P, by rw [← val_coords, p]; rfl, rfl, rfl⟩, rfl⟩

/-- STATUS: `decompress` reads a string of `L + 1` bytes by SEC 1, 2.3.4, and returns the point. -/
theorem Nist.decompress {m : Bytes} (hm : m.length = mlen K + 1) :
    Api.decompress c m = match octetsToPoint T.toCurve (toLib m) with
      | none => (.invalid, zeros (2 * mlen K))
      | some P => returns P := by
  obtain ⟨C, rfl, ⟨⟩, hL⟩ := h.exists_curve
  have := C.bits_large
  have := C.bits_le
  rw [mlen_p hL] at hm ⊢
  have e : C.decodeSec1 m = C.decodeC m := Option.ext fun P => by
    rw [decodeSec1_eq_some_iff, decodeC_eq_some_iff]
    by_cases z : P = 0
    · simp only [z, encodeU_zero, encodeC_zero, or_self, ne_eq, not_true, false_and, iff_false]
      rintro rfl; simp at hm; omega
    · obtain ⟨x, y, a⟩ := exists_isAff z
      refine (or_iff_right ?_).trans (and_iff_right z).symm
      rintro rfl; simp [encodeU_of_isAff a] at hm; omega
  rw [octetsToPoint_eq hL, e, api_decompress]
  cases d : C.decodeC m with
  | none => rfl
  | some P => simp only [Option.map_some, returns_coords hL, result, if_neg (decodeC_eq_some_iff.1 d).1]

/-- STATUS: For two strings of `L` bytes, `point_check` accepts exactly what the full validation of public keys of SEC 1, 3.2.2.1, accepts.
The partial validation of 3.2.3.1 and both validations of SP 800-56A (5.6.2.3.3, 5.6.2.3.4) and of SP 800-186 (D.1.1.2, D.1.1.1) accept the same,
and all refuse the point at infinity. -/
theorem Nist.pointCheck {x y : Bytes} (hx : x.length = mlen K) (hy : y.length = mlen K) :
    (Api.pointCheck c (x ++ y) = .ok ↔ validatePublicKey T (some (int x, int y))) ∧
    (∀ Q, ∀ v ∈ [partiallyValidatePublicKey T Q, (ECC.fullValidation T Q).isSome, (ECC.partialValidation T Q).isSome,
      Sp800186.fullValidation T Q, Sp800186.partialValidation T.toCurve Q], v = validatePublicKey T Q) ∧ ¬ validatePublicKey T none := by
  obtain ⟨C, rfl, ⟨⟩, hL⟩ := h.exists_curve
  rw [mlen_p hL] at hx hy
  refine ⟨?_, fun Q => ?_, nofun⟩
  · simp only [validate_iff, (int_eq _).1, api_pointCheck, ← decodeXY_eq_some_iff, decodeXY_append hx hy]
    exact exists_congr fun P => (and_iff_right_of_imp fun e z => by simp [z, toExec_zero] at e).symm
  · rw [← validatePublicKey_eq, ← partiallyValidatePublicKey_eq (domain C)]
    rcases Q with _ | ⟨a, b⟩
    · simp [partiallyValidatePublicKey, validatePublicKey, ECC.fullValidation, ECC.partialValidation]
    simp only [partiallyValidatePublicKey, validatePublicKey, ECC.fullValidation, ECC.partialValidation, Option.bind_eq_bind, Option.bind_some]
    rcases Fq.ofNat? (.prime C.p) a with _ | u <;> rcases Fq.ofNat? (.prime C.p) b with _ | v <;> try (simp; done)
    by_cases on : (curve C).OnCurve (some (u, v))
    · obtain ⟨P, p⟩ := onCurve_iff_coords.1 on
      have : (curve C).mul C.n (some (u, v)) = none := by rw [← p, mul_coords, C.n_smul]; rfl
      simp [on, this, guard]
    · simp [on, guard]

/-- STATUS: The strings that `point` of `Link` reads as points are those that pass the full validation: with
`04` in front, SEC 1, 2.3.4, reads two strings of `L` bytes as `P` exactly if their numbers are a valid key
and `P` has them as coordinates; and it refuses every string of another length than `2 L`. -/
theorem Nist.takes_valid :
    (∀ x y : Bytes, x.length = mlen K → y.length = mlen K → ∀ P,
      (point T (x ++ y) = some P ↔ validatePublicKey T (some (int x, int y)) ∧ P.val = some (int x, int y))) ∧
    ∀ m : Bytes, m.length ≠ 2 * mlen K → point T m = none := by
  obtain ⟨C, rfl, ⟨⟩, hL⟩ := h.exists_curve
  rw [mlen_p hL]
  refine ⟨fun x y hx hy P => ?_, fun m hm => ?_⟩
  · simp only [point_eq hL, validate_iff, (int_eq _).1, Option.map_eq_some_iff, decodeXY_append hx hy]
    exact ⟨fun ⟨Q, e, p⟩ => ⟨⟨Q, fun z => by simp [z, toExec_zero] at e, e⟩, p ▸ (val_coords Q).trans e⟩,
      fun ⟨⟨Q, _, e⟩, p⟩ => ⟨Q, e, Point.val_injective ((val_coords Q).trans (e.trans p.symm))⟩⟩
  · rw [point_eq hL, decodeXY, Exec.decodeXY, if_neg fun h => hm h.1]; rfl

/-- STATUS: For all strings, `mulBase`, `mul`, `mul2` and `add` return `k G`, `k P`, `a G + b P` and
`P + Q` in the sense of SEC 1, 2.2.1, with scalars read by 2.3.8 and points by 2.3.4. -/
theorem Nist.arithmetic (k a b m n : Bytes) :
    Api.mulBase c k = returns (T.mul (int k) T.G) ∧
    Api.mul c k m = (takes T (2 * mlen K) m fun P => returns (T.mul (int k) P)) ∧
    Api.mul2 c a b m = (takes T (2 * mlen K) m fun P => returns (T.add (T.mul (int a) T.G) (T.mul (int b) P))) ∧
    Api.add c m n = takes T (2 * mlen K) m fun P => takes T (2 * mlen K) n fun Q => returns (T.add P Q) := by
  obtain ⟨C, rfl, ⟨⟩, hL⟩ := h.exists_curve
  simp only [takes, point_eq hL, mlen_p hL, (int_eq _).1, ← coords_G, mul_coords, returns_coords hL]
  refine ⟨by rw [api_mulBase, scalar, natCast_smul], ?_⟩
  cases hM : C.decodeXY m with
  | none => have := api_invalid hM; exact ⟨(this k k).1, (this a b).2.2.1, (this n n).2.2.2.1⟩
  | some P =>
    simp only [Option.map_some, mul_coords, add_coords, returns_coords hL, api_mul k hM, api_mul2 a b hM, scalar, natCast_smul, true_and]
    cases hN : C.decodeXY n with
    | none => exact (api_invalid hN m m).2.2.2.2.1
    | some Q => simp only [Option.map_some, add_coords, returns_coords hL, api_add hM hN]

/-- STATUS: For a private key in `[1, n - 1]`, `mul_base` returns OK and the public key of SEC 1, 3.2.1, which passes the full validation. -/
theorem Nist.keyPair {d : Bytes} {d' : Interval T.n} (hd : int d = d') :
    ∃ x y, (generateKeyPair T d').Q = some (x, y) ∧ Api.mulBase c d = (.ok, ofLib (elementToOctets x) ++ ofLib (elementToOctets y)) ∧
      validatePublicKey T (Point.val (some (x, y))) := by
  obtain ⟨C, rfl, ⟨⟩, hL⟩ := h.exists_curve
  have : 1 ≤ d'.val ∧ d'.val ≤ C.n - 1 := d'.2
  have hn : d'.val • C.G ≠ 0 := fun z => by
    rw [← addOrderOf_dvd_iff_nsmul_eq_zero, C.addOrderOf_eq C.G_ne_zero] at z
    have := Nat.le_of_dvd (by omega) z; have := C.three_lt_n; omega
  obtain ⟨x, y, hP⟩ := exists_isAff hn
  refine ⟨element x, element y, (mul_G _).trans (coords_of_isAff hP), ?_, (validate_iff _).2 ⟨_, hn, by rw [← val_coords, coords_of_isAff hP]⟩⟩
  rw [api_mulBase, scalar, natCast_smul, ← (int_eq d).1, hd, result, if_neg hn, encodeXY_of_isAff hP, elementToOctets_element hL, elementToOctets_element hL]

/-- STATUS: For all strings, `ecdh` returns the x-coordinate of `d Q` in octets by SEC 1, 2.3.5, and reports infinity where `d Q` is the point at infinity. -/
theorem Nist.ecdh_any (d m : Bytes) : Api.ecdh c d m = takes T (mlen K) m fun Q =>
    match T.mul (int d) Q with
    | none => (.infinity, zeros (mlen K))
    | some (x, _) => (.ok, ofLib (elementToOctets x)) := by
  obtain ⟨C, rfl, ⟨⟩, hL⟩ := h.exists_curve
  simp only [takes, point_eq hL, (int_eq _).1]
  cases hM : C.decodeXY m with
  | none => exact (api_invalid hM d d).2.1.trans (by rw [← mlen_p hL]; rfl)
  | some P =>
    simp only [Option.map_some, mul_coords, ← natCast_smul]
    by_cases h0 : C.scalar d • P = 0
    · have hk := (smul_eq_zero.1 h0).resolve_right (decodeXY_eq_some_iff.1 hM).1
      rw [api_ecdh_zero hM hk, ← scalar, h0, ← mlen_p hL]; rfl
    · obtain ⟨x, y, hP⟩ := exists_isAff h0
      rw [api_ecdh d hM ⟨y, hP⟩, ← scalar, coords_of_isAff hP]
      simp only [elementToOctets_element hL]

/-- STATUS: For a private key in `[1, n - 1]`, `ecdh` returns the shared secret `Z` of SP 800-56A, 5.7.1.2, and reports
infinity where that gives an error; `Z` is the field element of SEC 1, 3.3.1, in octets. -/
theorem Nist.ecdh {d : Bytes} {d' : Interval T.n} (hd : int d = d') (m : Bytes) :
    (Api.ecdh c d m = takes T (mlen K) m fun Q =>
      match Q.bind (ECC.CDH T d') with
      | none => (.infinity, zeros (mlen K))
      | some Z => (.ok, ofLib Z)) ∧
    ∀ Q : Point K, Q.bind (ECC.CDH T d') = (DH T d' Q).map elementToOctets := by
  have cdh (Q) : ECC.CDH T d' Q = (T.mul d' (some Q)).map fun P => elementToOctets P.1 := by
    rw [ECC.CDH, h.numbers.2.2.2.2.2, one_mul]
    cases T.mul d' (some Q)
    exacts [rfl, congrArg some (fieldElementToByteString_eq _)]
  have dh (Q : Point K) : Q.bind (ECC.CDH T d') = (T.mul d' Q).map fun P => elementToOctets P.1 := by
    rcases Q with _ | Q
    · obtain ⟨C, rfl, ⟨⟩, -⟩ := h.exists_curve
      rw [show (curve C).mul d' none = none from (mul_coords _ 0).trans (by rw [nsmul_zero]; rfl)]; rfl
    · exact cdh Q
  refine ⟨?_, fun Q => by rw [dh, DH]; cases T.mul d' Q <;> rfl⟩
  rw [h.ecdh_any, hd]
  congr 1; funext Q
  rw [dh]; cases T.mul d' Q <;> rfl

/-- STATUS: For a digest of any length, `digest_to_e` writes the integer `e` of SEC 1, 4.1.3, step 5. -/
theorem Nist.digestToE (D : Bytes) : Api.digestToE c D = octets (mlen K) (deriveInteger T (whole (toLib D))) := by
  obtain ⟨C, rfl, ⟨⟩, hL⟩ := h.exists_curve
  rw [deriveInteger_eq, mlen_p hL, (octets_eq ((Exec.bits2int_spec _ _).1.trans_le (Nat.pow_le_pow_right two_pos C.bits_le))).1, Api.digestToE]

variable {H : Hash} {M : Standards.Bytes} {D : Bytes} (hD : Digest T H M D)
include hD

/-- STATUS: One turn of SEC 1, 4.1.3, for any selections of `k`: it ends with the signature of `Exec.ecdsaSign`, or returns to step 1 where that gives none. -/
theorem Nist.sign_turn (d : Interval T.n) (draw : ℕ → Interval T.n) (i : ℕ) :
    sign T H d M draw (fun _ => true) i = match Exec.ecdsaSign c d (draw i) (Exec.bits2int c D) with
      | some rs => some (some rs)
      | none => sign T H d M draw (fun _ => true) (i + 1) := by
  obtain ⟨C, rfl, ⟨⟩, -⟩ := h.exists_curve
  exact Tie.sign_turn hD ..

/-- STATUS: For a key and a nonce in `[1, n - 1]` and a digest of any length, `ecdsa_sign` after
`digest_to_e` writes the signature of SEC 1, 4.1.3, and reports infinity where that returns to step 1. -/
theorem Nist.sign_sec1 {d k : Bytes} {d' k' : Interval T.n} (hd : int d = d') (hk : int k = k') :
    Api.ecdsaSign c d k (Api.digestToE c D) = match signature T H M d' k' with
      | none => (.infinity, zeros (2 * mlen K))
      | some (r, s) => (.ok, octets (mlen K) r ++ octets (mlen K) s) := by
  obtain ⟨C, rfl, ⟨⟩, hL⟩ := h.exists_curve
  have : 1 ≤ d'.val ∧ d'.val ≤ C.n - 1 := d'.2
  have : 1 ≤ k'.val ∧ k'.val ≤ C.n - 1 := k'.2
  rw [(int_eq _).1] at hd hk
  rw [Api.ecdsaSign, if_pos (by omega), api_digestToE, signature_eq hD, hd, hk, mlen_p hL]
  rcases e : Exec.ecdsaSign C.toParams d' k' _ with _ | ⟨r, s⟩
  · rfl
  have lt {x} (h : x < C.n) := (octets_eq (l := C.bytes) (by rw [pow_mul]; exact h.trans C.n_lt_bytes)).1
  simp only [lt (exec_ecdsaSign_iff.1 e).1, lt (exec_ecdsaSign_iff.1 e).2.1]

/-- STATUS: For two strings of `L` bytes as the signature and a digest of any length, `ecdsa_verify`
after `digest_to_e` says OK exactly if the key is read as a point by SEC 1, 2.3.4, and 4.1.4 says valid. -/
theorem Nist.verify_sec1 {r s : Bytes} (hr : r.length = mlen K) (hs : s.length = mlen K) (m : Bytes) :
    Api.ecdsaVerify c (r ++ s) m (Api.digestToE c D) = .ok ↔ ∃ Q, point T m = some Q ∧ verify T H Q M (int r) (int s) := by
  obtain ⟨C, rfl, ⟨⟩, hL⟩ := h.exists_curve
  rw [mlen_p hL] at hr hs
  simp only [point_eq hL, (int_eq _).1]
  cases hM : C.decodeXY m with
  | none => simp [(api_invalid hM _ _).2.2.2.2.2.2]
  | some P =>
    obtain ⟨A, h1, h2⟩ := exec_decodeXY_of_some hM
    simp [Api.ecdsaVerify, h1, exec_ecdsaVerify_iff h2, verify_iff hD, api_digestToE, List.take_left' hr, List.drop_left' hr, hr, hs, two_mul]

omit hD in
/-- STATUS: `ecdsa_sign` refuses a key or a nonce outside `[1, n - 1]`, for which the standards define no signature. -/
theorem Nist.sign_refuses {d k : Bytes} (e : Bytes) (hr : ¬ ∃ d' k' : Interval T.n, int d = d' ∧ int k = k') :
    Api.ecdsaSign c d k e = (.invalid, zeros (2 * mlen K)) := by
  obtain ⟨C, rfl, ⟨⟩, hL⟩ := h.exists_curve
  rw [Api.ecdsaSign, mlen_p hL, if_neg fun z => hr ⟨⟨beNat d, z.1, Nat.le_sub_one_of_lt z.2.1⟩, ⟨beNat k, z.2.2.1, Nat.le_sub_one_of_lt z.2.2.2⟩, (int_eq d).1, (int_eq k).1⟩]

end NistP.Tie
