import NistP.Protocol.ApiExec
import NistP.Protocol.Ecdsa
import NistP.Protocol.Ecdh

/-!
# What the functions on bytes mean in the group

For each function of `NistP.Protocol.ApiExec`: its value on valid and on invalid input, in terms of
the group of points. `NistP.Protocol.Shell` has a model with stand-ins and masks in place of branches,
and shows that the model computes these functions.
-/
namespace NistP.Curve
open Api
variable (C : Curve)

/-- A byte string as a scalar: its number modulo `n`. -/
def scalar (k : Bytes) : C.S := (beNat k : C.S)

open Classical in
/-- Status and output for a point of the group. -/
noncomputable def result (P : C.Point) : Status × Bytes :=
  if P = 0 then (.infinity, zeros (2 * C.bytes)) else (.ok, C.encodeXY P)

variable {C}

theorem outPoint_toExec (P : C.Point) : outPoint C.toParams (C.toExec P) = C.result P := by
  by_cases h : P = 0
  · simp [h, result, outPoint]
  · obtain ⟨x, y, hP⟩ := exists_isAff h
    simp [result, h, encodeXY, toExec_of_isAff hP, outPoint]

theorem exec_decodeXY_of_some {bs : Bytes} {P : C.Point} (h : C.decodeXY bs = some P) :
    ∃ A, Exec.decodeXY C.toParams bs = some A ∧ C.toExec P = some A := by
  obtain ⟨A, h1, h2⟩ := Option.bind_eq_some_iff.1 h
  exact ⟨A, h1, ofExec_eq_some_iff.1 h2⟩

theorem exec_decodeXY_of_none {bs : Bytes} (h : C.decodeXY bs = none) :
    Exec.decodeXY C.toParams bs = none := by
  have := decodeXY_refines (C := C) bs
  rw [h] at this
  simpa using this.symm

theorem exec_mul_scalar (k : Bytes) (P : C.Point) :
    C.mul (beNat k % C.n) (C.toExec P) = C.toExec (C.scalar k • P) := by
  rw [toExec_mul, mod_n_smul, scalar, natCast_smul]

/-- STATUS: `mulBase` returns `k G` for any string `k`, read modulo `n`. -/
theorem api_mulBase (k : Bytes) : Api.mulBase C.toParams k = C.result (C.scalar k • C.G) := by
  rw [Api.mulBase, ← toExec_G, exec_mul_scalar, outPoint_toExec]

/-- STATUS: `mul` returns `k P` if the string is the encoding of a point `P`. -/
theorem api_mul (k : Bytes) {bs : Bytes} {P : C.Point} (h : C.decodeXY bs = some P) :
    Api.mul C.toParams k bs = C.result (C.scalar k • P) := by
  obtain ⟨A, h1, h2⟩ := exec_decodeXY_of_some h
  simp only [Api.mul, withPoint, h1]
  rw [← h2, exec_mul_scalar, outPoint_toExec]

/-- STATUS: `mul2` returns `a G + b P` if the string is the encoding of a point `P`. -/
theorem api_mul2 (a b : Bytes) {bs : Bytes} {P : C.Point} (h : C.decodeXY bs = some P) :
    Api.mul2 C.toParams a b bs = C.result (C.scalar a • C.G + C.scalar b • P) := by
  obtain ⟨A, h1, h2⟩ := exec_decodeXY_of_some h
  simp only [Api.mul2, withPoint, h1]
  rw [← h2, exec_mul2, mod_n_smul, mod_n_smul, outPoint_toExec, scalar, scalar, natCast_smul,
    natCast_smul]

/-- STATUS: `add` returns `P + Q` if both strings are encodings of points. -/
theorem api_add {bs cs : Bytes} {P Q : C.Point} (hP : C.decodeXY bs = some P)
    (hQ : C.decodeXY cs = some Q) : Api.add C.toParams bs cs = C.result (P + Q) := by
  obtain ⟨A, h1, h2⟩ := exec_decodeXY_of_some hP
  obtain ⟨B, h3, h4⟩ := exec_decodeXY_of_some hQ
  simp only [Api.add, withPoint, h1, h3]
  rw [← h2, ← h4, toExec_add, outPoint_toExec]

/-- STATUS: `ecdh` returns the shared secret if the point is valid and the key is not zero modulo `n`. -/
theorem api_ecdh (k : Bytes) {bs : Bytes} {P : C.Point} (h : C.decodeXY bs = some P) {z : C.F}
    (hz : C.EcdhSecret (C.scalar k) P z) :
    Api.ecdh C.toParams k bs = (.ok, beBytes C.bytes z.val) := by
  obtain ⟨A, h1, h2⟩ := exec_decodeXY_of_some h
  have : Exec.ecdh C.toParams (beNat k % C.n) A = some z.val :=
    (exec_ecdh_iff h2).2 ⟨ZMod.val_lt z, by rwa [ZMod.natCast_mod, ZMod.natCast_zmod_val]⟩
  simp only [Api.ecdh, withPoint, h1, this]

/-- STATUS: `ecdh` reports infinity and writes zeros if the point is valid and the key is zero modulo
`n`. -/
theorem api_ecdh_zero {k bs : Bytes} {P : C.Point} (h : C.decodeXY bs = some P)
    (hk : C.scalar k = 0) : Api.ecdh C.toParams k bs = (.infinity, zeros C.bytes) := by
  obtain ⟨A, h1, h2⟩ := exec_decodeXY_of_some h
  simp only [Api.ecdh, withPoint, h1, Exec.ecdh]
  rw [← h2, exec_mul_scalar, (smul_eq_zero_iff _ _).2 (.inl hk)]
  rfl

/-- STATUS: Every function that takes a point says invalid for a string that is not the encoding of a
point, whatever the other inputs are; those with an output write zeros. -/
theorem api_invalid {bs : Bytes} (h : C.decodeXY bs = none) (a b : Bytes) :
    Api.mul C.toParams a bs = (.invalid, zeros (2 * C.bytes)) ∧
    Api.ecdh C.toParams a bs = (.invalid, zeros C.bytes) ∧
    Api.mul2 C.toParams a b bs = (.invalid, zeros (2 * C.bytes)) ∧
    Api.add C.toParams bs a = (.invalid, zeros (2 * C.bytes)) ∧
    Api.add C.toParams a bs = (.invalid, zeros (2 * C.bytes)) ∧
    Api.pointCheck C.toParams bs = .invalid ∧
    Api.ecdsaVerify C.toParams a bs b = .invalid := by
  have h1 := exec_decodeXY_of_none h
  simp only [Api.mul, Api.ecdh, Api.mul2, Api.add, Api.pointCheck, Api.ecdsaVerify, withPoint, h1,
    true_and]
  refine ⟨?_, by simp, trivial⟩
  split <;> rfl

/-- STATUS: `pointCheck` accepts exactly the encodings of finite points. -/
theorem api_pointCheck (bs : Bytes) : Api.pointCheck C.toParams bs = .ok ↔
    ∃ P : C.Point, P ≠ 0 ∧ bs = C.encodeXY P := by
  cases h : C.decodeXY bs with
  | none =>
    rw [(api_invalid h [] []).2.2.2.2.2.1]
    refine ⟨nofun, fun ⟨P, hP⟩ => ?_⟩
    rw [decodeXY_eq_some_iff.2 hP] at h; cases h
  | some P =>
    obtain ⟨A, h1, -⟩ := exec_decodeXY_of_some h
    simp only [Api.pointCheck, h1, Option.isSome_some, ite_true, true_iff]
    exact ⟨P, decodeXY_eq_some_iff.1 h⟩

/-- STATUS: `decompress` writes `x || y` of the point that `decodeC` gives, and refuses where that gives none
(`api_decompress_cases` says this without the decoder). -/
theorem api_decompress (bs : Bytes) : Api.decompress C.toParams bs =
    match C.decodeC bs with
    | some P => (.ok, C.encodeXY P)
    | none => (.invalid, zeros (2 * C.bytes)) := by
  have := decodeC_refines (C := C) bs
  rw [Api.decompress]
  cases h : C.decodeC bs <;> cases h' : Exec.decodeC C.toParams bs <;> simp [h, h'] at this ⊢
  rw [encodeXY, this]

/-- STATUS: `ecdsaSign` returns `r || s` if key and nonce are in `[1, n-1]` and `(r, s)` is their
signature of `e`. -/
theorem api_ecdsaSign {d k e : Bytes} (hd : 0 < beNat d ∧ beNat d < C.n)
    (hk : 0 < beNat k ∧ beNat k < C.n) {r s : C.S}
    (h : C.EcdsaSigns (C.scalar d) (C.scalar k) (C.scalar e) r s) :
    Api.ecdsaSign C.toParams d k e = (.ok, beBytes C.bytes r.val ++ beBytes C.bytes s.val) := by
  have : Exec.ecdsaSign C.toParams (beNat d) (beNat k) (beNat e) = some (r.val, s.val) :=
    exec_ecdsaSign_iff.2 ⟨ZMod.val_lt r, ZMod.val_lt s, by simpa [scalar] using h⟩
  rw [Api.ecdsaSign, ite_eq_left ⟨hd.1, hd.2, hk.1, hk.2⟩, this]

/-- STATUS: `ecdsaSign` asks for another nonce, and writes zeros, if key and nonce are in range but
give no signature (`r` or `s` is zero). -/
theorem api_ecdsaSign_retry {d k e : Bytes} (hd : 0 < beNat d ∧ beNat d < C.n)
    (hk : 0 < beNat k ∧ beNat k < C.n)
    (h : ¬ ∃ r s, C.EcdsaSigns (C.scalar d) (C.scalar k) (C.scalar e) r s) :
    Api.ecdsaSign C.toParams d k e = (.infinity, zeros (2 * C.bytes)) := by
  rw [Api.ecdsaSign, ite_eq_left ⟨hd.1, hd.2, hk.1, hk.2⟩]
  split
  · rfl
  · rename_i r s hrs
    exact absurd ⟨_, _, (exec_ecdsaSign_iff.1 hrs).2.2⟩ h

/-- STATUS: `ecdsaSign` refuses a key or nonce outside `[1, n-1]`, and writes zeros. -/
theorem api_ecdsaSign_invalid {d k e : Bytes}
    (h : ¬ (0 < beNat d ∧ beNat d < C.n ∧ 0 < beNat k ∧ beNat k < C.n)) :
    Api.ecdsaSign C.toParams d k e = (.invalid, zeros (2 * C.bytes)) := by
  rw [Api.ecdsaSign, ite_eq_right h]

/-- STATUS: For a valid public key, `ecdsaVerify` accepts exactly if the signature has `2 L` bytes, both
halves lie in [1, n − 1] and the verification relation holds; otherwise it says invalid. -/
theorem api_ecdsaVerify (rs e : Bytes) {bs : Bytes} {Q : C.Point} (h : C.decodeXY bs = some Q) :
    (Api.ecdsaVerify C.toParams rs bs e = .ok ↔ rs.length = 2 * C.bytes ∧
      beNat (rs.take C.bytes) < C.n ∧ beNat (rs.drop C.bytes) < C.n ∧
        C.EcdsaValid Q (C.scalar e) (C.scalar (rs.take C.bytes)) (C.scalar (rs.drop C.bytes))) ∧
    Api.ecdsaVerify C.toParams rs bs e ≠ .infinity := by
  obtain ⟨A, h1, h2⟩ := exec_decodeXY_of_some h
  simp only [Api.ecdsaVerify, h1, scalar, ← exec_ecdsaVerify_iff h2]
  split
  · simpa
  · rename_i hn; simpa using hn

/-- STATUS: End to end on bytes: what `ecdsaSign` writes with status OK is accepted by
`ecdsaVerify` under the public key that `mulBase` writes for the same private key. -/
theorem api_sign_verify {d k e rs : Bytes} (h : Api.ecdsaSign C.toParams d k e = (.ok, rs)) :
    (Api.mulBase C.toParams d).1 = .ok ∧
      Api.ecdsaVerify C.toParams rs (Api.mulBase C.toParams d).2 e = .ok := by
  rw [Api.ecdsaSign] at h
  split at h
  swap; · cases h
  rename_i hr
  split at h
  · cases h
  rename_i r s hrs
  cases h
  obtain ⟨h1, h2, h3⟩ := exec_ecdsaSign_iff.1 hrs
  have hQ : C.scalar d • C.G ≠ 0 :=
    smul_ne_zero ((natCast_S_ne_zero_iff hr.2.1).2 hr.1) C.G_ne_zero
  rw [api_mulBase, result, ite_eq_right hQ]
  refine ⟨rfl, (api_ecdsaVerify _ _ (decodeXY_eq_some_iff.2 ⟨hQ, rfl⟩)).1.2 ?_⟩
  rw [List.take_left' (length_beBytes _ _), List.drop_left' (length_beBytes _ _)]
  simp only [scalar, beNat_beBytes (h1.trans C.n_lt_bytes), beNat_beBytes (h2.trans C.n_lt_bytes)]
  exact ⟨by simp [two_mul], h1, h2, h3.valid⟩

/-- STATUS: The scalar functions write the reduced sum, product, inverse (zero for zero) and residue
modulo `n`. -/
theorem api_scalar (a b : Bytes) :
    Api.scalarAdd C.toParams a b = beBytes C.bytes (C.scalar a + C.scalar b).val ∧
    Api.scalarMul C.toParams a b = beBytes C.bytes (C.scalar a * C.scalar b).val ∧
    Api.scalarInv C.toParams a = beBytes C.bytes (C.scalar a)⁻¹.val ∧
    Api.scalarReduceWide C.toParams a = beBytes C.bytes (C.scalar a).val := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Api.scalarAdd, scalar, scalar, ← Nat.cast_add, ZMod.val_natCast]
  · rw [Api.scalarMul, scalar, scalar, ← Nat.cast_mul, ZMod.val_natCast]
  · rw [Api.scalarInv, scalar, ← invMod_cast_n, ZMod.val_cast_of_lt (invMod_lt _ C.n_prime.pos)]
  · rw [Api.scalarReduceWide, scalar, ZMod.val_natCast]

/-- STATUS: The output of `digestToE`, read as a number, is `bits2int` of the digest. -/
theorem api_digestToE (h : Bytes) :
    beNat (Api.digestToE C.toParams h) = Exec.bits2int C.toParams h := by
  refine beNat_beBytes ((Exec.bits2int_spec _ h).1.trans_le ?_)
  rw [show 256 = 2 ^ 8 from rfl, ← pow_mul]
  exact Nat.pow_le_pow_right (by decide) C.bits_le

/-- STATUS: The outputs have the stated lengths for all inputs: `2 L` bytes for points and signatures,
`L` bytes for shared secrets and scalars. -/
theorem _root_.NistP.Api.output_lengths (c : Params) (a b d : Bytes) :
    (Api.mulBase c a).2.length = 2 * c.bytes ∧ (Api.mul c a b).2.length = 2 * c.bytes ∧
    (Api.mul2 c a b d).2.length = 2 * c.bytes ∧ (Api.add c a b).2.length = 2 * c.bytes ∧
    (Api.decompress c a).2.length = 2 * c.bytes ∧ (Api.ecdsaSign c a b d).2.length = 2 * c.bytes ∧
    (Api.ecdh c a b).2.length = c.bytes ∧ (Api.digestToE c a).length = c.bytes ∧
    (Api.scalarAdd c a b).length = c.bytes ∧ (Api.scalarMul c a b).length = c.bytes ∧
    (Api.scalarInv c a).length = c.bytes ∧ (Api.scalarReduceWide c a).length = c.bytes := by
  have ho (P : EPoint) : (outPoint c P).2.length = 2 * c.bytes := by
    rcases P with _ | ⟨x, y⟩ <;> simp [outPoint, Exec.encodeXY, two_mul]
  have hw {len : ℕ} {P : Bytes} {f : ℕ × ℕ → Status × Bytes} (h : ∀ Q, (f Q).2.length = len) :
      (withPoint c len P f).2.length = len := by
    unfold withPoint; split
    · simp
    · exact h _
  refine ⟨ho _, hw fun _ => ho _, hw fun _ => ho _, hw fun _ => hw fun _ => ho _, ?_, ?_,
    hw fun _ => ?_, length_beBytes _ _, length_beBytes _ _, length_beBytes _ _, length_beBytes _ _,
    length_beBytes _ _⟩
  · unfold Api.decompress; split <;> simp [Exec.encodeXY, two_mul]
  · unfold Api.ecdsaSign; split
    · split <;> simp [two_mul]
    · simp
  · split <;> simp

end NistP.Curve
