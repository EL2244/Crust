import NistP.GoSmall.Trace.Main
import NistP.Protocol.Standards.Rfc6979Thm
import NistP.Protocol.Standards.X690Thm
/-! # The terms of the statements, in those of the standards as note 000014 defines them (`Protocol/Standards/Link` has the terms of the comparison) -/
namespace NistP.GoSmall.Trace
open Curve Tie Standards Standards.Sec1
variable {C : Curve} {H : Hash} {M : Standards.Bytes} {digest : Bytes}

/-- STATUS: the two curves have the domain parameters of SP 800-186. -/
theorem domains : (⟨_, domain P384⟩ : Σ K, Domain K) = ⟨_, Sp800186.P384⟩ ∧ (⟨_, domain P521⟩ : Σ K, Domain K) = ⟨_, Sp800186.P521⟩ := Tie.domains

/-- STATUS: `Valid` is the verdict of SEC 1, 4.1.4, on the two halves of the signature. -/
theorem valid_sec1 (D : Digest (domain C) H M digest) (Q : C.Point) (sig : Bytes) : Valid C Q digest sig ↔
    verify (domain C) H (toPoint Q) M (int (sig.take C.bytes)) (int (sig.drop C.bytes)) := by
  rw [verify_iff D, (int_eq _).1, (int_eq _).1, Valid]

/-- STATUS: for a key and a nonce that are not zero modulo n, read as numbers in [1, n - 1], `EcdsaSigns` is the signature of SEC 1, 4.1.3. -/
theorem signs_sec1 (D : Digest (domain C) H M digest) {d k : C.S} {d' k' : Interval C.n} (hd : d.val = d') (hk : k.val = k') (r s : C.S) :
    C.EcdsaSigns d k (Exec.bits2int C.toParams digest : ℕ) r s ↔ signature (domain C) H M d' k' = some (r.val, s.val) := by
  simp only [signature_eq D, exec_ecdsaSign_iff, ← hd, ← hk, ZMod.natCast_zmod_val]
  exact ⟨fun h => ⟨r.val_lt, s.val_lt, h⟩, (·.2.2)⟩

/-- STATUS: witness: every string is a digest for some hash function and message. -/
theorem digest_exists (digest : Bytes) : ∃ H M, Digest (domain C) H M digest := (digests ..).2

/-- STATUS: `EcdhSecret` is the x-coordinate of the multiple by SEC 1, 2.2.1, and for a key in [1, n - 1] the shared secret of 3.3.1. -/
theorem secret_sec1 (P : C.Point) (x : C.F) : (∀ d : ℕ, C.EcdhSecret d P x ↔ ∃ y, (domain C).mul d (toPoint P) = some (element x, y)) ∧
    ∀ d : Interval C.n, C.EcdhSecret d P x ↔ DH (domain C) d (toPoint P) = some (element x) := by
  have any (d : ℕ) : C.EcdhSecret d P x ↔ ∃ y, (domain C).mul d (toPoint P) = some (element x, y) := by
    rw [mul_coords, EcdhSecret, natCast_smul]
    exact ⟨fun ⟨_, h⟩ => ⟨_, coords_of_isAff h⟩, fun ⟨_, h⟩ => ⟨_, toZMod_element x ▸ coords_eq_some.1 h⟩⟩
  refine ⟨any, fun d => (any d).trans ?_⟩
  rw [DH]
  rcases (domain C).mul d (toPoint P) with _ | ⟨a, b⟩ <;> simp

/-- STATUS: `encodeU` is the uncompressed form of SEC 1, 2.3.3, and the public key is that of 3.2.1. -/
theorem encode_sec1 (hC : C = P384 ∨ C = P521) (P : C.Point) : toLib (C.encodeU P) = pointToOctets false (toPoint P) ∧
    (∀ d : ℕ, toPoint ((d : C.S) • C.G) = (domain C).mul d (domain C).G) ∧ ∀ d : Interval C.n, toPoint ((d : C.S) • C.G) = (generateKeyPair (domain C) d).Q :=
  have any (d : ℕ) : toPoint ((d : C.S) • C.G) = (domain C).mul d (domain C).G := by rw [natCast_smul, ← mul_G]
  ⟨eq_ofLib.1 (pointToOctets_coords (by rcases hC with rfl | rfl <;> decide) P).1.symm, any, fun d => any d⟩

/-- STATUS: for a key below n and further data that the hash function takes, `candidate` is the first number of RFC 6979, 3.2 with 3.6, over HMAC of RFC 2104
and SHA-384 or SHA-512 of FIPS 180-4. -/
theorem candidate_rfc (d : ℕ) (digest further : Bytes) :
    (∀ hd hx, candidate P384 48 d digest further = first Sp800186.P384 Fips180.SHA384.bytes d digest further hd hx) ∧
    ∀ hd hx, candidate P521 64 d digest further = first Sp800186.P521 Fips180.SHA512.bytes d digest further hd hx :=
  ⟨fun hd hx => Nist.p384.candidate_rfc .sha384 _ _ hx hd, fun hd hx => Nist.p521.candidate_rfc .sha512 _ _ hx hd⟩

/-- STATUS: for numbers of at most 800 bits, `Der.signature` is the DER encoding by X.690 of the ECDSA-Sig-Value of SEC 1, C.5. -/
theorem der_x690 {r s : ℕ} (hr : r < 256 ^ 100) (hs : s < 256 ^ 100) :
    X690.encode (⟨r, s, none, none⟩ : ASN1.ECDSA_Sig_Value) = some (toLib (Der.signature r s)) := der_signature_eq hr hs

end NistP.GoSmall.Trace
