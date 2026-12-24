import Refine.Nilas.Statement.Coordinator
/-!
# The verifier: the certificate's test and the signature's test

A certificate is tested once for each key: the keys of the list differ, then its length and its byte `T`, its terms, then the signer set, the dates and
the vouches under the committee's identity keys. Each signature is then a stock ML-DSA-65 signature under the key, in
the terms' window. The identity keys and stock ML-DSA are the crate's outside calls, so the claims speak of `O.verify`.
-/
noncomputable section
namespace Refine.Nilas
open Aeneas Aeneas.Std Result Common Rust nilas Classical

variable (O : Oracles) (set : ℕ) (L : Nilas.Committee Bytes)

/-- The Rust list holds the committee `L` under parameter set `set`, hashed by `O`. -/
def ListHolds (v : list.List) : Prop :=
  L.Ok ∧ (set = 65 ∨ set = 87) ∧ setNo v.set = set ∧ bytes v.bytes.val = encodeList set L ∧
  (∀ k ∈ L.keys, k.length = if set = 65 then 1952 else 2592) ∧ v.t.val = L.t ∧ v.n.val = L.n ∧
  v.not_after.val = L.last ∧ List.ofFn (fixed 64 v.hash.val) = first (O.g (label "nilas/list") (encodeList set L)) 64

/-- The bytes of a signature of the parameter set. -/
def sigLen (set : ℕ) : ℕ := if set = 65 then 3309 else 4627

/-- **The certificate's test.** The refusals come in the crate's order: a key that stands twice in the list, length and byte `T`, terms' encoding, total
length (`Malformed`), signer set (`SignerSet`), dates and free bytes (`Terms`), then the first vouch that fails under
its party's key (`Vouch`). A certificate that passes gives its signer set, key and terms. -/
def Checks : Prop :=
  ∀ (X : nilas.Ext) (v : list.List) (x : Slice U8), Runs X O → ListHolds O set L v → x.val.length + 256 ≤ Usize.max →
    @certificate.check X v x ⦃ res => if ¬ L.keys.Nodup then res = .Err .Malformed else
      let c := bytes x.val; let T := L.t
      if c.length < 1 + T + 1952 ∨ (c.getD 0 0).val ≠ T then res = .Err .Malformed else
      let e := 1 + T + 1952 + 17 + (c.getD (1 + T + 1952 + 16) 0).val
      if c.length < e then res = .Err .Malformed
      else if c.length ≠ e + T * sigLen set then res = .Err .Malformed else
      let S := ((c.drop 1).take T).map Fin.val
      let pk := ((c.drop (1 + T)).take 1952)
      let τ : Nilas.Terms := ⟨number ((c.drop (1 + T + 1952)).take 8), number ((c.drop (1 + T + 1960)).take 8),
        (c.drop (1 + T + 1969)).take (e - (1 + T + 1969))⟩
      if ¬ Rising L.n S then res = .Err .SignerSet
      else if ¬ (τ.notBefore ≤ τ.notAfter ∧ τ.notAfter ≤ L.last ∧ τ.free.length ≤ 255) then res = .Err .Terms else
      let m := Nilas.formatted Nilas.vouchContext (List.ofFn (fixed 64 v.hash.val) ++ Nilas.le 1 T ++ byteList S ++ pk ++ τ.bytes)
      if ∃ j < T, O.verify set (L.keys.getD (S.getD j 0 - 1) []) m ((c.drop (e + sigLen set * j)).take (sigLen set)) = false
      then res = .Err .Vouch
      else ∃ k, res = .Ok k ∧ k.list = v.hash ∧ nats k.signers.val = S ∧ bytes k.pk.val = pk ∧ terms k.terms = τ ⦄

/-- **The signature's test.** The time lies in the key's window, the context has at most 255 bytes, and stock ML-DSA-65
takes the signature on the formatted message under the key. -/
def VerifiesSignature : Prop :=
  ∀ (X : nilas.Ext) (k : certificate.Certified) (now : U64) (ctx M σ : Slice U8), Runs X O →
    @certificate.Certified.verify X k now ctx M σ ⦃ b => b = true ↔
      (k.terms.not_before.val ≤ now.val ∧ now.val ≤ k.terms.not_after.val) ∧ ctx.val.length ≤ 255 ∧
      O.verify 0 (bytes k.pk.val) (Nilas.formatted (bytes ctx.val) (bytes M.val)) (bytes σ.val) = true ⦄

/-- **Identities** and the first false vouch: an identity is stock KeyGen on its seed, and the inner call `sign_any` signs through
stock ML-DSA. The public `sign` refuses the contexts of vouches of both parameter sets, and is the inner call at each other context.
`false_vouch` names the first vouch that stock ML-DSA refuses under its party's key, or place 0 for wrong lengths. -/
def Identities : Prop :=
  (∀ (X : nilas.Ext) (s : mldsa.params.Set) (seed : Std.Array U8 32#usize), Runs X O →
    @certificate.Identity.from_seed X s seed ⦃ r => r.map (fun i => (bytes i.public.val, bytes i.secret.val)) =
      O.keygen (setNo s) (fixed 32 seed.val) ∧ ∀ i ∈ r, i.set = s ⦄) ∧
  (∀ i : certificate.Identity, certificate.Identity.public_key i ⦃ p => bytes p.val = bytes i.public.val ⦄) ∧
  (∀ (X : nilas.Ext) (i : certificate.Identity) (ctx M : Slice U8) (rnd : Std.Array U8 32#usize), Runs X O →
    @certificate.Identity.sign_any X i ctx M rnd ⦃ r =>
      match (if ctx.val.length ≤ 255 then O.sign (setNo i.set) (bytes i.secret.val)
          (Nilas.formatted (bytes ctx.val) (bytes M.val)) (fixed 32 rnd.val) else none), r with
      | some σ, .Ok v => bytes v.val = σ
      | none, .Err k => k = .Identity
      | _, _ => False ⦄) ∧
  (∀ (X : nilas.Ext) (i : certificate.Identity) (ctx M : Slice U8) (rnd : Std.Array U8 32#usize),
    @certificate.Identity.sign X i ctx M rnd =
      if bytes ctx.val = label "nilas/vouch" ∨ bytes ctx.val = label "nilas-87/vouch" then ok (.Err .Identity)
      else @certificate.Identity.sign_any X i ctx M rnd) ∧
  ∀ (X : nilas.Ext) (ctx : Slice U8) (v : list.List) (S m vs : Slice U8), Runs X O → ListHolds O set L v →
    @certificate.false_vouch X ctx v S m vs ⦃ r =>
      if 255 < S.val.length ∨ vs.val.length ≠ sigLen set * S.val.length then r.map (·.val) = some 0
      else r.map (·.val) = (List.range S.val.length).find? fun j =>
        !(decide (ctx.val.length ≤ 255) && O.verify set (if 1 ≤ (nats S.val)[j]! ∧ (nats S.val)[j]! ≤ L.n then
          L.keys.getD ((nats S.val)[j]! - 1) [] else []) (Nilas.formatted (bytes ctx.val) (bytes m.val))
          (((bytes vs.val).drop (sigLen set * j)).take (sigLen set))) ⦄

end Refine.Nilas
end
