import Refine.Nilas.Statement
import Rust.NilasRoot.Funs
import NilasRoot.Statement.Units
/-!
# The crate nilas-root refines NilasRoot

The bounds `NilasRoot.UnderRoot` and `NilasRoot.X509.UnderRoot` speak of an approver's test (`testVouches`), of the
strings that it forms (`Fields.bytes` and `X509.string`), of the verifier's reading of a string, and of the contexts that
stay free. The claims say that the crate's calls compute these functions on all bytes, with no panic, for every answer of
the crate's outside calls. A policy on terms only removes approvals. The plain verifier also refuses the root's own key, and the writer of X.509 strings the key of its anchor. The model takes both, and no bound rests on these refusals. These claims are functional, and
`Statement/Game.lean` carries the bounds to the code.
-/
noncomputable section
namespace Refine.NilasRoot
open Aeneas Aeneas.Std Result Common Rust nilas nilas_root Classical Refine.Nilas
open _root_.NilasRoot (Fields Vouched testVouches certContext formatted)

variable (O : Oracles) (set : ℕ) (P : Nilas.Params) (L : Nilas.Committee Bytes)

/-- The identity keys as the approver meets them: it only verifies, by the stock call. -/
abbrev stock : SigScheme Bytes fun _ => Out :=
  ⟨Bytes, Unit, Bytes, pure ([], ()), fun _ _ => pure none, fun k m σ => pure (O.verify set k m σ = true)⟩
/-- A certificate on bytes as the model's value, if its first byte is `T` and its length fits. -/
def vouchedOf (c : Bytes) : Option (Vouched (stock O set)) :=
  let pk := (c.drop (1 + L.t)).take 1952
  if 1 + L.t + 1952 ≤ c.length ∧ (c.getD 0 0).val = L.t then (termsOf (c.drop (1 + L.t + 1952))).bind fun τ =>
    let e := 1 + L.t + 1952 + τ.2
    if c.length = e + L.t * sigLen set then some ⟨L, ((c.drop 1).take L.t).map Fin.val, fix 32 pk,
      fun i => .ofNat 1024 (field 10 (pk.drop 32) i), τ.1,
      (List.range L.t).map fun j => (c.drop (e + sigLen set * j)).take (sigLen set)⟩ else none
  else none
/-- The fields that the model's test of the vouches gives. -/
def tested (c : Bytes) : Option Fields :=
  (vouchedOf O set L c).bind fun v => (eval (ans O set P.b) (testVouches P (stock O set) v)).join
/-- The policy takes terms that are in order and short enough, begin near the clock's time, and whose note ends with the suffix.
The suffix is the whole note, or it begins with a dot and ends a host name of at most 253 bytes. So an empty suffix passes only
an empty note. -/
def Allows (p : Policy) (τ : Nilas.Terms) (now : ℕ) : Prop :=
  τ.notBefore ≤ τ.notAfter ∧ τ.notAfter - τ.notBefore ≤ p.longest.val ∧ τ.notBefore - now ≤ p.skew.val ∧ now - τ.notBefore ≤ p.skew.val ∧
  bytes p.suffix.val <:+ τ.free ∧ (τ.free.length = p.suffix.val.length ∨
    ((bytes p.suffix.val).head? = some 46 ∧ τ.free.length ≤ 253 ∧ _root_.NilasRoot.X509.hostName τ.free))
def keyBytes (f : Fields) : Bytes := PK.encode ⟨f.rho, 0, f.t1⟩
/-- The Rust anchor holds the model's, with the name that follows from it and a key of its set. -/
def HoldsAnchor (a : x509.Anchor) (m : _root_.NilasRoot.X509.Anchor) : Prop :=
  m.last.val = (match a.set with | .MlDsa44 => 17 | .MlDsa65 => 18 | .MlDsa87 => 19) ∧ bytes a.digest.val = m.digest ∧
  m.digest.length = 56 ∧ bytes a.name.val = m.name ∧ a.key.val.length = pkLen a.set
def serial (x : Bytes) : Bytes := first (O.g (label "nilas-root/serial") x) 20

/-- **A new approver** holds the list that it was given, in which no key stands twice, and its policy. -/
def Starts : Prop := ∀ (X : nilas_root.Ext) (x : Slice U8) (p : Policy), Runs X.toExt O → @Approver.new X x p ⦃ r =>
  match r with
  | .Ok a => ListGood (bytes x.val) ∧ ListHolds O (listOf (bytes x.val)).2 (listOf (bytes x.val)).1 a.list ∧ a.policy = p
  | .Err k => k = .Malformed ∧ ¬ ListGood (bytes x.val) ⦄

/-- **The approver** forms a string only for fields that the model's test gives and the policy allows, and in X.509 only for
another key than the anchor's. If the test gives none, it refuses as Nilas's own test of the certificate does. -/
def Approves : Prop := ∀ (X : nilas_root.Ext) (a : Approver) (c : Slice U8) (now : U64), Runs X.toExt O →
  ListHolds O set L a.list → L.keys.Nodup → P.T = L.t → c.val.length + 256 ≤ Usize.max →
  @Approver.plain X a c now ⦃ r => match tested O set P L (bytes c.val) with
    | some f => if Allows a.policy f.terms now.val then ∃ s, r = .Ok s ∧ bytes s.val = f.bytes else r = .Err .Terms
    | none => ∃ e, r = .Err e ∧ @certificate.check X.toExt a.list c = ok (.Err e) ⦄ ∧
  ∀ root m, HoldsAnchor root m → @Approver.x509 X a root c now ⦃ r => match tested O set P L (bytes c.val) with
    | some f => if Allows a.policy f.terms now.val then if keyBytes f = bytes root.key.val then r = .Err .Malformed else
        match _root_.NilasRoot.X509.string m (serial O f.bytes) (List.ofFn f.h) (keyBytes f) f.terms with
        | some M => ∃ s, r = .Ok s ∧ bytes s.val = M
        | none => r = .Err .Terms
      else r = .Err .Terms
    | none => ∃ e, r = .Err e ∧ @certificate.check X.toExt a.list c = ok (.Err e) ⦄

/-- **Free contexts and the policy.** A context passes if it has 1 to 255 bytes and does not begin with the reserved bytes,
as the context of certificates does. So the model counts each context that passes as free. -/
def Frees : Prop := (bytes plain.CONTEXT.val = certContext ∧ label "nilas-root/" <+: certContext ∧
    bytes plain.FLURRY.val = label "nilas-root/flurry" ∧ bytes plain.RANGE_KEYS.val = label "nilas-root/range-keys") ∧
  (∀ ctx : Slice U8, free ctx ⦃ b => b = true ↔ ctx.val.length ≤ 255 ∧ bytes ctx.val ≠ [] ∧
    ¬ label "nilas-root/" <+: bytes ctx.val ⦄) ∧
  (∀ ctx : Slice U8, plain.reserved ctx ⦃ b => b = true ↔ label "nilas-root/" <+: bytes ctx.val ⦄) ∧
  ∀ (p : Policy) (τ : certificate.Terms) (now : U64), Policy.allows p τ now ⦃ b => b = true ↔ Allows p (terms τ) now.val ⦄

/-- **The plain format.** The string and the credential on bytes, and the verifier's test. A credential passes if its key is
not the root's and stock ML-DSA takes its signature under the root's key and the reserved context. The key that it gives holds the parts of the
string, and these are fields of the model if the dates are in order. Otherwise no time lies between them. -/
def Plain : Prop :=
  (∀ k : certificate.Certified, k.terms.note.val.length + 81 + k.pk.val.length ≤ Usize.max →
    plain.string k ⦃ s => bytes s.val = bytes k.list.val ++ bytes k.pk.val ++ (terms k.terms).bytes ⦄) ∧
  (∀ s σ : Slice U8, s.val.length + σ.val.length ≤ Usize.max →
    plain.credential s σ ⦃ c => bytes c.val = bytes s.val ++ bytes σ.val ⦄) ∧
  ∀ (X : nilas_root.Ext) (s : mldsa.params.Set) (root x : Slice U8), Runs X.toExt O → x.val.length + 256 ≤ Usize.max →
    @plain.check X s root x ⦃ r => let c := bytes x.val
      match termsOf (c.drop 2016) with
      | none => r = .Err .Malformed
      | some (τ, n) => if (c.drop 64).take 1952 = bytes root.val then r = .Err .Malformed
        else if O.verify (setNo s) (bytes root.val) (formatted certContext (c.take (2016 + n))) (c.drop (2016 + n))
        then ∃ k, r = .Ok k ∧ k.signers.val = [] ∧ bytes k.list.val = c.take 64 ∧ bytes k.pk.val = (c.drop 64).take 1952 ∧
          terms k.terms = τ ∧ (τ.notBefore ≤ τ.notAfter → ∃ f : Fields, f.bytes = c.take (2016 + n) ∧
            List.ofFn f.h = bytes k.list.val ∧ keyBytes f = bytes k.pk.val ∧ f.terms = τ)
        else r = .Err .Vouch ⦄

/-- **The X.509 format.** The anchor of a key, the string for a certified key other than the anchor's, the certificate around a string, and the
anchor's own certificate, which the root never signs: it may certify end keys alone, holds the anchor's key, runs from
1970 to the end of 9999 and carries an empty signature. -/
def Writes : Prop :=
  (∀ (X : nilas_root.Ext) (s : mldsa.params.Set) (key : Slice U8), Runs X.toExt O → @x509.Anchor.new X s key ⦃ r =>
    match r with
    | .Ok a => a.set = s ∧ a.key.val = key.val ∧ ∃ m, HoldsAnchor a m ∧
        m.digest = first (O.g (label "nilas-root/anchor") (bytes key.val)) 56
    | .Err k => k = .Malformed ∧ key.val.length ≠ pkLen s ⦄) ∧
  (∀ (X : nilas_root.Ext) (a : x509.Anchor) m (k : certificate.Certified), Runs X.toExt O → HoldsAnchor a m →
    @x509.string X a k ⦃ r => if bytes k.pk.val = bytes a.key.val then r = .Err .Malformed else match _root_.NilasRoot.X509.string m
        (serial O (bytes k.list.val ++ bytes k.pk.val ++ (terms k.terms).bytes)) (bytes k.list.val) (bytes k.pk.val)
        (terms k.terms) with
      | some M => ∃ s, r = .Ok s ∧ bytes s.val = M
      | none => r = .Err .Terms ⦄) ∧
  (∀ (a : x509.Anchor) m (s σ : Slice U8), HoldsAnchor a m → s.val.length + σ.val.length + 64 ≤ Usize.max →
    x509.certificate a s σ ⦃ c => bytes c.val = _root_.NilasRoot.X509.tlv 0x30
      (bytes s.val ++ _root_.NilasRoot.X509.algorithm m.last ++ _root_.NilasRoot.X509.bits (bytes σ.val)) ⦄) ∧
  ∀ (a : x509.Anchor) m, HoldsAnchor a m → x509.Anchor.certificate a ⦃ c => bytes c.val =
    _root_.NilasRoot.X509.tlv 0x30 (_root_.NilasRoot.X509.toBeSigned m ((m.digest.drop 20).take 20)
      (_root_.NilasRoot.X509.time 0 ++ _root_.NilasRoot.X509.time _root_.NilasRoot.X509.lastSecond) m.name
      (_root_.NilasRoot.X509.algorithm m.last ++ _root_.NilasRoot.X509.bits (bytes a.key.val))
      (_root_.NilasRoot.X509.extension 19 true (_root_.NilasRoot.X509.tlv 0x30 [0x01, 1, 0xff, 0x02, 1, 0]) ++
        _root_.NilasRoot.X509.extension 15 true [0x03, 2, 2, 4] ++
        _root_.NilasRoot.X509.extension 14 false (_root_.NilasRoot.X509.tlv 0x04 (m.digest.take 20))) ++
      _root_.NilasRoot.X509.algorithm m.last ++ _root_.NilasRoot.X509.bits []) ⦄

/-- **Other kinds of keys.** The plain test, which refuses a context without the reserved bytes and the root's own key, and the model's strings for Flurry and for range keys, on keys other than the anchor's. The model's
claim `X509.Beside` keeps the bound for Nilas's keys under a root that also signs these strings, for a verifier that refuses them. -/
def Kinds : Prop := ∀ X : nilas_root.Ext, Runs X.toExt O →
  (∀ (ctx : Slice U8) (s : mldsa.params.Set) (root x : Slice U8), x.val.length + 256 ≤ Usize.max →
    @plain.check_under X ctx s root x ⦃ r => let c := bytes x.val
      if ¬ label "nilas-root/" <+: bytes ctx.val then r = .Err .Malformed else match termsOf (c.drop 2016) with
      | none => r = .Err .Malformed
      | some (τ, n) => if (c.drop 64).take 1952 = bytes root.val then r = .Err .Malformed
        else if ctx.val.length ≤ 255 ∧ O.verify (setNo s) (bytes root.val)
          (formatted (bytes ctx.val) (c.take (2016 + n))) (c.drop (2016 + n))
        then ∃ k, r = .Ok k ∧ k.signers.val = [] ∧ bytes k.list.val = c.take 64 ∧ bytes k.pk.val = (c.drop 64).take 1952 ∧
          terms k.terms = τ
        else r = .Err .Vouch ⦄) ∧
  ∀ a m (k : certificate.Certified), HoldsAnchor a m →
    let under (unit : String) (r : core.result.Result (alloc.vec.Vec U8) Abort) : Prop :=
      if bytes k.pk.val = bytes a.key.val then r = .Err .Malformed else match _root_.NilasRoot.X509.stringIn (label unit) m
        (serial O (bytes k.list.val ++ bytes k.pk.val ++ (terms k.terms).bytes)) (bytes k.list.val) (bytes k.pk.val)
        (terms k.terms) with
      | some M => ∃ s, r = .Ok s ∧ bytes s.val = M
      | none => r = .Err .Terms
    @x509.flurry_string X a k ⦃ r => under "flurry" r ⦄ ∧ @x509.range_keys_string X a k ⦃ r => under "range-keys" r ⦄

/-- The whole claim of the tie of nilas-root. -/
def Claim : Prop := Frees ∧ ∀ O : Oracles, Starts O ∧ Plain O ∧ (Writes O ∧ Kinds O) ∧ ∀ set P L, Approves O set P L

end Refine.NilasRoot
