import Sylvanite.Spec.Tokens.Directory
import Sylvanite.Spec.Tokens.Sha256
import Sylvanite.Spec.Tokens.Text
import Sylvanite.Spec.Code.Hashing
import Sylvanite.Spec.Code.Tokens.View
import Sylvanite.Gen.Tokens.Serve
import Sylvanite.Gen.Tokens.Desk
/-! What the games on tokens need of single functions of code/tokens (SPEC 11): the challenges of an origin, the tokens that it
passes on and admits, the lists that a client accepts, and that the mirror, the tests of settings and the issuer's plan return. -/
open Aeneas Aeneas.Std Result sylvanite_tokens
namespace Sylvanite.Impl.Tok
open Sylvanite.Tok

/-- When the challenge of `back` periods ago ends: two periods after the start of its period, and never if the period is 0. -/
def challengeEnd (o : origin.Origin) (now back : ℕ) : ℕ :=
  if o.period.val = 0 then 2 ^ 64 - 1 else min ((now / o.period.val - back + 2) * o.period.val) (2 ^ 64 - 1)

/-- That challenge. Its redemption context is empty if the period is 0, and otherwise its end and 24 bytes of a MAC of its end. -/
def challengeOf (O : Bytes → Block) (o : origin.Origin) (now back : ℕ) : Challenge :=
  let t := be 8 (challengeEnd o now back)
  ⟨o.kind.value.val, bytesV o.issuer.val,
    if o.period.val = 0 then [] else t ++ (macWith O (bytesV o.secret.val) (2 :: t)).take 24, bytesV o.origin_info.val⟩

/-- `origin::challenge_at` computes these challenges and ends. An origin offers the challenge of this period, and neither
`origin::offer` nor `auth::write_offer` panics. -/
def Challenges : Prop :=
  ∀ O (_ : Hashing O) o (now : U64),
    (∀ back : U64, ∃ c t, origin.challenge_at o now back = ok (c, t) ∧
      challengeV c = challengeOf O o now.val back.val ∧ t.val = challengeEnd o now.val back.val) ∧
    (origin.origin_ok o = ok true → ∃ r, origin.offer o now = ok r ∧
      ∀ x, r = .Ok x → challengeV x.challenge = challengeOf O o now.val 0 ∧ ∃ y, auth.write_offer x = ok y)

/-- The token has the origin's type and listed extensions (none without tags), names key `i`, which has that type and is valid
now, and answers the challenge of this period or the last; `till` is when the key or the challenge ends. -/
def Takes (O : Bytes → Block) (o : origin.Origin) (c : auth.Credential) (now : U64) (i till : ℕ) : Prop :=
  c.token.kind = o.kind.value ∧ (if o.kind.tagged then c.extensions ∈ o.extensions.val else c.extensions.val = []) ∧
    ∃ e ∈ o.keys.val[i]?, e.kind = o.kind.value ∧ Keys.ValidAt e now.val ∧ sha256 (bytesV e.key.val) = bytesV c.token.key_id.val ∧
      ∃ back ≤ 1, sha256 (challengeOf O o now.val back).enc = bytesV c.token.digest.val ∧ till = min (challengeEnd o now.val back) e.not_after.val

/-- `origin::check` returns and passes exactly such tokens on. It passes on the token's own extensions, input, authenticator and
nonce, and sets `expires`, the time until which the store is asked to keep the nonce, to `till`. -/
def InForce : Prop :=
  ∀ O (_ : Hashing O) o c now, origin.origin_ok o = ok true → ∃ r, origin.check o c now = ok r ∧
    (∀ x, r = .Ok x → Takes O o c now x.key.val x.expires.val ∧ x.info = c.extensions ∧
      bytesV x.input.val = (tokenV c.token).input ∧ x.auth = c.token.auth ∧ x.nonce = c.token.nonce) ∧
    ∀ i till, Takes O o c now i till → ∃ x, r = .Ok x

/-- `serve::admit`, after which only the nonce remains to be recorded, admits a field exactly if `origin::check` passes the
credential in it on and the OPRF, under the key named, confirms what was passed on. A field that a client writes is read as
its token and extensions. -/
def Admission : Prop :=
  (∀ {T K St Sk E} (I : sylvanite_core.scheme.Scheme T K St Sk E) [sylvanite_core.Hasher] o keys field now x,
    serve.admit I o keys field now = ok (.Ok x) ↔ ∃ c, auth.read_credential field = ok (.Ok c) ∧ origin.check o c now = ok (.Ok x) ∧
      ∃ k ∈ keys.val[x.key.val]?, I.verify k x.input.deref x.info.deref x.auth.to_slice = ok true) ∧
  ∀ (field : Slice U8) t ext, t.WF → (kind t.kind).isSome → ExtOk t.kind ext → bytesV field.val = headerOf t ext →
    ∃ c, auth.read_credential field = ok (.Ok c) ∧ tokenV c.token = t ∧ bytesV c.extensions.val = ext

/-- The client's test of a list returns. It accepts exactly a date that is at most a window old, followed by a directory that
`directory::shipped` accepts, and such a directory keeps the rules. -/
def Listed : Prop :=
  ∀ c text now, ∃ r, machine.list c text now = ok r ∧ ∀ d,
    (r = .Ok d ↔ ∃ date : U64, ∃ rest : Slice U8, bytesV text.val = be 8 date.val ++ bytesV rest.val ∧
      now.val ≤ date.val + c.window.val ∧ json.read_directory rest = ok (.Ok d.listed) ∧
      directory.shipped d.listed c.window = ok (.Ok d)) ∧
    (r = .Ok d → Keys.Rules c.window.val (· ∈ d.listed.keys.val))

/-- A mirror returns on every version. -/
def MirrorReturns : Prop :=
  (∀ d now w, ∃ r, mirror.first d now w = ok r) ∧ ∀ m d now w, ∃ r, mirror.next m d now w = ok r

/-- The tests of settings and of the media type return, and so do the plans that the games read, so that no game takes a panic
for a refusal. -/
def TestsReturn : Prop :=
  (∀ c, (∃ r, accept.config_ok c = ok r) ∧ ∃ r, desk.roomy c = ok r) ∧ (∀ media, ∃ r, issuer.limit media = ok r) ∧
  (∀ keys, ∃ b, issuer.keys_ok keys = ok b ∧ (b = true → ∀ al form body now, ∃ r, issuer.plan keys al form body now = ok r)) ∧
  ∀ O (_ : Hashing O) o, ∃ r, origin.origin_ok o = ok r

end Sylvanite.Impl.Tok
