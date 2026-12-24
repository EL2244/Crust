import Refine.RangeKeys.Statement.Claims
/-!
# Identity keys that sign outside the process

Rounds 2 and 9 have a second form, which names the identity key by its public half and leaves the signature to the caller. Each
signed step is its unsigned form and then one signature. So a caller that has the named key sign the given string under the
step's context once, sends what the signed step sends, and drops the state if no signature comes, runs the steps of the game. That a signer outside the process signs these
strings alone under the two contexts is a duty of the caller, and what a read of the process shows is not modelled.
-/
noncomputable section
namespace Refine.RangeKeys
open Aeneas Aeneas.Std Result Common Rust range_keys Classical
open Refine.Nilas (terms)
variable (O : Spec.Oracles) (g : Spec.Group)

namespace Spec
/-- Round 2 up to its signature. The reply holds the keys alone. -/
def Greeted.joinUnsigned (x : Greeted) (pub : Bytes) (sh : Shape) (τ : Terms) (lives seed lasting : Bytes) :
    Except Abort (Joined × Bytes) :=
  let me := x.me
  if x.group ≠ g.mark then .error .List
  else if g.key me ≠ pub then .error .Identity
  else if lives.length ≠ 64 * g.n ∨ ¬ sh.Fits g then .error .Malformed
  else if ¬ g.Allows τ then .error .Terms
  else if cut lives (64 * (me - 1)) 64 ≠ x.life then .error .Life else
    let sid := sessionId O g sh τ lives
    let seeds := g.parties.map fun i => dig O "range-keys/kem" (seed ++ lasting ++ sid ++ le 1 me ++ le 1 i)
    let ek i := O.kemKey seeds[i - 1]!
    let keys := g.parties.flatMap fun i => if i = me then zeros 64 else keyDig O (ek i)
    .ok (⟨x.group, me, sh, τ, sid, lives, x.once, seeds, keys⟩, (g.parties.filter (· ≠ me)).flatMap ek)
/-- The digest that the identity key signs in round 2. -/
def Joined.toSign (x : Joined) : Bytes := joinDig O x.sid x.me x.keys
/-- Round 9 up to its signature. It gives the string to sign. -/
def KeyOpened.vouchUnsigned (x : KeyOpened) (pub ops : Bytes) : Except Abort (Signer × Bytes) := do
  x.session.on g
  if g.key x.session.links.me ≠ pub then .error .Identity else
  let t ← openKey O x.session.sid x.plan.makers x.lots x.digests ops x.plan.sum
  let pk := (PK.of g.a t).encode
  pure (⟨x.session, x.digest, pk, take 64 (O.h pk), vec5 x.share, x.layout, x.nonces, 0⟩, statement g pk x.session.terms)
end Spec
open Spec

/-- The three calls compute these functions, on any bytes in the place of the public key. -/
def UnsignedCalls : Prop := ∀ [X : Ext] (grp : shape.Group), Under X O grp g → ∀ pub req : Slice U8,
  (∀ x sh τ (seed : A64) (lasting : A32), Own g x.group (GreetedGood g x) →
    keygen.Greeted.join_unsigned x grp pub sh τ req seed lasting ⦃ r => Moves id joinedOf (JoinedGood g) r
      ((greetedOf x).joinUnsigned O g (bytes pub.val) (shapeOf sh) (terms τ) (bytes req.val) (bytes seed.val) (bytes lasting.val)) ⦄) ∧
  (∀ x, JoinedGood g x → keygen.Joined.to_sign x ⦃ d => bytes d.val = (joinedOf x).toSign O ⦄) ∧
  ∀ x, Own g x.session.group (OpenedGood g x) → keygen.KeyOpened.vouch_unsigned x grp pub req ⦃ r =>
    Moves id signerOf (SignerGood g) r ((openedOf x).vouchUnsigned O g (bytes pub.val) (bytes req.val)) ⦄
/-- Each signed step is the unsigned one on the key's public half, and then one signature. -/
def ThenSigns : Prop := ∀ (id : Identity) (req rnd : Bytes),
  (∀ (x : Greeted) sh τ seed lasting, x.join O g id sh τ req seed lasting rnd = do
    let y ← x.joinUnsigned O g id.pub sh τ req seed lasting
    let σ ← id.sign O "range-keys/join" (y.1.toSign O) rnd
    pure (y.1, y.2 ++ σ)) ∧
  ∀ x : KeyOpened, x.vouch O g id req rnd = do
    let y ← x.vouchUnsigned O g id.pub req
    let σ ← id.sign O "range-keys/vouch" y.2 rnd
    pure (y.1, σ)
def Unsigned : Prop := ∀ O g, UnsignedCalls O g ∧ ThenSigns O g

end Refine.RangeKeys
