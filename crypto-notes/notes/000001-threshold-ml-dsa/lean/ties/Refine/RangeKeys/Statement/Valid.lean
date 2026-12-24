import Refine.RangeKeys.Statement.Claims
import Refine.Nilas.Statement.Coordinator
import Refine.Nilas.Statement.Bodies
/-!
# What the coordinator gives out passes the verifier

A card from the coordinator passes the test of cards, and a signature from it passes FIPS 204's Verify, whatever the parties
reply. Valid and CardPasses speak of the specification, and Outputs of the translated calls.

The claims are one-sided. They do not say that the coordinator ever gives a card or a signature, nor that the key comes from
a dealing. Those on signatures need H to be SHAKE256, since Combine assembles by the hashes of FIPS 204, so they say nothing
in the game of Secure, where H is a random table and the model's verifier judges. Those on cards need Exact, which reads no
table. The standards' functions meet both premises
(StandardsMeet), and the crate's own bodies answer as these do under the premise of Joins, that cSHAKE256 never runs out of
values below q.
-/
noncomputable section
namespace Refine.RangeKeys
open Aeneas Aeneas.Std Result Common Rust range_keys Spec
open Refine.Nilas (terms RealH IsReal)

/-- After a request and any calls of open, a signature from combine passes the test of FIPS 204 that Carded::verify makes. -/
def Valid : Prop := ∀ (O : Oracles) (g : Group) (x : Key) v ctx M t req t' replies seed σ liars,
  RealH O.toOracles → x.pk.length = 1952 → x.request O g v ctx M = .ok (t, req) →
  Relation.ReflTransGen (fun a b => ∃ rs s, b = (x.open O g a rs s).2) t t' →
  x.combine O g t' replies seed = .ok (.signed σ liars) →
  Fips204.verify Fips204.ml65 Fips204.real Refine.Mldsa.used x.pk M σ ctx = some (some true)

/-- A signature that verifies under an identity key has the length of the list's parameter set. -/
def Exact (O : Oracles) (g : Group) : Prop := ∀ k m σ, O.verify g.set k m σ = true → σ.length = g.sigLen
/-- A card passes the test of cards and shows the key and its terms, if the list allows the terms and the key begins with the
seed of the group's matrix. -/
def CardPasses : Prop := ∀ (O : Oracles) (g : Group) (x : Key) vouches c, let τ := x.counted.opened.terms
  g.Ok → Exact O g → x.pk.length = 1952 → x.pk.take 32 = List.ofFn g.a.1 → Expands x.pk → g.Allows τ →
  x.card O g vouches = .ok c → checkCard O g c = .ok (x.pk, τ)

/-- A call of open takes the attempt a to b, whatever it replies. -/
def Opens [X : Ext] (x : coordinator.Key) (grp : shape.Group) (a b : coordinator.Attempt) : Prop :=
  ∃ rs seed r, coordinator.Key.open x grp a rs seed = ok (r, b)
/-- **The same on the code**, for a key under its own group, whose invariant says that it begins with the group's seed.
Card::check takes each card that Key::card gives on allowed terms, and returns the key with these terms. Under a checked card
with this key, Carded::verify takes each signature that Key::combine gives after a request and any calls of open, at each
time within the dates of the card. -/
def Outputs : Prop := ∀ [X : Ext] (O : Oracles) (g : Group) (grp : shape.Group) (x : coordinator.Key), Under X O grp g →
  KeyGood g x → bytes x.counted.opened.group.val = g.mark →
  (∀ (rs : Strings) (c : alloc.vec.Vec U8), Exact O g → g.Allows (terms x.counted.opened.terms) →
    coordinator.Key.card x grp rs = ok (.Ok c) → card.check grp c.deref ⦃ r => ∃ k, r = .Ok k ∧ CardedGood k ∧
      bytes k.pk.val = bytes x.pk.val ∧ terms k.terms = terms x.counted.opened.terms ⦄) ∧
  ∀ v (ctx M : Slice U8) t req u (rs : Strings) seed σ liars (k : card.Carded) (now : U64), RealH O.toOracles →
    M.val.length < 2 ^ 61 → coordinator.Key.request x grp v ctx M = ok (.Ok (t, req)) →
    Relation.ReflTransGen (Opens x grp) t u → coordinator.Key.combine x grp u rs seed = ok (.Ok (.Signed σ liars)) →
    CardedGood k → bytes k.pk.val = bytes x.pk.val → (terms k.terms).notBefore ≤ now.val → now.val ≤ (terms k.terms).notAfter →
    card.Carded.verify k now ctx M σ.deref ⦃ b => b = true ⦄
/-- The functions of the standards meet the two premises on oracles. -/
def StandardsMeet : Prop := ∀ (O : Oracles) (g : Group), IsReal O.toOracles → g.Ok → RealH O.toOracles ∧ Exact O g

/-- **Witness.** The premises of Valid hold at once. The setting has one party, the zero matrix and a published key with a
published signature, so it is no run of the protocol and serves Valid alone. SignsLive in Statement/Signs.lean runs the calls
of Outputs to a card and a signature. Without SHAKE256 as H the claim is false. -/
def ValidMet : Prop :=
  (∃ (O : Oracles) (g : Group) (x : Key) (v : ℕ) (ctx M : Bytes) (t : Attempt g.b) (req : Bytes) (t' : Attempt g.b)
      (replies : List Bytes) (seed σ : Bytes) (liars : List ℕ),
    RealH O.toOracles ∧ x.pk.length = 1952 ∧ x.request O g v ctx M = .ok (t, req) ∧
    Relation.ReflTransGen (fun a b => ∃ rs s, b = (x.open O g a rs s).2) t t' ∧
    x.combine O g t' replies seed = .ok (.signed σ liars)) ∧
  ¬ ∀ (O : Oracles) (g : Group) (x : Key) v ctx M t req t' replies seed σ liars,
    x.pk.length = 1952 → x.request O g v ctx M = .ok (t, req) →
    Relation.ReflTransGen (fun a b => ∃ rs s, b = (x.open O g a rs s).2) t t' →
    x.combine O g t' replies seed = .ok (.signed σ liars) →
    Fips204.verify Fips204.ml65 Fips204.real Refine.Mldsa.used x.pk M σ ctx = some (some true)

end Refine.RangeKeys
