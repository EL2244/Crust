import Graupel.Turns.Crew.Statement.Pass.Corollaries
import Graupel.Turns.Keys.Statement.Graupel
/-! # After key generation: Graupel by turns in form 0, whole and on request

The scheme, the model, the record and the goal are those of Graupel/Turns/Crew/Statement/Pass. The dealer and the change are
Graupel's at threshold f + 1. After the change the shares need not define the opening key, so the record reads the two
ciphertexts under that key, as in Graupel/Statement/Tamper/Release/Game.

The claims reduce the scheme to Graupel at threshold f + 1 after the same stages, so they carry its terms, premises and
limits. The wrapper is that of Graupel/Turns/Crew/Statement/Wrapper with one addition. The adversary may call the oracle
for masks before it names the handle and the keys of the corrupt pairs. The wrapper keeps these calls. If a session needs
no value of an honest pair, a kept call can hold its keys, and the wrapper then masks the opener with the answer that it
gave. For other sessions such a call is a guess at a hidden key, and the term search counts it. As for the dealt key, the
PRF enters four times, collisions of the hash twice, and the term on openers is doubled. After the ideal key generation
eight terms draw from the adversary's sampler (see Stages). The wrapper keeps up to qH calls, forms up to 2 f values of the
PRF for each at the change, and scans the kept list at each read of a string, which is quadratic in qH with no index. With
all advantages at zero, ε = 2 ^ (-130.91), 2 ^ 128 oracle calls and 2 ^ 64 messages, the bound is 2 ^ (-125.56) on
ciphertexts and 2 ^ (-125.53) in the clear (computed).

The parties keep each batch identifier for the life of the key. Not covered: quantum calls, the smaller bound
with no approvers, one ε in the clear, a count at the release of a share of z, random functions in place of the PRF, seeds
from one coin, seeded dealers, handles that differ or come late, keys for approvals that leak, resharing and key files. The
strong and one-more forms are in Keys/Strong. -/
noncomputable section
namespace Graupel.Turns.Keys.FormZero
open Classical Finset Function Common Common.Threshold
open Common (Layer)
open Graupel.Turns.Crew (Sizes Session Mask Approval Private Side xorAll needs barred pairPrf approvalPrf search namedPair directions)
open Graupel.Tamper (Change)
open Graupel.Tamper.Release (Test Opens)
open Graupel.Release (Entry)
variable {E : Evaluator} (F : Crew.Primitives E) (Z : Sizes) (o : Origin) (C : Finset Party) {α β : Type}

/-! ## The game -/
def dealt : Dealt (Crew.scheme F Z) Change where
  dist := Crew.Oracle.dist
  deal := (fun y => (y.1, y.2, ())) <$> (Tamper.dealer F.toPrimitives (Z.f + 1) Z.N).via fun z => call (Sum.inl z)
  secrets f s := { s with secrets := f s.secrets }
  base := id
  change d κ i := d.state F.toPrimitives (Z.f + 1) Z.N C (ringElement κ.ok) i
/-- The record of the last rounds that meet the test. -/
def noting (test : Test E) : Noting (Crew.scheme F Z) Entry := fun κ g => Crew.Pass.meeting F Z (fun _ _ => test κ) g.state
abbrev Forger := Player o (Crew.scheme F Z) Change (Forgery Crew.types)
/-- The chance of a forgery on a message for which no request was approved and met the test on one attempt. -/
def forge (test : Test E) : Forger F Z o → ℝ := (dealt F Z C).chance o C (Crew.model F Z) (noting F Z test) (Crew.Pass.goal F Z)
/-- The same with the response on request. -/
def forgeHeld (test : Test E) := ((dealt F Z C).held (Crew.Held.rule F Z)).chance o C ((Crew.Held.rule F Z).model (Crew.model F Z))
  (Noting.held (Crew.Held.rule F Z) (noting F Z test)) fun l => (Crew.Held.rule F Z).goal (Crew.Pass.goal F Z l)
abbrev relay := Keys.relay (dealt F Z C) o (Crew.Held.rule F Z) (α := Forgery Crew.types)

/-! ## The reductions to the two PRFs -/
def toPairPrf := let L := Crew.toPairPrf F Z C (barred F Z)
  (dealt F Z C).playing o C L.ν (fun z => call (Sum.inr z)) () L.host (noting F Z Opens)
    (fun f l g => (fun b => decide b) <$> (Crew.Pass.goal F Z l f g.1).via fun z => call (Sum.inr z)) false
def toApprovalPrf := let L := Crew.toApprovalPrf F Z C (barred F Z)
  (dealt F Z C).playing o C L.ν (fun z => call (Sum.inr (Sum.inl z))) () L.host (noting F Z Opens)
    (fun f l g => (fun b => decide b) <$> (Crew.Pass.goal F Z l f g.1).via fun z => call (Sum.inr (Sum.inl z))) false
def advPrfs (A : Forger F Z o) : ℝ :=
  advantage (pairPrf F) ((toPairPrf F Z o C).run A ()) + advantage (approvalPrf F) ((toApprovalPrf F Z o C).run A ())

/-! ## The wrapper -/
/-- The two keys of a session's masks, formed from the keys in the record p alone. -/
def ownKeys (p : Secrets) (x : Session) : Key × Key :=
  (xorAll fun j => if j ∈ x.crew.erase p.id then some (F.prf (p.keys j) (.gate (min p.id j) (max p.id j) x.view p.id)) else none,
    xorAll fun j => if j ∈ x.signers \ x.crew then
      let y : Approval := ⟨⟨min p.id j, max p.id j, p.handle, p.id⟩, x.rid, x.signers, x.μ⟩
      some (F.approve (F.approvalKey (p.keys j) y.toDirection) y) else none)
/-- The call names a session of an honest member that needs no value of an honest pair, and it holds the keys. -/
def Hits (state : Party → State E) (q : Mask) : Prop := let p := (state q.session.party).secrets
  q.session.party ∉ C ∧ needs C p.handle q.session = ∅ ∧ q.keys = ownKeys F p q.session
/-- The string of a session and an attempt is read at the point of a call in l that names them, if there is one. -/
def moved {Q : Type} {R : Q → Type} (read : (z : Private) → Prog Q R z.Ans) (l : List Mask) : (z : Private) → Prog Q R z.Ans
  | .own x a => (l.find? fun q => q.session = x ∧ q.attempt = a).elim (read (.own x a)) fun q => read (.base q)
  | z => read z
/-- The wrapper's code, with any last step. Its state also says whether the change was made, and it lists calls of the
oracle for masks. Before the change such a call is answered at its own point and listed. -/
def listing (last : α → Config (Crew.scheme F Z) × Side E → Crew.Below F Z β) : Quantum.Code (Given E) (Crew.Moves F Z) α
    (Given E) (Two (Moves F.toPrimitives (Z.f + 1) Z.N) Crew.Private.Ans) β :=
  let W := Crew.toGraupel F Z C
  { σ := (Config (Crew.scheme F Z) × Side E) × Bool × List Mask
    first y := (fun r => (r.1, r.2, false, [])) <$> W.first y
    host := fun
      | .oracle (.inr q), (g, false, l) => (·, g, false, q :: l) <$> Crew.read (.base q)
      | x, (g, b, l) => (fun r => (r.1, r.2, b, l)) <$>
        (W.host x g).via fun | .inl y => call (Sum.inl y) | .inr z => moved Crew.read l z
    last a s := last a s.1 }
/-- The layer. At the change it changes the table, the handle and the keys of its copies, which hold no share. It keeps the
listed calls that hit, and marks their strings as read. -/
def wrapping (last : α → Config (Crew.scheme F Z) × Side E → Crew.Below F Z β) : Layer (Given E) (Reply o (Crew.Moves F Z) Change) α
    (Given E) (Reply o (Moves F.toPrimitives (Z.f + 1) Z.N) Change) β :=
  let c := through (RG' := Two (Reply o (Moves F.toPrimitives (Z.f + 1) Z.N) Change) Crew.Private.Ans)
    (listing F Z C last) Move.isOracle (dealt F Z C).refusal
    (fun | .inl x => call (Sum.inl (Sum.inl (Sum.inl x))) | .inr z => call (Sum.inr z)) (fun c => call (Sum.inl (Sum.inr c)))
    (fun d => call (Sum.inl (Sum.inl (Sum.inr d)))) (fun b s => (((dealt F Z C).filled b s.1.1, s.1.2), s.2)) fun (d : Change) s =>
      let g : Config (Crew.scheme F Z) := ⟨{ s.1.1.log with pub := d.table s.1.1.log.pub }, fun i =>
        { d with whole := false, shares := 0 }.state F.toPrimitives (Z.f + 1) Z.N C 0 i (s.1.1.state i), ()⟩
      let l := s.2.2.filter fun q => decide (Hits F C g.state q)
      ((g, { s.1.2 with touched := l.map fun q => (q.session, q.attempt) }), true, l)
  ⟨c.σ, Private, Crew.Private.Ans, Crew.Private.dist, c.first, c.host, c.last⟩
/-- The adversary against Graupel at threshold f + 1, with the last step of Crew.toGraupel. -/
def wrapped (A : Forger F Z o) : Keys.Forger F.toPrimitives (Z.f + 1) Z.N o :=
  (wrapping F Z o C (Crew.toGraupel F Z C).last).run A
/-- Graupel's game with stages and with random functions in place of the PRF under keys that no corrupt party holds. It
returns the caller's output. -/
def random := let L := Crew.random F Z C (Option (HashInput E × HashInput E))
  (graupel F.toPrimitives (Z.f + 1) Z.N C).playing o C L.ν (fun z => call (Sum.inr (Sum.inl z))) [] L.host
    (Tamper.Release.entries F.toPrimitives (Z.f + 1) Z.N Opens) (fun (a : Option (HashInput E × HashInput E)) _ _ => pure a) none
/-- The chance that the wrapper's list holds a collision of the hash, in that game. -/
def advCollision (A : Forger F Z o) : ℝ := collision F.toPrimitives ((random F Z o C).run ((wrapping F Z o C fun _ g =>
  pure ((g.2.hashed ×ˢ g.2.hashed).find? fun x => x.1 ≠ x.2 ∧ F.hash x.1 = F.hash x.2)).run A) ())
/-- The reduction of Graupel's game with stages to the PRF. -/
def toPrf := let G := F.toPrimitives; let t := Z.f + 1; let L := Graupel.toPrf G t Z.N .opened C
  (graupel G t Z.N C).playing o C L.ν (fun z => call (Sum.inr z)) () L.host (Tamper.Release.entries G t Z.N Opens)
    (fun f l g => (fun b => decide b) <$> (Release.goal G t Z.N l f g.1).via fun z => call (Sum.inr z)) false
/-- The terms that the step to Graupel adds. -/
def added (A : Forger F Z o) (qH M : ℕ) : ℝ := advPrfs F Z o C A + advCollision F Z o C A + search qH M +
  advantage (prf F.toPrimitives) ((toPrf F Z o C).run (wrapped F Z o C A) ())

/-! ## The claims -/
/-- Each forger at a pass gives a forger of Graupel at a true release, with 2 ^ 15 more oracle calls for each message. -/
def FromGraupel : Prop := ∀ (E : Evaluator) (F : Crew.Primitives E) (Z : Sizes) (o : Origin) (C : Finset Party) (A : Forger F Z o)
  (qH M : ℕ), Bounded o A qH M → let B := wrapped F Z o C A
  Bounded o B (qH + 2 ^ 15 * (M + 1)) M ∧
  forge F Z o C Opens A ≤ added F Z o C A qH M + Keys.forge F.toPrimitives (Z.f + 1) Z.N o C Opens B
/-- The relay forges in the whole form with the chance of A, with no more oracle calls or messages. -/
def Relays : Prop := ∀ (E : Evaluator) (F : Crew.Primitives E) Z o C A,
  (∀ test, forgeHeld F Z o C test A = forge F Z o C test ((relay F Z o C).run A)) ∧
  ∀ qH M, BoundedHeld o _ A qH M → Bounded o ((relay F Z o C).run A) qH M
/-- The bound for A, with Graupel's terms read at the wrapped adversary, x at the reduction to the generator and y at the
key-only forger. -/
def limit (x : Generator.Blocks.Teller → ℝ) (y : Ladder.KeyOnly .rom → ℝ) (ε : ℝ) (A : Forger F Z o) (qH M : ℕ) : ℝ :=
  let G := F.toPrimitives; let t := Z.f + 1; let B := earlier G t Z.N o (wrapped F Z o C A)
  Graupel.bound (calls (qH + 2 ^ 15 * (M + 1)) M) ε (added F Z o C A qH M + outer G t Z.N C o B) (machinery G t Z.N C x o B)
    (core G t Z.N C y o B)
/-- Unforgeability at each count, whole and on request. -/
def Unforgeable : Prop := ∀ (o : Origin) (c : Count), ∀ x ∈ generatorTerms, ∀ y ∈ classicalTerms,
  ∀ (E : Evaluator) (F : Crew.Primitives E) (Z : Sizes) (C : Finset Party) (ε : ℝ) (qH M : ℕ),
  Z.f + 1 ≤ Z.T → Z.T ≤ Z.N → Z.N ≤ 128 → #C ≤ Z.f → 0 ≤ ε → o.Correct E ε →
  (∀ A, Bounded o A qH M → forge F Z o C c.test A ≤ limit F Z o C x y (c.error ε) A qH M) ∧
  ∀ A, BoundedHeld o _ A qH M → forgeHeld F Z o C c.test A ≤ limit F Z o C x y (c.error ε) ((relay F Z o C).run A) qH M
/-- The calls of the three reductions to a PRF, with the counts of Crew.Costs, Crew.Directions and Release.Costs. The counts of Graupel's solvers are those
of the two earlier games, read at the wrapped adversary within the calls that FromGraupel and Agrees give. -/
def Costs : Prop := ∀ (E : Evaluator) (F : Crew.Primitives E) (Z : Sizes) (o : Origin) (C : Finset Party) (A : Forger F Z o)
  (qH M : ℕ), Bounded o A qH M →
  let pairs := (toPairPrf F Z o C).run A (); let approvals := (toApprovalPrf F Z o C).run A ()
  Asks pairs (2 ^ 14 * M) ∧ Law.Calls (fun c => ¬ (c.1.1 ≤ c.1.2 ∧ c.1 = namedPair c.2)) pairs 0 ∧ Asks approvals (2 ^ 7 * M) ∧
    Law.Calls (fun x => ¬ (x.lo ≤ x.hi ∧ (x.receiver = x.lo ∨ x.receiver = x.hi))) approvals 0 ∧
    Leaves (#· ≤ 16256) (directions approvals) ∧
  Asks ((toPrf F Z o C).run (wrapped F Z o C A) ()) (2 ^ 14 * (M + 2))
end Graupel.Turns.Keys.FormZero
