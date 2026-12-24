import Graupel.Witness.Resharing.Spec
/-! # Graupel across resharing: the test of the tags on a dealing

A variant of the scheme drops the test of these tags in step 4. There an honest new party stores a share beside one
corrupt new party, while the honest signers of the dealer's committee have taken no step. Against the real steps the same
coordinator, which draws its tags at random, wins by a blind guess alone. This shows that a tag is tested, and not that it
is secret. If all old signers of a request are corrupt, they form the tags, and an honest new party stores with no honest
dealing. Four further claims read single steps: who forms and sends these tags, and who goes on after them. In them an
old signer is a number below 128, and a new party any other. A tag names the run alone, and not the points. -/
noncomputable section
namespace Graupel.Reshare.Control
open Classical Finset Function Common Common.Threshold
variable {E : Evaluator} {L : Line} {kem : Kem} {CT : Type}

/-- Step 4 with no test of tags. -/
def untested (c : Core E L) (r : ℕ) (o : Role L) (rid : Digest) (x : ByParty Point) : Steps E L CT (Reply CT × Core E L) :=
  let near := o.me.party ∈ low (L.t o.q.new)
  if 128 ≤ o.me.val ∧ On (fun j => j ∈ o.q.signers ∧ ¬ near) x then do
    let s ← whenever (· ∈ o.q.signers) fun j => keys (.point r o.me (oldNo j) rid (¬ near))
    let b ← keys (.draw o.me o.fresh .bytes rid)
    pure (.bytes b, c.put r (.added o rid (∑ j ∈ o.q.signers, if near then (s j).getD 0 else (x j).getD 0 - (s j).getD 0) b))
  else pure (.dropped, c.put r .idle)
/-- The step of a machine that tests the tags on a dealing only if tested holds. -/
def trusting (tested : Bool) (c : Core E L) (r : ℕ) (x : Command (types L kem.EK) ⊕ Input ⊕ Msg kem.CT) :
    Steps E L kem.CT ((Output ⊕ Reply kem.CT) × Core E L) :=
  if tested then c.step r x else match c.runs r, x with
    | .joined o rid, .inr (.inr (.points p _)) => Prod.map .inr id <$> untested c r o rid p
    | _, _ => c.step r x
section
variable (F : Prims E L kem.CT) (tested : Bool)
/-- The scheme with this step. -/
def cutting : Scheme (types L kem.EK) Oracles Oracles.Ans := { scheme F with
  step _ r x _ m := onOracles <| (fun y => ((y.1.1, notes m.1.table.pk y.1.1), y.1.2, y.2, m.2.2)) <$>
    (trusting tested m.1 r x).serve (answer F m.2.2 m.1.seat.2) m.2.1 }
/-- Static corruption, with no caps. -/
def unlimited : Model (cutting F tested) := { tolerates c B := #B < c.T }
/-- Gives the input to party 0 of committee r, in run 0. -/
def toFirst (r : L.Place) (x : Command (types L kem.EK) ⊕ Input ⊕ Msg kem.CT) :
    Prog (Move (cutting F tested)) Move.Reply (Said kem.CT) :=
  Option.map (·.1) <$> call (Move.step (S := cutting F tested) (r, 0) 0 x)
/-- Rounds 4 to 7 toward party 0 in the run rid. Each tag on the dealing is the value guess, and key is the key of the
pair of new parties. The list for party 1 is twice that of party 0, so that the values at 0 are 0. -/
def hurried (q : Request L) (rid : Digest) (key guess : Key) : Prog (Move (cutting F tested)) Move.Reply Unit := do
  let b ← toFirst F tested q.new (.inr (.inr (.points (fun _ => none) fun k => if q.Old k then some guess else none)))
  let x (i : Party) := if i = 0 then bytesIn b else if i = 1 then some 0 else none
  let _ ← toFirst F tested q.new (.inr (.inr (.bytes x)))
  let tag := F.prf key (.tag ⟨rid, newNo 0, newNo 1, .weights, newNo 1, F.hash (.inr (.view rid x))⟩)
  let v ← toFirst F tested q.new (.inr (.inr (.tags fun k => if k = newNo 1 then some tag else none)))
  let _ ← toFirst F tested q.new (.inr (.inr (.lists fun i =>
    if i = 0 then listIn v else if i = 1 then (listIn v).map fun w => (2 : ZQ) • w else none)))
/-- A coordinator that talks to party 0 of a new committee 2 of 2 alone, and holds party 1. It makes up the nonces and
capsules of all others, forms the key of the pair from the ML-KEM key of party 1, and draws the value for the tags on the
dealing. -/
def hasty (S : Finset Party) (r : L.Place) : Threshold.Adversary (cutting F tested) Unit := fun y => do
  let q := request F y.1.1 S r; let me := newNo 0; let mate := newNo 1
  let tid := F.hash (.inr (q.task fun p => F.hash (.inr (roster y.1.2 p))))
  let own := kem.encaps (y.1.2 (r, 0)) 0
  let a ← toFirst F tested r (.inl (.reshare ⟨y.1.1.pk, committee 0⟩ (committee r) (.inr (S, q.handle))))
  let u (k : Number) := if k = me then nonceIn a else if q.Old k ∨ q.New k then some 0 else none
  let _ ← toFirst F tested r (.inr (.inr (.greetings u fun k => if q.Keyed me k then some own.1 else none)))
  let key := ((capsulesIn a mate).bind fun c => (y.2 (r, 1)).map fun m =>
    xor (F.prf (kem.decaps (Ring.dk m.2.1) c) (.pair me mate tid c own.1)) (F.prf own.2 (.pair mate me tid c own.1))).getD 0
  hurried F tested q (F.hash (.inr (.run tid u))) key (← sample (unif Key))
/-- Party 0 of committee r noted the key and holds a share, and no other machine took a step. -/
def alone (r : L.Place) : Goal (cutting F tested) Unit := fun _ g => pure (g.log.Noted (r, 0) 0 (.key g.log.pub.1.pk) ∧
  (Core.held (g.state (r, 0)).1).isSome ∧ ∀ s run x o n, .step s run x o n ∈ g.log.events → s = (r, 0))
end
/-- With the test the variant is the scheme. Without it the coordinator wins for sure, and with it only if its uniform
string equals a tag, for each hash and PRF. The claim does not speak of other adversaries. -/
def Early : Prop := ∀ (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT) (S : Finset Party) (r : L.Place),
  Fits {(r, (1 : Party))} → Opened kem → 0 < r → L.t r = 2 → L.n r = 2 → L.t 0 ≤ #S → (∀ j ∈ S, j.val < L.n 0) →
  cutting F true = scheme F ∧
  let chance (tested : Bool) := (unlimited F tested).adv (.random Oracles.dist) {(r, 1)} (alone F tested r) (hasty F tested S r)
  chance false = 1 ∧ chance true ≤ 1 / 2 ^ 256
/-- The premises of this claim can be met. -/
def EarlyMet : Prop := ∃ (L : Line) (kem : Kem) (S : Finset Party) (r : L.Place),
  Fits {(r, (1 : Party))} ∧ Opened kem ∧ 0 < r ∧ L.t r = 2 ∧ L.n r = 2 ∧ L.t 0 ≤ #S ∧ ∀ j ∈ S, j.val < L.n 0

/-- One statement for each step of a run of resharing at party i on its key store ρ: the result meets P for sure. due o
rid name k is the tag of this name on the run that the store expects from the participant k. -/
def EachStep (P : ∀ {L : Line} {CT : Type}, Stage L → Msg CT → Reply CT →
    (Role L → Digest → TagName → Number → Key) → Prop) : Prop :=
  ∀ (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT) ek (i : Party) (ρ : Ring kem) (c : Core E L) (r : ℕ) x,
    (Env.random Oracles.dist).Pr ((fun y => P (c.runs r) x y.1.1 fun o rid name k =>
      (ρ.answer F ek i (.tag (o.ref r k) (o.tagIn rid name rid k k))).1) <$> (advance c r x).serve (answer F ek i) ρ) = 1
/-- Points and the tags on a dealing come from an old signer alone, once all others have tagged the run. -/
def Gated : Prop := EachStep fun stage x reply due => ∀ p d, reply = .points p d → ∃ o rid t, stage = .joined o rid ∧
  x = .tags t ∧ o.me.val < 128 ∧ ∀ k, o.q.Old k ∨ o.q.New k → k ≠ o.me → t k = some (due o rid .joined k)
/-- The bytes of step 4 come from a new party alone, once it has the tag on the dealing of each old signer. -/
def Tested : Prop := EachStep fun stage x reply due => ∀ b, reply = .bytes b → ∃ o rid p t, stage = .joined o rid ∧
  x = .points p t ∧ 128 ≤ o.me.val ∧ ∀ k, o.q.Old k → t k = some (due o rid .dealt k)
/-- On tags, a run after round 2 replies that it is dropped, or with points and its own tags to each new party. -/
def Closed : Prop := ∀ (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT) ek (i : Party) (ρ : Ring kem) (c : Core E L)
  (r : ℕ) o rid t, c.runs r = .joined o rid → (Env.random Oracles.dist).Pr ((fun y => y.1.1 = .dropped ∨ ∃ p, y.1.1 = .points p
    fun k => if o.q.New k ∧ k ≠ o.me then some (ρ.answer F ek i (.tag (o.ref r k) (o.tagIn rid .dealt rid k o.me))).1 else none) <$>
    (advance c r (.tags t)).serve (answer F ek i) ρ) = 1
/-- The call asks the store for a tag on a dealing. -/
def dealing : Ask E L CT → Bool | .key (.tag _ ⟨_, _, _, .dealt, _, _⟩) => true | _ => false
/-- No step forms a tag on a dealing but step 3 of an old signer. -/
def Sole : Prop := ∀ (E : Evaluator) (L : Line) (CT EK : Type) (c : Core E L) (r : ℕ) (x : Command (types L EK) ⊕ Input ⊕ Msg CT),
  Law.Calls dealing (c.step r x) 0 ∨ ∃ o rid t, c.runs r = .joined o rid ∧ x = .inr (.inr (.tags t)) ∧ o.me.val < 128
end Graupel.Reshare.Control
