import Refine.MoulinUnaided.Statement.Played
/-! # The tests and pads that the sessions on bytes keep

The code computes the sessions of this folder's specification, and the games leave pads, tags, checks and the order of rounds to the model. These
claims say which of them the specification itself keeps. Each is on one call, and the claims on phases join the calls. No claim
takes a bound to the sessions on bytes. -/
noncomputable section
namespace Refine.MoulinUnaided.Wire
open Common _root_.Moulin _root_.MoulinUnaided Classical

/-- **A reply is taken only with its tags, and it moves the digest.** The reply has the round's form, each echo to the party carries the tag of each
other sender under the digest so far, and each listed entry of its own is the one that it sent. Once sid is fixed, the new digest hashes the
old one and all common bytes, in a resharing those for S alone through a hash. -/
def Hears : Prop := ∀ O (ch : Chan) (r : Round) y l ch', ch.receive O r y = .ok (l, ch') → land r.fields ch.parties ch.place y = some l ∧
  (∀ i f title, r.fields[i]? = some f → f.route = .echo title → ch.place ∈ ch.parties.places f.dst →
    l.own.getD i [] = (ch.parties.others f.src ch.place).flatMap fun k => ch.tag O title k ch.place (l.entry i k)) ∧
  (∀ i f, r.fields[i]? = some f → f.Lists → ch.place ∈ ch.parties.places f.src → f.ReadBy ch.parties ch.place → l.entry i ch.place = r.data.getD i []) ∧
  (ch.task = none → ch' = { ch with dg := O.digest "view" (ch.dg :: if l.parties.reshare then
    [l.toward false, l.rest.getD (O.digest "rest" [l.toward true])] else [l.common.flatten]) })
/-- Each signer's opening meets its commitment, and the opened shares sum to 0. -/
def Checked (O : Calls) (k : Checking) (sid : Bytes) (commits opens : Landed) : Prop :=
  ∃ xs : List F, (opens.parties.places .signers).map (k.share O sid commits opens) = xs.map some ∧ xs.sum = 0
variable {ε ω : Type} (O : Calls) (E : Engine ε ω) (p : Prep ε) (sid : Bytes) (l : Landed)
/-- The engine's test passes on the reply l. -/
def EngineTested : Prop := ∃ e ∈ p.engine, E.check e l 0 = .ok ()
/-- What a signer's step to a phase of a batch needs of the phase before and of the reply. -/
def BatchPhase.From (old : BatchPhase ω) : BatchPhase ω → Prop
  | .final r .. => r = 0 ∨ (∃ x w, old = .final (r - 1) x w) ∧ (r = 4 → EngineTested E p l)
  | .load _ => ∃ x w, old = .final 4 x w
  | .commit k _ => (∃ x, old = .load x) ∧ k.rnd ≠ none
  | .open k c b => old = .commit k b ∧ c = l
  | _ => True
/-- The same for a key session. -/
def KeyPhase.From (old : KeyPhase ω) : KeyPhase ω → Prop
  | .final r .. => r = 0 ∨ (∃ x w, old = .final (r - 1) x w) ∧ (r = 4 → EngineTested E p l)
  | .convert _ => ∃ x w, old = .final 4 x w
  | .seed x _ => old = .convert x
  | .seedCommit x u _ k => old = .seed x u ∧ k.rnd ≠ none
  | .seedOpen x u sd k c => old = .seedCommit x u sd k ∧ c = l
  | .claims x u sd => ∃ k c, old = .seedOpen x u sd k c ∧ (k.rnd ≠ none → Checked O k sid c l)
  | .claimsCommit x u sd _ k => old = .claims x u sd ∧ k.rnd ≠ none
  | .claimsOpen x u sd y k c => old = .claimsCommit x u sd y k ∧ c = l
  | .handed | .stored .. => old matches .handed | .stored .. ∨
      ∃ x u sd y k c, old = .claimsOpen x u sd y k c ∧ (k.rnd ≠ none → Checked O k sid c l)
  | _ => True
/-- **A signer goes on only after the tests that come before.** Each phase after the program comes from the phase before it. The last round of the
final check needs the engine's test. Each check holds an opening and the commitments of the round before, and the end of a batch and the steps after
the two checks of a key session need Checked. -/
def Stops : Prop := ∀ (ε ω : Type) O expand K (E : Engine ε ω) R run (ch : Chan) (l : Landed), ch.party →
  (∀ s r, (batching O E run).step ch s l = .ok r → (∃ x, r.1 = .round x ∧ s.phase.From E s.prep l r.2.2.phase) ∨
    r.1 = .done ∧ ∃ k c b, s.phase = .open k c b ∧ (k.rnd ≠ none → Checked O k ch.sid c l)) ∧
  ∀ s r, (making O expand K E R).step ch s l = .ok r → s.phase.From O E s.prep ch.sid l r.2.2.phase
/-- The round whose reply a request awaits. -/
def Flight.round : Flight → ℕ | .w _ => 1 | .v _ => 2 | .check _ => 3 | .z _ => 4 | .over _ => 5
/-- **A signer sends each round of a request once.** A call ends the session or moves it one round on. A refusal ends it, and so does round 4. -/
def InOrder : Prop := ∀ O H b (p : Party Request) y, p.ch.party → let r := Party.round O (signing O H b) (some p) y
  (∀ p' ∈ r.2, p'.ch.party ∧ p'.state.flight.round = p.state.flight.round + 1 ∧ p'.state.flight.round ≤ 3 ∧ r.1.isOk) ∧
  (∀ m, r.1 = .ok (.last m) → p.state.flight.round = 3 ∧ r.2 = none) ∧ ∀ y', (Party.round O (signing O H b) none y').1 = .error .OutOfTurn
/-- **The four messages of a request on one attempt** carry the values that the scheme's party hands to the board, each under the pad for its round
and the digest. The digest binds the listed attempts and the message from round 1 on, and the pick from round 2 on. -/
def PlaysRequest : Prop := ∀ O g i n (m : Machine) sid (b : Loaded) a ypub msg (B : Batch) (ch : Chan) (l : Landed), m.loaded sid = some b →
  let H := fun y => g (.hash y); let A := g (.expandA b.hold.key.1); let first := b.task.first i
  let t : Item := ⟨b.dw a, ypub, (m.got sid false).attempt first b.task.size A a⟩
  let run c L := acts g (m.online i n sid a msg c L); let step x := (signing O H B).step ch ⟨msg, x⟩ l; let sums := l.values P 0
  let Under (ch : Chan) (ι : ℕ) (v : List Fp) (r : Round) := r.data = [packMod (ch.pad O "online" [le 1 ι, ch.dg] v)]
  B.fixed = ⟨true, first, b.task.size, ⟨b.hold.key.1, A, b.hold.key.2⟩, b.D.1, b.task.weight Fq i • m.sq b.old + (m.got sid false).pads.2⟩ →
  B.ch.sid = ch.sid → B.ch.place = ch.place → B.ch.party = ch.party → ch.party →
  (∀ y k, rising y = some [k] → B.left.getD k none = some t → ∃ p v z, run none [] = [.follow b.run, .send p v] ∧ (B.spend O y msg).1 = .ok z ∧
    z.ch = { B.ch with dg := O.digest "sign" [B.ch.dg, y, msg], task := none, next := 1 } ∧ z.state = ⟨msg, .w [t]⟩ ∧ Under z.ch 1 (List.ofFn (v .W)) z.waiting) ∧
  (let W' := chunk 768 sums 0; (run none [.W W'] = [] ∧ (·.1) <$> step (.w [t]) = .ok .done) ∨ ∃ p v r ch', ∃ c : Moulin.Pick,
    run none [.W W'] = [.send p v] ∧ step (.w [t]) = .ok (.round r, ch', ⟨msg, .v [⟨t, W', c⟩]⟩) ∧
    ch' = { ch with dg := O.digest "pick" [ch.dg, le 2 c.offset ++ c.ct] } ∧ B.fixed.shareV H msg t W' = some (c, v .v) ∧ Under ch' 2 [v .v] r) ∧
  ∀ c W', (∃ p v r, run (some c) [.v (sums.getD 0 0), .W W'] = [.send p v] ∧ step (.v [⟨t, W', c⟩]) = .ok (.round r, ch, ⟨msg, .check [⟨t, W', c⟩]⟩) ∧
      Under ch 3 (List.ofFn (coords (v .masked))) r) ∧
    ∀ v', ∃ p v r, run (some c) [.sum (coords.symm (chunk 3 sums 0)), .v v', .W W'] = [.send p v] ∧
      (·.1) <$> step (.check [⟨t, W', c⟩]) = .ok (.last r) ∧ Under ch 4 (List.ofFn (v .z)) r
end Refine.MoulinUnaided.Wire
