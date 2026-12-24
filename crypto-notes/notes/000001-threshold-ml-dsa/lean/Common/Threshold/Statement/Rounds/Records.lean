import Common.Threshold.Statement.Rounds.Controls
import Common.Threshold.Statement.Sessions
/-! # Each clause of the goals in rounds decides some record: statements

The first claims are facts on written logs and records of the toy of `Statement/Sessions`, at two of three. Each names records that differ in one
point and have different verdicts, or a record that a narrower goal would miss. No run that reaches them is built. The last claims
read the moves that the cheaters keep and the acts that the coordinator lacks. -/
noncomputable section
namespace Common.Threshold.Rounds.Records
open Classical Finset Function Common Sessions

abbrev plain : Model parrot := .adaptive fun c => c.T - 1
/-- A coordinator whose runs are 0 to 9 and that takes each task. The goals read its terms alone. -/
def terms (authentic : Prop := True) (remembers excuses : Prop := False) : Coordinator parrot :=
  { Mem := Unit, fresh := (), lead _ _ _ _ := pure ({}, ()), link := (· / 10), makes _ _ := True, moves _ _ := True, adopts := True
    authentic, remembers, excuses _ _ _ _ := excuses }
/-- The goal is won, or not won, on the records and the events, newest first. -/
def Won (win : ℕ → Goal parrot (List (Record parrot))) (l) (w : List (Event parrot)) := Leaves id (win 0 l ⟨⟨(), w⟩, fun _ => (), ()⟩)
def Lost (win : ℕ → Goal parrot (List (Record parrot))) (l) (w : List (Event parrot)) := Leaves Not (win 0 l ⟨⟨(), w⟩, fun _ => (), ()⟩)
def poll : Command toy ⊕ parrot.In := .inr (some 9, [])
/-- A request that was carried and answered, one that was held, one whose reply was forged, and one that the game refused. -/
def kept (c : ℕ) (run : ℕ := 0) (x := poll) (n : List (Note toy) := []) : Frame parrot := ⟨c, (run, x), some (some ((), n)), some ()⟩
def stuck (c : ℕ) : Frame parrot := ⟨c, (0, poll), none, none⟩
def forged (c : ℕ) : Frame parrot := ⟨c, (0, poll), none, some ()⟩
def barred (c : ℕ) : Frame parrot := ⟨c, (0, poll), some none, none⟩
def all : Finset ℕ := {1, 2, 3}
/-- A session to sign the message 7 under the key 0. -/
def signing (rounds : List (List (Frame parrot)) := []) (v : Verdict toy := {}) (P := all) : Record parrot := ⟨.sign (held 0) P 7, rounds, v⟩
def signed : Verdict toy := { sig := some (0, 7) }

/-- **Forged replies count on links that are not authentic**, and only there. A charge of cheating against the victim frames it, and a
finding of silence does not. A session with two other parties on time is stalled. The goal with no clock leaves it out. -/
def Forged : Prop := let r (f) := [signing [[forged 2]] { found := f }]
  Won ((terms False).framed plain 1) (r [⟨{2}, false⟩]) [] ∧ Lost ((terms False).framed plain 1) (r [⟨{2}, true⟩]) [] ∧
  Lost (terms.framed plain 1) (r [⟨{2}, false⟩]) [] ∧ Won ((terms False).stalled plain {}) (r []) [] ∧
  Lost ((terms False).hung plain {}) (r []) []
/-- **Lateness ends with its session unless the terms remember it.** Party 2 was late before, and party 3 is corrupt. -/
def Forgiven : Prop := let l := [signing, signing [[stuck 2]]]
  Won (terms.stalled plain {}) l [.corrupt 3] ∧ Lost ((terms True True).stalled plain {}) l [.corrupt 3]
/-- **A slow party counts with no clock.** Party 2 misses a round that brought a reply, beside the corrupt party 3. The session is
not stalled, and it hangs. If the round brought nothing, it does not. -/
def Slow : Prop := let w : List (Event parrot) := [.step 1 0 poll () [], .corrupt 3]
  Lost (terms.stalled plain {}) [signing [[kept 1, stuck 2]]] w ∧ Won (terms.hung plain {}) [signing [[kept 1, stuck 2]]] w ∧
  Lost (terms.hung plain {}) [signing [[stuck 2]]] w
/-- **Each goal counts in a later session**, beside a corrupt party. A refusal counts also at a party that was late. A judge that names an honest party
proves nothing, and one that names the corrupt party does. -/
def Later : Prop := let K := terms
  (∀ win ∈ [K.stalled plain {}, K.hung plain {}, K.unexplained plain {} 1, K.unproved plain {} 1 deaf],
    Won win [signing, signing [] signed] [.corrupt 3]) ∧
  Won (K.framed plain 1) [signing [] { found := [⟨{1}, true⟩] }, signing [] signed] [.corrupt 3] ∧
  Won (K.misled plain fun _ => 0) [signing [] { key := some (0, all) }, signing [] signed] [.corrupt 3] ∧
  Won (K.refused plain) [signing [[barred 1], [stuck 1]], signing [] signed] [.corrupt 3] ∧
  Won (K.unproved plain {} 1 ⟨fun _ _ _ => pure [{1}]⟩) [signing] [.corrupt 3] ∧ Lost (K.unproved plain {} 1 ⟨fun _ _ _ => pure [{3}]⟩) [signing] [.corrupt 3]
/-- **What the positive goal asks.** It is met by a signature of the whole committee. It is not met with a finding, true or not, in this
session or an earlier one, with a smaller pool, above the need, or if an honest party is excused. -/
def Served : Prop := let win := terms.served plain {}; let named : Verdict toy := { signed with found := [⟨{3}, false⟩] }
  Won win [signing [] signed] [.corrupt 3] ∧ Lost win [signing [] named] [.corrupt 3] ∧
  Lost win [signing [] signed, signing [] named] [.corrupt 3] ∧ Lost win [signing [] signed {1, 2}] [.corrupt 3] ∧
  Lost (terms.served plain { old _ := 4 }) [signing [] signed] [] ∧
  Lost ((terms True False True).served plain {}) [signing [] signed] [.step 8 10 poll () []]

def make : Command toy ⊕ parrot.In := .inl (.keygen (held 5).com none)
/-- The parties of `l` note `n` as they begin to make the key 5 in the run. -/
def made (l : List ℕ) (run : ℕ := 0) (n : List (Note toy) := [.key 5]) : List (Event parrot) := l.map (.step · run make () n)
def making (rounds : List (List (Frame parrot))) (D := all) : Record parrot := ⟨.keygen (held 5).com all, rounds, { key := some (5, D) }⟩
/-- The session fails and misleads. -/
def Untrue (l) (w : List (Event parrot)) := Won (terms.failed plain {}) l w ∧ Won (terms.misled plain fun _ => 0) l w
/-- **A key is whole** if each ready taker noted it in a run of the session and is listed. It is not if one of them noted nothing or is
not listed, though the others reach the threshold, or if all noted it for another coordinator. A refresh is not done by a message to the
run that made the key. A list of holders outside the takers misleads. -/
def Whole : Prop := let round (n) := [[kept 1 0 make [.key 5], kept 2 0 make [.key 5], kept 3 0 make n]]
  (Lost (terms.failed plain {}) [making (round [.key 5])] (made [1, 2, 3]) ∧
    Lost (terms.misled plain fun _ => 3) [making (round [.key 5])] (made [1, 2, 3])) ∧
  Untrue [making (round [])] (made [1, 2] ++ made [3] 0 []) ∧ Untrue [making (round [.key 5]) {1, 2}] (made [1, 2, 3]) ∧
  Untrue [making [[kept 1, kept 2, kept 3]]] (made [1, 2, 3] 10) ∧
  Untrue [⟨.reshare (held 5) all (held 5).com all, [[kept 1, kept 2, kept 3]], { key := some (5, all) }⟩, making (round [.key 5])]
    (made [1, 2, 3]) ∧
  Won (terms.misled plain fun _ => 0) [⟨.keygen (held 5).com {1, 2}, [[kept 1 0 make [.key 5], kept 2 0 make [.key 5]]], { key := some (5, all) }⟩] (made [1, 2])
/-- **A signature after a key generation** shows this kind of task only if it is under the key that was made. -/
def After : Prop := let q := making [[kept 1 0 make [.key 5], kept 2 0 make [.key 5], kept 3 0 make [.key 5]]]
  let win := terms.servedAfter plain {} (· matches .keygen ..)
  Won win [⟨.sign (held 5) all 7, [], { sig := some (5, 7) }⟩, q] (made [1, 2, 3]) ∧ Won (terms.served plain {}) [signing [] signed, q] (made [1, 2, 3]) ∧
  Lost win [signing [] signed, q] (made [1, 2, 3])
/-- **An adoption reads the name of the sharing.** All parties noted the key and the token 4 for another coordinator. The adoption under
this name is done, and it fails if no key is announced. An adoption under another name misleads. A listed party that never had the sharing does not count as a holder. An adoption is owed only if
each party had the sharing before the session's command reached it. -/
def Adopted : Prop := let w := made [1, 2, 3] 10 [.key 5, .token 4]
  let r (x : ℕ) (v : Verdict toy) : List (Record parrot) := [⟨.adopt (held 5) all x, [], v⟩]
  Lost (terms.failed plain {}) (r 4 { key := some (5, all) }) w ∧ Won (terms.failed plain {}) (r 4 {}) w ∧
  Won (terms.misled plain fun _ => 0) (r 6 { key := some (5, all) }) w ∧
  Lost (terms.misled plain fun _ => 2) (r 4 { key := some (5, all) }) w.dropLast ∧ Won (terms.misled plain fun _ => 3) (r 4 { key := some (5, all) }) w.dropLast ∧
  let e : Event parrot := .step 1 0 (.inl (.other none)) () []; let q : Record parrot := ⟨.adopt (held 5) all 4, [[kept 1 0 (.inl (.other none))]], {}⟩
  Won (terms.failed plain {}) [q] (e :: w) ∧ Lost (terms.failed plain {}) [q] (w ++ [e])
/-- **The excuse of a moved key** holds once two takers noted the key in a move of another coordinator, for the parties of the pool alone. A move in the
coordinator's own run gives none. -/
def Moved : Prop := let w (run : ℕ) : Log parrot :=
    ⟨(), [1, 2].map (.step · run (.inl (.reshare (held 0) (held 0 1).com none)) () [.key 0])⟩
  movedAway terms.link 0 (w 10) signing 3 ∧ ¬ movedAway terms.link 0 (w 10) (signing [] {} {1, 2}) 3 ∧ ¬ movedAway terms.link 0 (w 0) signing 3
/-- **A task binds the coordinator's commands.** In a task to sign, the request on this holding and message fits. One on another message or holding,
to a party outside the pool, in a run of another coordinator or in a run that has begun does not, nor does a command to move the key. -/
def Fitting : Prop := let fits (past) (c run : ℕ) (y) := terms.Fits 0 (.sign (held 0) {1, 2} 7) past c (run, .inl y)
  fits [] 1 0 (.sign ask) ∧ ¬ fits [] 1 0 (.sign { ask with msg := 8 }) ∧ ¬ fits [] 1 0 (.sign (ask (h := held 1))) ∧
  ¬ fits [] 3 0 (.sign ask) ∧ ¬ fits [] 1 10 (.sign ask) ∧ ¬ fits [kept 1 0 (.inl (.other none))] 1 0 (.sign ask) ∧
  ¬ fits [] 1 0 (.reshare (held 0) (held 0 1).com none)

/-! ## Moves and acts -/
/-- **More powers of the cheaters.** Corruptions and calls of oracles and resources pass during a session. The open request passes and is then closed. On links
that are not authentic a message that the coordinator sent passes again, and a command does not. -/
def Powers : Prop := ∀ (τ : Types) (O : Type) (RO : O → Type) (S : Scheme τ O RO) (K : Coordinator S) s pub past u,
  (∀ x, (∀ i run y, x ≠ .step i run y) → K.guard s pub past x u = (·, u) <$> call x) ∧ ∀ i run x, K.link run = s →
    (u (S.card pub i) = some ((run, x), none) → ∃ u' : _ → Mail S, K.guard s pub past (.step i run x) u =
      (fun y => (y, u' y)) <$> call (Move.step i run x) ∧ ∀ y, u' y (S.card pub i) = some ((run, x), some y)) ∧
    (u (S.card pub i) = none → (x.isLeft → K.guard s pub past (.step i run x) u = pure (none, u)) ∧ (¬ K.authentic → x.isRight →
      ∀ f ∈ past, f.card = S.card pub i → f.input = (run, x) → K.guard s pub past (.step i run x) u = (·, u) <$> call (Move.step i run x)))
/-- **The coordinator learns nothing from a resource that reads who is corrupt**: such a call gets no answer. A claim bounds refusals and false keys,
whatever goals it lists, and each goal under its own name. -/
def Unanswered : Prop := ∀ (τ : Types) (O : Type) (RO : O → Type) (S : Scheme τ O RO) (K : Coordinator S),
  (∀ B pub t l x z bad bad' y, S.ideal bad none x y ≠ S.ideal bad' none x y → K.host B pub t l (.net x) z = pure (none, z)) ∧
  ∀ M keep E aims ε, K.Claims M keep E aims ε → ∀ B C n,
    K.adv B M E C n (K.refused M) ≤ ε B C n ∧ K.adv B M E C n (K.misled M keep) ≤ ε B C n ∧ ∀ need k J,
    ∀ x ∈ [(Aim.failed need, K.failed M need), (.stalled need, K.stalled M need), (.hung need, K.hung M need), (.framed k, K.framed M k),
      (.unexplained need k, K.unexplained M need k), (.unproved need k J, K.unproved M need k J)], x.1 ∈ aims → K.adv B M E C n x.2 ≤ ε B C n
/-- **Each goal brings its own need into the form**: no claim lists it at four parties of three, old or new. -/
def OwnNeed : Prop := ∀ need ∈ [({ old _ := 4 } : Need toy), { new c := #c.parties + 1 }], ∀ a ∈ [Aim.failed need, .stalled need, .hung need,
  .unexplained need 1, .unproved need 1 deaf], ∀ keep ε, ¬ terms.Claims plain keep .closed [a] ε
/-- A coordinator that sends a command to party 1 in its first round, waits one more round, and signs if it then hears a reply. -/
def waiting : Coordinator parrot := { terms with
  lead _ _ _ _ := .ask (.round fun _ => some (0, .inl (.other none))) fun _ => .ask (.round fun _ => none) fun o =>
    .ret ({ sig := (o 1).map fun _ => (0, 7) }, ()) }
def carry : Prog (Move parrot) Move.Reply (Option Unit) := .ask (.step 1 0 (.inl (.other none))) fun y => .ret (y.map (·.1))
/-- Cheaters that hold the request, and carry it in the second round if `soon` holds, and else before the second task. -/
def holding (soon : Bool) : Cheaters parrot where
  σ := Unit
  name := 0
  first _ := ()
  pick l _ := (fun _ => (.prepare (held 0) {1}, ())) <$> if l = [] then pure none else carry
  answer a _ := (fun y => (fun _ => y, ())) <$> if soon ∧ a 1 = none then carry else pure none
/-- **A held request stays open.** The network may carry it in a later round, and the coordinator then hears the reply. It may also carry it after the session.
The coordinator's count of rounds is met at two and not at one. -/
def StaysOpen : Prop := (∀ t, (waiting.lead () 0 t ()).Calls Act.isRound 2 ∧ ¬ (waiting.lead () 0 t ()).Calls Act.isRound 1) ∧
  waiting.adv (holding true) plain .closed ∅ 1 (fun _ l _ => pure (l.map (·.verdict.sig) = [some (0, 7)])) = 1 ∧
  waiting.adv (holding false) plain .closed ∅ 1 (fun _ _ g => pure (g.log.Started 1 0 (.other none))) = 0 ∧
  waiting.adv (holding false) plain .closed ∅ 2 (fun _ _ g => pure (g.log.Started 1 0 (.other none))) = 1
end Common.Threshold.Rounds.Records
