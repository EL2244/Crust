import Refine.MoulinMajorityFull.Proof.CoordinatorLocal
import Refine.MoulinMajorityFull.Proof.KeyShareForm
/-! # The coordinator's calls, and the host that drives them in the game on bytes

Code lists the calls of Session, ReadyBatch and Plan on bytes, in any monad. drive is a host that runs batches and
signing sessions through these calls, in the place of the game's coordinator (MoulinMajority.Model.Bytes.Coordinator) and
against the same cheaters. It gathers the messages of each round as that coordinator does, hands them to the calls,
and sends what they give. A call that does not return, a round that does not await each party of its task, or a result
that no host could send on, ends the play as broke, which the claims count as a loss.

*Plays that end off.* The claims speak only of plays that meet none of these five cases, and the cheaters choose each.
In the first four the code ends off just where the model of the calls does, up to a stop (Coded), so the
attempts that are left and the number of attempts are the model's.
- The first answer holds no committee and report that pass Filed. A real host has both before it starts.
- The dealing passes its cap of 2^24 bytes at more than 4 attempts. The code then lowers the number of attempts in
steps of 4, and the game does not: it keeps the number that the cheaters named, or 4 after a failure.
- A party's message, or a message to sign, has 2^60 bytes or more. A real host caps lengths, and a message that it
drops is a missed deadline.
- A signing session takes no attempt, or not the first attempts that are left. The public call takes a count alone.
- The search that the cheaters name does not give the code's pick, though another search does. The game lets them name
any search, the code's among them.

*Bounded searches.* A search of the code may stop at its bound on work and give no set. The host accepts this only if
the committee has more than 12 parties beyond its threshold, and more than 12 parties stand in more than two open
dispute pairs each (busy). The play then goes on as the argument rest says, which the claims take from the model, so
from there on they speak of the model and not of the code.

*Choices of the host.* It runs one batch and one signing session at a time. In each round it hands over first, as
complaints, each message of one byte, and then the other messages, each group in the order of parties. After a last reply it hands over, as
complaints, the one message of each signer that comes by the deadline, whatever it holds (none of a helper), and the
game counts only complaints on another party of the batch there. The cheaters say whether a signing session has
signed, as in the game.

*Left out.* Key generation and resharing, a source that fails, the replay on several threads, and picks at which a
party has no link. -/
open MoulinMajority.ByteBlame
noncomputable section
namespace Refine.MoulinMajorityFull.Coordinator
open Classical Finset Shared.Games Moulin.Proof Common
open MoulinMajority.ByteBlame (sentForm)
universe u
variable {G : MoulinMajority.Setup} {S O α β : Type} {m : Type → Type u}

/-- What a call that takes a message gives: nothing yet, the replies, or an error. A reply is the receiver's index, the
common part, the private part and the number of the round. -/
inductive Took | waits | replies (r : List (ℕ × Bytes × Bytes × ℕ)) | error
/-- The calls of a session with states S and outcomes O. Parties are given by their indices. -/
structure Calls (m : Type → Type u) (S O : Type) where
  /-- take takes a party's message of the open round, complaint a party's complaint, and disclosure a party's disclosure. -/
  (take complaint disclosure : S → ℕ → Bytes → m (Took × S))
  /-- Whether the session asks the parties for disclosures. -/
  (asks : S → m Bool)
  /-- The parties whose message or disclosure the session awaits. -/
  (owing : S → m (List ℕ))
  /-- Ends the run and gives its finding. The flag says that the deadline has passed, so that each party that still owes
  an answer is silent. -/
  (finding : S → Bool → m (Told × S))
  /-- Moves the run on after a complete round. It gives none for an error, some none while the run goes on, and else the
  outcome. -/
  (advance : S → m (Option (Option O) × S))
/-- The calls of Session, ReadyBatch and Plan as the host makes them. The translated code and its model are both values of
this type. -/
structure Code (G : MoulinMajority.Setup) (m : Type → Type u) where
  /-- The states of a session that runs a batch (B), of a signing session (W), of a ready batch (R) and of a plan (P). -/
  (B W R P : Type)
  /-- The calls of a batch, whose outcome is a ready batch. -/
  (run : Calls m B R)
  /-- The calls of a signing session, whose outcome is its list of signatures. -/
  (signs : Calls m W (List Bytes))
  /-- Opens a batch from the bytes of the committee and of the report, the parties, the size and the two salts. The size
  holds the attempts, the slots k and the signers w, with k = w = 0 for a plain batch. It gives the session and the
  task, or none for an error. -/
  (batch : Bytes → Bytes → List ℕ → MoulinMajority.Size → Bytes × Bytes → m (Option (B × Bytes)))
  /-- The numbers of the attempts that a ready batch has left. -/
  (attempts : R → m (List ℕ))
  /-- Opens a signing session on this many attempts and a message. It gives the session and the request for the signers,
  or none for an error. -/
  (opens : R → ℕ → Bytes → m (Option (W × Bytes) × R))
  /-- Takes a complaint on a last reply and gives its finding, or none for an error. -/
  (complaint : R → ℕ → Bytes → m (Option Told × R))
  /-- A new plan from the size of the committee, its threshold and the number of attempts. -/
  (plan : ℕ → ℕ → ℕ → m P)
  /-- The plan as the game's selector on a committee. -/
  (read : ℕ → P → MoulinMajority.Selector G)
  /-- Picks the next signer set with its number of attempts, or none. The model follows the given search, and the
  translated code runs its own. -/
  (pick : P → MoulinMajority.Search G → m (Option (List ℕ × ℕ) × P))
  /-- The parties of the batch for the last pick, with k and w. -/
  (widen : P → m (List ℕ × ℕ × ℕ))
  /-- Whether a search of the last pick stopped at its bound on work. -/
  (bounded : P → Bool)
  /-- Takes the finding of a failed batch or signing session. -/
  (note : P → Told → m P)
  /-- Takes the news that a signing session has signed. -/
  (signed : P → m P)

/-- How a play ends early. broke is a loss, off stands for the first four cases of the header, and other for the fifth,
which the code's own pick decides. -/
inductive Quit | broke | off | other
/-- Programs of the game's coordinator that may end early. -/
abbrev Host (G : MoulinMajority.Setup) := ExceptT Quit (Coordinator G)
/-- A step of the game's coordinator as a step of the host. -/
def game (p : Coordinator G α) : Host G α := ExceptT.lift p
variable (lift : {α : Type} → m α → Host G α) (t : MoulinMajority.Task G) (i : MoulinMajority.Party G)
/-- The task of the parties that send after n replies. A packed batch goes on among its signers after round 18, its commit
echo. -/
def stage (n : ℕ) : MoulinMajority.Task G := if n < 18 then t else t.afterCommit
/-- Hands the messages to a call in turn, and collects what it gives. -/
def feed (call : S → ℕ → Bytes → m (α × S)) : List (ℕ × Bytes) → S → Host G (List α × S)
  | [], s => pure ([], s)
  | (p, d) :: l, s => do let (y, s) ← lift (call s p d); let (r, s) ← feed call l s; pure (y :: r, s)
/-- Makes the move x j at each honest party j of the task and asks the cheaters, as the game's gather does. It gives the
messages that came, by index, with the numbers of new links, and ends off at a message of 2^60 bytes or more. -/
def words (v : View G) (opens : Bool) (x : MoulinMajority.Party G → MoulinMajority.ByteMove G) : Host G (List (ℕ × Bytes) × (MoulinMajority.Party G → ℕ)) := do
  let (w, c) ← game (gather (bareLink t 0 i) v opens x)
  let l := t.partyList.filterMap fun j => (w j).map (G.point j, ·)
  if ∃ y ∈ l, 2 ^ 60 ≤ y.2.length then throw Quit.off else pure (l, c)
/-- How the rounds of a session end: with a finding, or with the outcome and the last reply if there is one. Beside it
stand the link numbers of the parties and the common parts of the replies. -/
abbrev RoundsEnd (G : MoulinMajority.Setup) (O : Type) := (Told ⊕ O × Option (View G)) × (MoulinMajority.Party G → ℕ) × List Bytes
/-- The end of a session whose round gave no replies. If the session asks for disclosures, the host tells each party to
abort and hands over what comes. It then takes the finding at the deadline. -/
def ended (C : Calls m S O) (s : S) (c : MoulinMajority.Party G → ℕ) : Host G Told := do
  let s ← if ← lift (C.asks s) then do
      let (w, _) ← words t i {} false fun j => .abort (c j); (·.2) <$> feed lift C.disclosure w s
    else pure s
  (·.1) <$> lift (C.finding s true)
/-- What follows the messages of a round, where y holds what take gave and next runs the further rounds. Replies must go
to each party of the task in order, with one common part and the number of the round, and only an outcome may come
with an empty list; else the play is broke, as at an error of advance. If no call gave replies, the session ends with
a finding. -/
def onward (C : Calls m S O) (next : S → View G → List Bytes → Host G (RoundsEnd G O)) (y : List Took) (s : S) (c : MoulinMajority.Party G → ℕ)
    (past : List Bytes) : Host G (RoundsEnd G O) :=
  match y.findSome? fun | .replies r => some r | _ => none with
  | some r => do
    let (o, s) ← lift (C.advance s); let t := stage t (past.length + 1)
    let v : View G :=
      { common := (r.headD default).2.1, own := fun j => if j ∈ t.parties then ((r.lookup (G.point j)).getD default).2.1 else [] }
    let whole := r = t.partyList.map fun j => (G.point j, v.common, v.own j, past.length + 1)
    match o with
    | some (some o) => if r = [] then pure (.inr (o, none), c, past) else
        if whole then pure (.inr (o, some v), c, past ++ [v.common]) else throw Quit.broke
    | some none => if whole then next s v (past ++ [v.common]) else throw Quit.broke
    | none => throw Quit.broke
  | none => (fun y => (.inl y, c, past)) <$> ended lift (stage t past.length) i C s c
/-- The rounds of a session up to a given number, past which the play is broke. x hands the reply v to the parties, and
past holds the common parts so far. A round must await each party of its task, else the play is broke. It
hands over complaints and then messages. -/
def rounds (C : Calls m S O) : ℕ → S → View G → (MoulinMajority.Party G → MoulinMajority.ByteMove G) → (opens : Bool) → (MoulinMajority.Party G → ℕ) → List Bytes → Host G (RoundsEnd G O)
  | 0, _, _, _, _, _, _ => throw Quit.broke
  | k + 1, s, v, x, opens, c, past => do
    let owing ← lift (C.owing s)
    let (w, at') ← words (stage t past.length) i v opens x; let c := if opens then at' else c
    if owing ≠ (stage t past.length).partyList.map G.point then throw Quit.broke else
    let (_, s) ← feed lift C.complaint (w.filter fun y => y.2.length = 1) s
    let (y, s) ← feed lift C.take (w.filter fun y => y.2.length ≠ 1) s
    onward lift t i C (fun s v => rounds C k s v (fun j => .reply (c j) v.common (v.own j)) false c) y s c past
variable (C : Code G m)
/-- Hands a last reply to the signers, hands all that comes back to the call for complaints, and gives what the calls
show, joined into one finding, if any. It is broke if the call refuses a complaint on another party of the batch. -/
def closing (r : C.R) (v : View G) (c : MoulinMajority.Party G → ℕ) : Host G (Option Told × C.R) := do
  let (w, _) ← words t.afterCommit i v false fun j => .reply (c j) v.common (v.own j)
  let (y, r) ← feed lift C.complaint w r
  if ∃ z ∈ w.zip y, z.2 = none ∧ ∃ j ∈ t.parties, z.1.1 ≠ G.point j ∧ z.1.2 = MoulinMajority.le 1 (G.point j) then throw Quit.broke else
  let y := y.filterMap id
  pure (if y = [] then none else some ⟨y.flatMap (·.blamed), y.flatMap (·.disputes), y.flatMap (·.silent), y.findSome? (·.misfit)⟩, r)
/-- At most n signing sessions on a ready batch, on the attempts and messages that the cheaters request, each in at most 6
rounds. It gives the finding of the session that fails, if any, and whether the cheaters said that one signed. A
session that does not open is broke. -/
def signingSessions (c : MoulinMajority.Party G → ℕ) : ℕ → C.R → Bool → Host G (Option Told × Bool)
  | 0, _, signed => pure (none, signed)
  | n + 1, r, signed => do
    let some (ts, msg) := (← game (askCorrupt {})).request | pure (none, signed)
    let left ← lift (C.attempts r)
    if ¬ (ts ≠ [] ∧ ts <+: left ∧ msg.length < 2 ^ 60) then throw Quit.off else
    let (some (s, opening), r) ← lift (C.opens r ts.length msg) | throw Quit.broke
    let (y, c', _) ← rounds lift t.afterCommit i C.signs 6 s {} (fun j => .sign (c j) opening) true c []
    let .inr (_, v) := y | pure (y.getLeft?, signed)
    let (y, r) ← v.elim (pure (none, r)) fun v => closing lift t i C r v c'
    if y.isSome then pure (y, signed) else signingSessions c n r (signed ∨ (← game (askCorrupt {})).signed)
/-- What follows the rounds of a batch: its finding, or its last reply and then the signing sessions. A ready batch with
no last reply is broke. -/
def beyond (y : Told ⊕ C.R × Option (View G)) (c : MoulinMajority.Party G → ℕ) (n : ℕ) : Host G (Option Told × Bool) := match y with
  | .inl y => pure (some y, false)
  | .inr (_, none) => throw Quit.broke
  | .inr (r, some v) => do
    let (y, r) ← closing lift t i C r v c
    if y.isSome then pure (y, false) else signingSessions lift t i C c n r false
/-- The length in bytes of party i's two entries in the dealing of a plain batch, or of the last party's entry in a packed
dealing. batch::carried caps it at 2^24. -/
def dealBytes : ℕ := let (j, fs) := if t.slots = 0 then (i, [MoulinMajority.Field.deal false, .deal true]) else (t.partyList.getLastD i, [.packed 2])
  ((fs.flatMap (sentForm (bareLink t 1 j) j)).map fun x => x.1.size + x.2).sum
/-- A batch with at most n signing sessions, on the files of the committee and the report. It draws both salts first and
runs at most 20 rounds, and a batch that does not open is broke. It also gives the run identifier once the round of
the commit echo is complete. -/
def batch (a : CorruptReply G) (files : Bytes × Bytes) (S : List (MoulinMajority.Party G)) (K : MoulinMajority.Size) (n : ℕ) : Host G (Option Told × Bool × List Bytes) := do
  let t : MoulinMajority.Task G := .batch S.toFinset a.key K
  if 4 < K.attempts ∧ 2 ^ 24 < dealBytes t i then throw Quit.off else
  let nu ← game (drawn 64); let dr ← game (drawn 64)
  let some (s, task) ← lift (C.batch files.1 files.2 (S.map G.point) K (nu, dr)) | throw Quit.broke
  let (y, c, past) ← rounds lift t i C.run 20 s {} (fun j => .start j task) true 0 []
  let z ← beyond lift t i C y c n
  let rids ← if past.length < (if K.slots = 0 then 17 else 18) then pure [] else
    (fun y => [y]) <$> game (MoulinMajority.ByteBlame.hashAt "rid" ((MoulinMajority.decodeParts task).getD [] ++ sixties (past.headD [])))
  pure (z.1, z.2, rids)
/-- What the batches under one plan give: the game's selector, each failed set with its finding, and the run identifiers
of the batches whose commit echo is complete. A finding with a misfit stands with the picked set, and each other with
all parties of the batch. -/
abbrev Lifetime (G : MoulinMajority.Setup) := MoulinMajority.Selector G × List (List (MoulinMajority.Party G) × Told) × List Bytes
/-- The parties of committee ρ that stand in more than two of the dispute pairs with no blamed party. -/
def busy (ρ : ℕ) (p : MoulinMajority.Selector G) : Finset (MoulinMajority.Party G) := (G.members ρ).filter fun j => 2 < (MoulinMajority.among p.disputes p.blamed.toFinset).countP (j ∈ ·)
/-- A pick with its batch, on the search z. next goes on after the batch, and stop after a bounded search that the header
accepts; each other bounded search, a pick that no search gives and a widening other than the game's are broke. With
no set the play ends on the plan as it stood before the pick, as in the game. -/
def round (next : C.P → Host G (Lifetime G)) (stop : Host G (Lifetime G)) (a : CorruptReply G) (files : Bytes × Bytes) (n : ℕ) (p : C.P)
    (z : MoulinMajority.Search G) : Host G (Lifetime G) := do
  let ρ := a.key.committee
  let (y, p') ← lift (C.pick p z)
  let due := (C.read ρ p).pick ρ z
  let gives (z : MoulinMajority.Search G) := let due := (C.read ρ p).pick ρ z; C.read ρ p' = due.1 ∧ y.map (·.1) = due.2.map (·.map G.point)
  if C.bounded p' then (if y = none ∧ 12 < #(G.members ρ) - G.threshold ρ ∧ 12 < #(busy ρ (C.read ρ p')) then stop else throw Quit.broke) else
  if ¬ ∃ z, gives z then throw Quit.broke else
  if ¬ gives z then throw Quit.other else
  let (some (_, K), some (i :: W)) := (y, due.2) | pure (C.read ρ p, [], [])
  let (S, k, w) := due.1.widen ρ (i :: W)
  if (← lift (C.widen p')) ≠ (S.map G.point, k, w) then throw Quit.broke else
  let (y, signed, r) ← batch lift i C a files S ⟨K, k, w⟩ n
  let p ← if signed then lift (C.signed p') else pure p'
  let p ← y.elim (pure p) fun y => lift (C.note p y)
  let (p', l, r') ← next p
  pure (p', (y.map fun y => (if y.misfit.isSome then i :: W else S, y)).toList ++ l, r ++ r')
/-- At most n batches under one plan, each on a search that the cheaters name. A batch runs at most as many signing
sessions as batches are left after it, and rest goes on after a bounded search. -/
def lifetime (rest : ℕ → MoulinMajority.Selector G → MoulinMajority.Search G → Host G (Lifetime G)) (a : CorruptReply G) (files : Bytes × Bytes) : ℕ → C.P → Host G (Lifetime G)
  | 0, p => pure (C.read a.key.committee p, [], [])
  | n + 1, p => do
    let z := (← game (askCorrupt {})).search
    round lift C (lifetime rest a files n) (rest n (C.read a.key.committee p) z) a files n p z
/-- The first file is a nonempty committee of the form that the game asks, whose host keys pass valid, and hash, which
drive computes from it, is the one that the answer a names. The second is the report of the key and of the name of 64
bytes that a names, with an origin that is empty or has 64 bytes. -/
def Filed (valid : Bytes → Prop) (a : CorruptReply G) (files : Bytes × Bytes) (hash : Bytes) : Prop := let ρ := a.key.committee
  Laid G ρ files.1 ∧ (G.members ρ).Nonempty ∧ (∀ p < #(G.members ρ), valid (hostAt files.1 p)) ∧ hash = a.committee ∧ a.name.length = 64 ∧
    ∃ origin, (origin = [] ∨ origin.length = 64) ∧ files.2 = MoulinMajority.Approvals.Report.write ⟨a.committee, a.name, a.key.rho, a.key.t, origin⟩
/-- The whole play of the host, for at most n batches. The cheaters' first answer names the key and the number of
attempts, which is 4 unless they name a multiple of 4 from 8 to 32, and holds the two files in the place of a request.
The host and the model read the named key, and the translated code reads the files alone. -/
def drive (C : MoulinMajority.KeyInfo → Code G m) (rest : CorruptReply G → Bytes × Bytes → ℕ → ℕ → MoulinMajority.Selector G → MoulinMajority.Search G → Host G (Lifetime G))
    (valid : Bytes → Prop) (n : ℕ) : Host G (MoulinMajority.KeyInfo × Lifetime G) := do
  let a ← game (askCorrupt {})
  let some [committee, report] := a.request.bind (MoulinMajority.decodeParts ·.2) | throw Quit.off
  if ¬ Filed valid a (committee, report) (← game (MoulinMajority.ByteBlame.hashAt "cohort" [committee])) then throw Quit.off else
  let K := if a.attempts ∈ [8, 12, 16, 20, 24, 28, 32] then a.attempts else 4
  let C := C a.key
  let p ← lift (C.plan #(G.members a.key.committee) (G.threshold a.key.committee) K)
  (a.key, ·) <$> lifetime lift C (rest a (committee, report) K) a (committee, report) n p

/-- The finding y on indices is the game's finding z on the parties S: the same blamed parties, and the same pairs and
silent parties in the same order, all within S. A misfit lies on S at degree f in one modulus, and lists in order the
values of z that do not fit. -/
structure Told.Is (y : Told) (f : ℕ) (S : List (MoulinMajority.Party G)) (z : MoulinMajority.Finding G) : Prop where
  blamed : ∀ x, x ∈ y.blamed ↔ x ∈ z.blamed.map G.point
  disputes : List.Forall₂ (fun (e : ℕ × ℕ) (e' : Finset (MoulinMajority.Party G)) => e.1 < e.2 ∧ e'.image G.point = {e.1, e.2}) y.disputes z.disputes
  silent : y.silent = z.silent.map G.point
  within : z.blamed ⊆ S ∧ (∀ e ∈ z.disputes, e ⊆ S.toFinset) ∧ z.silent ⊆ S
  misfit : match y.misfit, z.misfit with
    | some (listed, degree, cols), some x => listed = S.map G.point ∧ degree = f ∧ ∃ (h : Bool) (n : ℕ),
        (∀ j ∈ S, ∀ k, (if h then (x j k).1 = 0 else (x j k).2 = 0) ∧ (n ≤ k → x j k = 0)) ∧
        cols = ((List.range n).filter fun k => MoulinMajority.fit G.point S.toFinset f (x · k) = none).map fun k =>
          (h, S.map fun j => if h then (x j k).2.val else (x j k).1.val)
    | none, none => True
    | _, _ => False

/-- Programs whose calls are moves of the game on bytes, questions to the cheaters and questions for the number of links. -/
abbrev Play (G : MoulinMajority.Setup) := Prog (MoulinMajority.ByteMove G ⊕ Option (CoordRuns G × View G)) (Two MoulinMajority.ByteMove.Reply (Asks G))
/-- At the tables X the programs p and q make the same moves, ask the cheaters on the same views and make the same draws,
and their results meet R. Each calls the oracles as it likes, and log holds the points that p has asked. Nothing is
claimed once log meets Halts, p ends with a result in F, or q ends with one in F'. -/
inductive Tracks (X : Tables) (Halts : List Point → Prop) (F : α → Prop) (F' : β → Prop) (R : α → β → Prop) :
    List Point → Play G α → Play G β → Prop
  | halts {log p q} : Halts log → Tracks X Halts F F' R log p q
  | free {log a q} : F a → Tracks X Halts F F' R log (.ret a) q
  | free' {log p b} : F' b → Tracks X Halts F F' R log p (.ret b)
  | ret {log a b} : R a b → Tracks X Halts F F' R log (.ret a) (.ret b)
  | ora {log z k q} : Tracks X Halts F F' R (.inl z :: log) (k (X.ora z)) q → Tracks X Halts F F' R log (.ask (.inl (.ora z)) k) q
  | fn {log f k q} : Tracks X Halts F F' R (.inr f :: log) (k (X.call f)) q → Tracks X Halts F F' R log (.ask (.inl (.fn f)) k) q
  | ora' {log p z k} : Tracks X Halts F F' R log p (k (X.ora z)) → Tracks X Halts F F' R log p (.ask (.inl (.ora z)) k)
  | fn' {log p f k} : Tracks X Halts F F' R log p (k (X.call f)) → Tracks X Halts F F' R log p (.ask (.inl (.fn f)) k)
  | ask {log x k k'} : (∀ y, x = .inl y → y.isOra = false) → (∀ r, Tracks X Halts F F' R log (k r) (k' r)) →
      Tracks X Halts F F' R log (.ask x k) (.ask x k')
  | draw {log} {γ : Type} {d : PMF γ} {k k'} : (∀ r, Tracks X Halts F F' R log (k r) (k' r)) →
      Tracks X Halts F F' R log (.draw d k) (.draw d k')
end Refine.MoulinMajorityFull.Coordinator
