import Refine.MoulinMajorityFull.Proof.LocalHere
/-! # Rounds on bytes: a reply, End, and the game's steps

takeHead and takeTail read a reply as the game's Link.reply, its vault and Run.heard do for one link. early and late
run the game's steps before and after the commit point on bytes, where each round is the message of its body, a trade
and the reply. A halt ends the run: a failed test, a complaint in a batch or a signing session, a disclosure after
End, or a failed source.

The steps are stated for any Role, a program that follows rounds. One role is a party's run, partyRole, which also
serves the coordinator's replay of a party, and the other is the coordinator's own side (Proof.CoordinatorLocal). The
code's functions that are generic in the trait Running meet these steps for each role that the instance meets
(RunningIs in Proof.LocalCode), so one proof serves both. -/
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
variable {G : Setup} {β : Type} (K : Kem)

/-- How a run's steps end: with their value, or with a last message, which has no reply. -/
inductive Last (β : Type) | done (b : β) | last (m : Bytes)
/-- A program that reads and changes what the run holds. -/
abbrev Run (G : Setup) := StateT (Here G) Prg
/-- A program as a step of a run, which leaves the state as it is. -/
def lift {α : Type} (p : Prg α) : Run G α := StateT.lift p

/-- What the head of a reply leaves for its tail. -/
structure Landing (G : Setup) where
  /-- The number of replies before this one. -/
  (n : ℕ)
  /-- The parsed reply. -/
  (x : Cut G)
  /-- The broadcast part, as the steps read it. -/
  (r : Broadcast G)
  /-- The entry of each party as the steps read it: in the first round of a batched opening the values that it hands to
  this party, and else its listed entry. -/
  (lst : Party G → Vals)

namespace Here
/-- The tests on a reply, in the code's order: the forms, the party's own listed entry and the tags, where a batch or
signing session complains of the least party whose tag fails and any other run fails with no message. Before the tags
it also tests the party's own entry as values, as the game does and the code does not. This test passes wherever the
test on bytes passed (ListsPass in Proof.LinkSendDefs, which each round is shown to meet). It then sets the run
identifier at the first reply, the transcript hash, the count, and a batch's dither salt and audited candidates, and
it asks the host nothing. -/
def takeHead (common private' : Bytes) : Run G (Landing G) := do
  let H ← get; let l := H.l; let t := l.task
  let some x := cutAt H.bare l common private' | lift (halt .fail)
  if let some y := x.listed l.party then lift (need (y.2 = (← lift (H.entry l.last y.1))))
  let bad ← lift (if H.bare then pure ∅ else H.spoiled x)
  let sid ← lift (if l.n = 0 then hashAt "rid" (l.parts ++ (t.partyList ++ t.receiverList).map x.bytes) else pure l.sid)
  let dg ← lift (hashAt "view" [if l.n = 0 then sid else l.digest, common])
  let n := l.n
  let l := { l with sid := sid, n := n + 1, digest := dg }
  let a ← lift (if n = 2 ∧ t.attempts ≠ 0 then gAt "audit" [sid, x.word] else pure 0)
  let r := l.common x { pk := fun _ => [] } a common
  let l := { l with ditherSalt := (if n = 1 then x.word else l.ditherSalt), audited := (if n = 2 then r.audited else l.audited) }
  let lst := if H.spread then l.received x false else r.list
  lift (need (¬ (H.lists ∧ lst l.party ≠ l.last.entry l.party)))
  match ((H.echo.erase l.party).filter (· ∈ bad)).min with
  | some j => if t.attempts = 0 then lift (halt .fail) else do
      let _ ← lift (query (.leave (some (le 1 (t.number j))))); lift (halt .complaint)
  | none => do
    set { H with l := l }
    pure ⟨n, x, r, lst⟩
/-- The steps that follow the head of a reply: the pair keys, run keys and streams at the first reply, the dithers at the
second, what the private part hands on, and the count of accepted attempts. At reply 23 of a key generation it reads
the source for a key of draws and forms the wide masks, and it halts if the source has failed or a half of the key is
zero. A replay forms no key. -/
def takeTail (y : Landing G) : Run G (Broadcast G × (Party G → Vals)) := do
  let H ← get; let n := y.n; let x := y.x; let r := y.r
  let H ← lift (if n = 0 ∧ H.bare = false then H.keyed K x else pure H)
  let l := H.l; let t := l.task
  let named ← lift (if n = 0 then ((t.partyList ++ t.receiverList).erase l.party).mapM fun j =>
      (fun x y => (j, x, y)) <$> H.arc j l.party j <*> H.arc j j l.party else pure [])
  let d ← lift (if n = 1 then H.seeds.zipIdx.mapM fun (y, c) =>
      (fun v => ditherOf t.roundingRow (nth v)) <$> each 8 fun j => gAt "dither" (y :: l.dither c ++ [le 2 j]) else pure [])
  let nm : Party G → Option (PairStreams × PairStreams) := if n = 0 then fun j => named.lookup j else H.streams
  let hd : Bool → Party G → Vals := t.receives n H.received (l.received x)
  let dt : ℕ → Pair := if n = 1 then fun c => d.getD c 0 else H.dither
  let wd ← lift (if n = 22 ∧ t matches .keygen _ then do
      let some u ← query (.fresh 3) | halt .source
      let key := u.read 0 64
      let sound ← query (.filled (decide (key.take 32 = List.replicate 32 0 ∨ key.drop 32 = List.replicate 32 0)))
      if sound then (fun v => wideOf v) <$> each 4 fun j => gAt "draw" [key, text "wide", le 2 j] else halt .source
    else pure H.wide)
  let tk : ℕ := (fit G.point t.parties t.f r.list).elim 0 fun y => (List.range l.live).countP fun n => (y 0 n).1 = 1
  set ({ H with l := { l with taken := tk }, streams := nm, received := hd, dither := dt, wide := wd, past := r :: H.past } : Here G)
  pure (r, y.lst)
def take (common private' : Bytes) : Run G (Broadcast G × (Party G → Vals)) := takeHead common private' >>= takeTail K
/-- End in place of a reply. A batch discloses its seeds and run keys if it has had a reply, stands before its commit
point, has not sent the echo on which parties commit and is no replay. Each other run fails. -/
def ended (commits : Bool) : Run G β := do
  let H ← get
  if H.l.task.attempts ≠ 0 ∧ H.l.n ≠ 0 ∧ H.l.runBelow.isLeft ∧ ¬ commits ∧ H.bare = false then do
    let _ ← lift (query (.leave (some (H.seeds.flatten ++ (H.l.task.partners H.l.party).flatMap H.runs))))
    lift (halt .disclosed)
  else lift (halt .fail)
/-- The bytes that the echo which opens v adds to the label in its tags: the challenge of each live attempt mod 3, one
byte for each coefficient, in the order of the attempts. -/
def picksOf (y : ℕ → Option Shared.Gauss.Chal) : Bytes :=
  (List.range 32).flatMap fun τ => (y τ).elim [] fun c => List.ofFn fun e => .ofNat 256 (c e % 3).toNat
/-- The state as the step of a round sets it before the message. The step that opens v fixes the number of live attempts
and the bytes of their challenges, and counts the accepted attempts again on the last reply, as the game's link does.
Each other step clears those bytes. -/
def staged (H : Here G) (step : Step) : Here G :=
  let live : ℕ := match step with | .testValue y => (List.range 32).countP (y · ≠ none) | _ => H.l.live
  let taken : ℕ := match step with
    | .testValue _ => match H.past.head? with
      | some r => (fit G.point H.l.task.parties H.l.task.f r.list).elim 0 fun y => (List.range live).countP fun n => (y 0 n).1 = 1
      | none => H.l.taken
    | _ => H.l.taken
  let picks : Bytes := match step with | .testValue y => picksOf y | _ => []
  { H with l := { H.l with live := live, taken := taken, picks := picks } }
instance lawfulProgTie {Q : Type} {R : Q → Type} : LawfulMonad (Prog Q R) := by
  refine LawfulMonad.mk' (Prog Q R) ?_ ?_ ?_
  · intro α x
    induction x with
    | ret a => rfl
    | draw p k ih => exact congrArg (Prog.draw p) (funext ih)
    | ask x k ih => exact congrArg (Prog.ask x) (funext ih)
  · intro α β a f; rfl
  · intro α β γ x f g
    induction x with
    | ret a => rfl
    | draw p k ih => exact congrArg (Prog.draw p) (funext ih)
    | ask x k ih => exact congrArg (Prog.ask x) (funext ih)
theorem ended_bind {γ δ : Type} (commits : Bool) (f : γ → Run G δ) : (ended commits : Run G γ) >>= f = ended commits := by
  apply StateT.ext; intro H
  simp only [ended, StateT.run_bind, StateT.run_get, LawfulMonad.pure_bind]
  split_ifs <;> simp [lift, halt, StateT.run_lift]
/-- A round up to what Link::exchange returns: the message of the body b, the trade, and then End or the head of the
reply. A message with no reply ends the run as its last: an old party's last echo in a resharing, a helper's echo at
the commit point of a packed batch, or the shares of z in a signing session. The round number of a reply, which
participant.rs tests, is not read. -/
def sendHead (b : Message G) (echo : Finset (Party G)) (lists spread : Bool) (step : Step) : Run G (Last (Landing G)) := do
  let H ← get
  let H := H.staged step
  let m ← lift (H.message b)
  let commits := step matches .commit
  set { H with l := { H.l with last := b }, echo := echo, lists := lists, spread := spread }
  if H.l.fields.any (fun | .echo w _ to' .. => H.l.party ∉ to' ∧ (H.l.task.slots = 0 ∨ w = "locked") | .toCoordinator .. => H.l.attempts ≠ 0 | _ => false) then pure (.last m)
  else do
    let got ← lift (query (.trade (if H.Sends then some m else none)))
    match got with
    | none => ended commits
    | some (common, private', _) => Last.done <$> takeHead common private'
end Here

/-- A role that follows rounds, with states S: a party's run or the coordinator's side. -/
structure Role (G : Setup) (S : Type) where
  /-- What the role holds, as the game's state of a party before the commit point. -/
  (own : S → PartyState G)
  /-- Sends the body of a round and takes the answer, up to what the code's carry returns. -/
  (head : Message G → Finset (Party G) → Bool → Bool → Step → StateT S Prg (Last (Landing G)))
  /-- The role's further steps on the head of a reply. -/
  (tail : Landing G → StateT S Prg (Broadcast G × (Party G → Vals)))
  /-- The tests that the role makes beside the game's steps once a round has ended. The coordinator audits, blames and
  tests degrees here, and a party makes no test. -/
  (after : Finset (Party G) → Bool → Bool → StateT S Prg Unit)
variable {S : Type}
/-- A round of the role p: its head, and then its tail unless the message was the last. -/
def Role.oneRound (p : Role G S) (b : Message G) (echo : Finset (Party G)) (lists spread : Bool) (step : Step) :
    StateT S Prg (Last (Broadcast G × (Party G → Vals))) := do
  match ← p.head b echo lists spread step with
  | .last m => pure (.last m)
  | .done y => Last.done <$> p.tail y
/-- The game's steps before the commit point, run by the role p, where each round is oneRound and then after. An abort of
the steps is a failed test, and a last message ends them. -/
def earlyP (p : Role G S) : PreCommit G β → StateT S Prg (Last β)
  | .done b => pure (.done b)
  | .fail => StateT.lift (halt .fail)
  | .send s k => do
    let o := p.own (← get)
    match ← p.oneRound (s.body o) s.echo s.lists s.spread s.step with
    | .last m => pure (.last m)
    | .done (r, l) => do p.after s.echo s.lists s.spread; earlyP p (k r l)
/-- The game's steps after the commit point, run by the role p, where keep holds the output shares and serve answers the
calls of the steps. -/
def lateP (p : Role G S) (keep : OutputShares) (serve : (x : Ask) → StateT S Prg x.Ans) : PostCommit G β → StateT S Prg (Last β)
  | .done b => pure (.done b)
  | .fail => StateT.lift (halt .fail)
  | .ask x k => do let y ← serve x; lateP p keep serve (k y)
  | .send s k => do
    match ← p.oneRound (s.body keep) s.echo s.lists s.spread s.step with
    | .last m => pure (.last m)
    | .done (r, l) => do p.after s.echo s.lists s.spread; lateP p keep serve (k r l)
/-- A party's run as a role. -/
def partyRole : Role G (Here G) := ⟨Here.own, Here.sendHead, Here.takeTail K, fun _ _ _ => pure ()⟩
def Here.send (b : Message G) (echo : Finset (Party G)) (lists spread : Bool) (step : Step) :
    Run G (Last (Broadcast G × (Party G → Vals))) := (partyRole K).oneRound b echo lists spread step
theorem Here.send_eq (b : Message G) (echo : Finset (Party G)) (lists spread : Bool) (step : Step) :
    Here.send K b echo lists spread step = (do
      let H ← get
      let H := H.staged step
      let m ← lift (H.message b)
      let commits := step matches .commit
      set { H with l := { H.l with last := b }, echo := echo, lists := lists, spread := spread }
      if H.l.fields.any (fun | .echo w _ to' .. => H.l.party ∉ to' ∧ (H.l.task.slots = 0 ∨ w = "locked") | .toCoordinator .. => H.l.attempts ≠ 0 | _ => false) then pure (.last m)
      else do
        let got ← lift (query (.trade (if H.Sends then some m else none)))
        match got with
        | none => Here.ended commits
        | some (common, private', _) => Last.done <$> Here.take K common private' : Run G (Last (Broadcast G × (Party G → Vals)))) := by
  apply StateT.ext; intro H
  simp only [Here.send, Role.oneRound, partyRole, Here.sendHead, StateT.run_bind, StateT.run_get, StateT.run_set,
    LawfulMonad.pure_bind, LawfulMonad.bind_assoc, lift, StateT.run_lift]
  congr 1; funext p
  split
  · simp
  · simp only [StateT.run_bind, StateT.run_lift, LawfulMonad.bind_assoc, LawfulMonad.pure_bind]
    congr 1; funext got
    rcases got with ⟨_ | ⟨common, private', n⟩, s⟩
    · dsimp only
      exact congrArg (StateT.run · _) (Here.ended_bind (G := G) _
        (fun y : Last (Landing G) => (match y with | .last m => pure (.last m) | .done y => Last.done <$> Here.takeTail K y :
          Run G (Last (Broadcast G × (Party G → Vals))))))
    · simp only [Here.take, _root_.map_bind, StateT.run_bind, StateT.run_map, bind_map_left]
/-- The steps of a party's run before the commit point, on bytes. -/
def early (f : PreCommit G β) : Run G (Last β) := earlyP (partyRole K) f
/-- The steps of a party's run after the commit point, on bytes, where keep holds the output shares and serve answers the
calls of the steps. -/
def late (keep : OutputShares) (serve : (x : Ask) → Run G x.Ans) (f : PostCommit G β) : Run G (Last β) := lateP (partyRole K) keep serve f
end Refine.MoulinMajorityFull
