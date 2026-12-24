import Refine.MoulinHelped.Statement.Here
open MoulinMajority MoulinHelped
/-! # One round on bytes: the message, the reply and its tests

take reads a reply as the game does for one link, but that the context of a pad is formed apart (by padOn, and for the deposit by batchRun), a false tag in key
generation or resharing ends the session with no complaint, and a batch ends if a draw of the audit finds no byte. early and late run the game's own steps of a
party on bytes: each round
sends the message of a step, waits, and takes the reply. -/
noncomputable section
namespace Refine.Helped
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
variable {G : Setup} {β : Type} (K : Kem)

/-- How the steps end: with a value, or with a last message, which has no reply. -/
inductive Last (β : Type) | done (b : β) | last (m : Bytes)
abbrev Run (G : Setup) := StateT (Here G) Prg
def lift {α : Type} (p : Prg α) : Run G α := StateT.lift p

/-- Each of the k draws of the audit from byte start on, the first of them below m, keeps one of its first 1,026 bytes. -/
def Served (s : MoulinHelped.Stream) : ℕ → ℕ → ℕ → Prop
  | 0, _, _ => True
  | k + 1, m, start => (∃ x ∈ (s.kept m start).head?, x.2 < 1026) ∧ Served s k (m - 1) (start + ((s.kept m start).headD 0).2 + 1)

/-- The head of a reply: the count of replies before it, its pieces, the common part and the listed entries. -/
structure Landing (G : Setup) where (n : ℕ) (x : Cut G) (r : Broadcast G) (lst : Party G → Vals)

namespace Here
/-- The tests of a reply: its form, the own listed entry, the tags, and the draw of the audit. The session identifier and
the transcript hash take the reply in. -/
def takeHead (common private' : Bytes) : Run G (Landing G) := do
  let H ← get; let l := H.l; let t := l.task
  let some x := l.cut common private' | lift (halt .malformed)
  if let some y := x.listed l.party then lift (need (y.2 = (← lift (H.entry l.last y.1))) .changed)
  let bad ← lift (H.spoiled x)
  let sid ← lift (if l.n = 0 then hashAt "rid" (l.parts ++ (t.partyList ++ t.receiverList).map x.bytes) else pure l.sid)
  let dg ← lift (hashAt "view" [if l.n = 0 then sid else l.digest, common])
  let n := l.n
  let l := { l with sid := sid, n := n + 1, digest := dg }
  let a ← lift (if n = 2 ∧ t.attempts ≠ 0 then gAt "audit" [sid, x.word] else pure 0)
  let r := l.common x { pk := fun _ => [] } a common
  let l := { l with ditherSalt := (if n = 1 then x.word else l.ditherSalt), audited := (if n = 2 then r.audited else l.audited) }
  let lst := if H.spread then l.received x false else r.list
  lift (need (¬ (H.lists ∧ lst l.party ≠ l.last.entry l.party)) (.failed .inconsistent))
  match ((H.echo.erase l.party).filter (· ∈ bad)).min with
  | some j => if t.attempts = 0 then lift (halt .falseTag) else do
      let _ ← lift (query (.leave (some (le 1 (t.number j))))); lift (halt .blame)
  | none => do
    lift (need (n = 2 ∧ t.attempts ≠ 0 → Served a t.audits t.candidates 0) .spent)
    set { H with l := l }
    pure ⟨n, x, r, lst⟩
/-- The keys and streams that the first reply fixes, the dithers after the second, and the wide masks of key generation after
the 23rd. -/
def takeTail (y : Landing G) : Run G (Broadcast G × (Party G → Vals)) := do
  let H ← get; let n := y.n; let x := y.x; let r := y.r
  let H ← lift (if n = 0 then H.keyed K x else pure H)
  let l := H.l; let t := l.task
  let named ← lift (if n = 0 then ((t.partyList ++ t.receiverList).erase l.party).mapM fun j =>
      (fun x y => (j, x, y)) <$> H.arc j l.party j <*> H.arc j j l.party else pure [])
  let d ← lift (if n = 1 then H.seeds.zipIdx.mapM fun (y, c) =>
      (fun v => ditherOf t.roundingRow (nth v)) <$> each 8 fun j => gAt "dither" (y :: l.dither c ++ [le 2 j]) else pure [])
  let nm : Party G → Option (PairStreams × PairStreams) := if n = 0 then fun j => named.lookup j else H.named
  let hd : Bool → Party G → Vals := t.receives n H.handed (l.received x)
  let dt : ℕ → Pair := if n = 1 then fun c => d.getD c 0 else H.dith
  let wd ← lift (if n = 22 ∧ t matches .keygen _ then do
      let u ← query .fresh
      (fun v => wideOf v) <$> each 4 fun j => gAt "draw" [u.read 0 64, text "wide", le 2 j]
    else pure H.wide)
  let tk : ℕ := (fit G.point t.parties t.f r.list).elim 0 fun y => (List.range l.live).countP fun n => (y 0 n).1 = 1
  set ({ H with l := { l with taken := tk }, named := nm, handed := hd, dith := dt, wide := wd, past := r :: H.past } : Here G)
  pure (r, y.lst)
def take (common private' : Bytes) : Run G (Broadcast G × (Party G → Vals)) := takeHead common private' >>= takeTail K
/-- The request to end: a batch between its first reply and its commit point discloses its seeds and session keys. -/
def ended (lock : Bool) : Run G β := do
  let H ← get
  if H.l.task.attempts ≠ 0 ∧ H.l.n ≠ 0 ∧ H.l.runBelow.isLeft ∧ ¬ lock then do
    let _ ← lift (query (.leave (some (H.seeds.flatten ++ (H.l.task.partners H.l.party).flatMap H.runs))))
    lift (halt .shown)
  else lift (halt .over)
/-- The challenges, each coefficient mod 3 in one byte. The tags of round 4 of six name them, and the context of round 3 of
four reads their count. -/
def picksOf (y : ℕ → Option Shared.Gauss.Chal) : Bytes :=
  (List.range 32).flatMap fun τ => (y τ).elim [] fun c => List.ofFn fun e => .ofNat 256 (c e % 3).toNat
/-- The state before the message of a step. Round 4 of six, or round 2 of four, fixes the count of live attempts and their challenges. -/
def staged (H : Here G) (step : Step) : Here G :=
  let live : ℕ := match step with | .testValue y => (List.range 32).countP (y · ≠ none) | _ => H.l.live
  let taken : ℕ := match step with
    | .testValue _ => match H.past.head? with
      | some r => (fit G.point H.l.task.parties H.l.task.f r.list).elim 0 fun y => (List.range live).countP fun n => (y 0 n).1 = 1
      | none => H.l.taken
    | _ => H.l.taken
  let picks : Bytes := match step with | .testValue y => picksOf y | _ => []
  { H with l := { H.l with live := live, taken := taken, picks := picks } }
/-- What a round does with the coordinator's answer. -/
def answer (lock : Bool) (got : Got) : Run G (Last (Broadcast G × (Party G → Vals))) := match got with
  | none => ended lock
  | some (common, private') => Last.done <$> take K common private'
/-- After the message m: an echo to other parties alone (in a packed batch only the echo locked), the response of a phase, a helper's term and an old party's sum in a
resharing are last messages. After any other the reply comes. -/
def send (H : Here G) (m : Bytes) (lock : Bool) : Run G (Last (Broadcast G × (Party G → Vals))) :=
  if H.l.fields.any (fun
      | .echo w _ to' .. => H.l.party ∉ to' ∧ (H.l.task.slots = 0 ∨ w = "locked") | .toCoordinator .. => H.l.attempts ≠ 0
      | .sum .. => if H.l.fast then H.l.n = H.l.start + 3 else if H.l.task.receivers = ∅ then H.l.n = 19 ∧ H.l.task.attempts ≠ 0 else H.l.party ∈ H.l.task.parties
      | _ => false) then pure (.last m)
  else lift (query (.trade (if H.Sends then some m else none))) >>= answer K lock
/-- One round: the message of the body b, and then the answer. -/
def oneRound (b : Message G) (echo : Finset (Party G)) (lists spread : Bool) (step : Step) :
    Run G (Last (Broadcast G × (Party G → Vals))) := do
  let H ← get
  let H := H.staged step
  let m ← lift (H.message b)
  set { H with l := { H.l with last := b }, echo := echo, lists := lists, spread := spread }
  H.send K m (step matches .commit)
/-- The common part of the last reply. -/
def lastCommon (H : Here G) : Bytes := (H.past.headD {}).aux.map (.ofNat 256)
/-- The context of the pad before a step of a four-round phase. That of round 1 is the transcript hash. Each later one reads
the context before it, public values and the common part of the reply. The values are, for round 2, each remaining attempt's number,
challenge c, half of c c* and opened w, and the key less its mask by slots; for round 3 the opened sums and the cells that
they admit; for round 4 the opened sums mod P. The game's link holds this chain as its transcript hash. -/
def padOn (H : Here G) (step : Step) : Prg Bytes := let w := (H.past.headD {}).sum
  match step with
  | .testValue _ => hashAt "mask" [H.context, factsOf (ofP H.masked) H.asked w step, H.lastCommon]
  | .accept _ | .release _ => hashAt "mask" [H.context, ({ H.l with n := H.l.n - 1 } : Link G).later w H.lastCommon, H.lastCommon]
  | _ => pure H.l.digest
/-- One round of a four-round phase, on the signer's shares: the message is the sum and the pad, with the own verdict of round 3 held back as zeros, where the test on the last
message holds, and zeros where it fails. full keeps the last message in full. -/
def sendShort (s : Outgoing G OutputShares) (keep : OutputShares) : Run G (Last (Broadcast G × (Party G → Vals))) := do
  let H ← get
  let context ← lift (H.padOn s.step)
  let H := { H.staged s.step with context := context }
  let x ← lift H.pads
  let y := (s.body (additiveShares H.l.task H.l.party keep)).sum + x
  let (v, full) := if s.holds H.full then (s.shown y, y) else (0, H.full)
  let b : Message G := { sum := v }
  let m ← lift (H.message b)
  set { H with l := { H.l with last := b }, full := full, passed := decide (s.holds H.full), echo := s.echo, lists := s.lists, spread := s.spread }
  H.send K m false

/-- The test that failed, where the steps fail on the reply that the state took last. Tests of fit come first. -/
def why (H : Here G) : Fault := let t := H.l.task; let n := H.l.n; let r := H.past.headD {}
  let fits (s : Finset (Party G)) (d : ℕ) (v : Vals → Vals) : Prop := (fit G.point s d fun j => v (r.list j)).isSome
  if H.l.attempts ≠ 0 then .inconsistent else match (t.rounds.getD (n - 1) []).head? with
  | some (.sum ..) => if n = 3 ∨ t.attempts = 0 ∧ n = 5 then .noSquare
      else if t.attempts = 0 ∧ ∀ c < 6, (r.sum c).1 = 0 ∨ (r.sum c).1 = 1 then .retry else .noBit
  | some (.packed _) => .noBit
  | some (.list _) => if fits t.dealers.toFinset t.f id then .badCoin else .inconsistent
  | some (.echo "gate" ..) => if (if t.slots = 0 then fits t.dealers.toFinset t.f (skip (8, 16)) ∧ fits t.parties t.f (cut (8, 16))
      else fits t.parties (Packed.deg t) (cut (24, 0)) ∧ fits t.holders t.f (skip (24, 0))) then .falseRelation else .inconsistent
  | some (.echo "tag test" ..) => if fits t.testers (t.degree true) id then .falseRelation else .inconsistent
  | some (.echo "T" ..) => (fit G.point t.parties t.f r.list).elim .inconsistent fun c => let g := t.groups 1536
      if (c 0 g).1 = 1 ∧ (c 0 (g + 1)).1 = 1 ∧ ∀ k < 1536, (c (k % (t.f + 1)) (k / (t.f + 1))).1.val < 2 ^ 20 * q
      then .falseRelation else .retry
  | _ => .inconsistent
/-- How the steps go on after a round. -/
def onward {γ : Type} (go : Broadcast G → (Party G → Vals) → Run G (Last γ)) : Last (Broadcast G × (Party G → Vals)) → Run G (Last γ)
  | .last m => pure (.last m)
  | .done (r, l) => go r l
end Here

/-- The game's steps of a party up to the commit point, on bytes. -/
def early : PreCommit G β → Run G (Last β)
  | .done b => pure (.done b)
  | .fail => do lift (halt (.failed (← get).why))
  | .send s k => do Here.oneRound K (s.body (← get).own) s.echo s.lists s.spread s.step >>= Here.onward fun r l => early (k r l)
/-- The steps of a four-round phase, which end with the fourth message, or with no message if no attempt has a challenge. -/
def lateShort (keep : OutputShares) (serve : (x : Ask) → Run G x.Ans) : PostCommit G Unit → Run G (Last Unit)
  | .done _ | .fail => pure (.done ())
  | .ask x k => do lateShort keep serve (k (← serve x))
  | .send s k => Here.sendShort K s keep >>= Here.onward fun r l => lateShort keep serve (k r l)
/-- The game's steps past the commit point, where keep holds the party's points and serve answers the calls of the steps. -/
def late (keep : OutputShares) (serve : (x : Ask) → Run G x.Ans) : PostCommit G β → Run G (Last β)
  | .done b => pure (.done b)
  | .fail => do lift (halt (.failed (← get).why))
  | .ask x k => do late keep serve (k (← serve x))
  | .send s k => Here.oneRound K (s.body keep) s.echo s.lists s.spread s.step >>= Here.onward fun r l => late keep serve (k r l)
end Refine.Helped
