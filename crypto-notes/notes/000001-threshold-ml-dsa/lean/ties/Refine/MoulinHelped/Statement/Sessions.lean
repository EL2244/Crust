import Refine.MoulinHelped.Statement.Round
open MoulinMajority MoulinHelped
/-! # Whole sessions on bytes

One program for each kind of session: key generation, a batch, resharing and an online phase. Each runs the game's own steps. -/
noncomputable section
namespace Refine.Helped
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
variable {G : Setup} {β : Type} (K : Kem)

/-- What a session reads beside its task: the parties' ML-KEM keys, and the points and pair keys of a stored share. -/
structure Duty (G : Setup) where (hostKey : Party G → Bytes := fun _ => []) (share : Vals := 0) (keys : Party G → Bytes := fun _ => [])

/-- The state of party j before the task t, whose bytes have these parts. -/
def Here.begin (j : Party G) (t : MoulinHelped.Task G) (parts : List Bytes) : Here G :=
  { l := { party := j, task := t, parts := parts, runBelow := .inl 0, first := 0, keys := 0 } }
/-- The ciphertexts of the first round, the nonce and the dither seeds. Key generation and resharing read two seeds. -/
def setup (d : Duty G) : Run G Unit := do
  let H ← get; let l := H.l; let t := l.task; let j := l.party
  let u ← lift (query .fresh)
  let targets := (l.fields.filter (j ∈ ·.senders t)).flatMap (·.targets t j)
  let (sent, pos) ← lift (targets.foldlM (fun (accept : List (Party G × Bytes × Coins) × ℕ) i => do
      need (K.key (d.hostKey i)) .refused
      let y := K.enc (d.hostKey i) (fun c => (u.read accept.2 32).getD c 0)
      pure (accept.1 ++ [(i, y.1, y.2)], accept.2 + 32)) ([], 0))
  let (u, pos) ← if t.attempts = 0 then do pure (← lift (query .fresh), 0) else pure (u, pos)
  let nonce := u.read pos 64
  let seeds := (List.range (if j ∈ t.rounders then t.candidates else 0)).map fun c => u.read (pos + 64 + 64 * c) 64
  let sentOf : Party G → Bytes × Coins := fun i => ((sent.find? (·.1 = i)).map fun x => (x.2.1, x.2.2)).getD ([], 0)
  let l' : Link G := { l with nonce := nonce }
  set ({ H with l := l', seeds := seeds, keys := d.keys, sent := sentOf } : Here G)
/-- The start, the steps up to the commit point, and then rest. -/
def startRun (d : Duty G) (rest : Last (PrepResult G) → Run G β) : Run G β := do
  setup K d; let H ← get; early K (H.l.task.plan.party H.l.task H.l.party) >>= rest

/-- The points that a party keeps past the commit point. The holders of a packed batch go on as after a plain
batch. -/
def pass (κ : PrepResult G) (share : Vals) : Run G OutputShares := do
  let H ← get; let t := H.l.task; let j := H.l.party; let o := H.own
  let out := κ.out j o + Pi.single .pad (padOver j (t.padSet j) o.streams .online)
  set (if t.slots = 0 then { H with l := { H.l with runBelow := .inr 0 } } else
    { H with l := { H.l with runBelow := .inr 0, task := t.afterCommit, n := 17 }, past := (Transcript.afterCommit ⟨t, H.past⟩).past })
  pure (match t with
    | .keygen _ => out + Pi.single .wideMask H.wide
    | .batch .. => Function.update out .key (cut (2944, 1280) share)
    | .reshare S .. => fun x => match x, decide (j ∈ S) with
        | .key, true => share | .pad, true => cut (5912, 2608) (out .pad - out .part)
        | .keyMask, false => cut (5912, 2608) (out .keyMask) | .tagTest, false => skip (5912, 2608) (out .keyMask) | .pad, false => out .pad | _, _ => 0)
/-- The answers to the calls of the steps. A share is named by the transcript hash, and holds the pair keys with the other
parties of the own committee. -/
def serve (keep : OutputShares) : (x : Ask) → Run G x.Ans
  | .matrix rho => lift (query (.ora (.a rho)))
  | .weights sid ω => lift (query (.ora (.tie sid ω)))
  | .spend key A m => lift (digest (fun y => query (.ora (.h y))) (key.pk A) m)
  | .offsets r A mu wt => lift ((fun v τ => if h : τ < 32 then v ⟨τ, h⟩ else none) <$>
      each 32 fun τ => (wt τ).elim (pure none) (pickOffset r (fun y => query (.ora (.h y))) A mu))
  | .store key share => do
    let H ← get; let i := H.l.party
    lift (query (.store ⟨H.l.digest, key.rho, key.t, share keep, fun p => if h : ∃ j ∈ (G.members (G.committee i)).erase i, G.point j = p
      then H.keys h.choose else List.replicate 64 0⟩))
  | .report _ => pure ()
/-- The common part of reply number n, from 1. -/
def Here.reply (H : Here G) (n : ℕ) : Broadcast G := H.past.reverse.getD (n - 1) {}

/-- Key generation. -/
def keyRun (d : Duty G) : Run G (Last Unit) := startRun K d fun
  | .last m => pure (.last m)
  | .done κ => do
    let keep ← pass κ 0; let H ← get
    late K keep (serve keep) (keygenFinish H.l.task H.l.party (H.reply 1).sid 0 0)
/-- A batch. A holder ends with its points, its term, the public part of the attempts and a message: none at a signer, and
the term at a helper. The game's points hold a pad on the session identifier, which the term trades for a pad among all holders that also
reads the key less its mask, by slots. Another party ends with its last message. -/
def batchRun (d : Duty G) (key : KeyInfo) : Run G (Last (OutputShares × ReadyBatch × Bytes)) := startRun K d fun
  | .last m => pure (.last m)
  | .done κ => do
    let keep ← pass κ d.share; let H ← get
    match ← late K keep (serve keep) (openMaskedKey H.l.task H.l.party key (H.reply 4).word κ.revealed) with
    | .last m => pure (.last m)
    | .done p => do
      let H ← get; let t := H.l.task; let j := H.l.party
      let y ← lift (hashAt "mask" [H.l.sid, MoulinHelped.pack [(false, 2816)] (ofP fun n => slot p.maskedKey (n / 256) (n % 256))])
      let x ← lift (H.padsOn t.parties y); let x₀ ← lift (H.padsOn t.parties H.l.sid)
      let keep := Function.update keep .pad (keep .pad + (x - x₀))
      let keep := Function.update keep .part (depositShare t j p keep)
      .done <$> (keep, p, ·) <$> if j ∈ t.signers then pure [] else lift (H.message { sum := keep .part })
/-- Resharing to the committee ρ. An old party ends with its last message. -/
def reshareRun (d : Duty G) (key : KeyInfo) (ρ : ℕ) : Run G (Last Unit) := startRun K d fun
  | .last m => pure (.last m)
  | .done κ => do
    let keep ← pass κ d.share; let H ← get
    late K keep (serve keep) (resharing H.l.task H.l.party key ρ 0)

/-- The game's online phase, but for its end: with no attempt left it ends and does not fail. -/
def signingHere (t : MoulinHelped.Task G) (i : Party G) (p : ReadyBatch) (ts : List ℕ) (m : Bytes) : PostCommit G Bool := do
  let mu ← ask (.spend p.key p.A m); let image (τ : ℕ) := if τ ∈ ts then (p.image τ).getD 0 else 0
  let _ ← exchange { echo := t.parties }
  let (w, _) ← openBatched t i (0, 1536 * ts.length)
    (fun o => ofQ (byAttempt ts 1536 fun τ => nth (imageOf p.A fun k => (o (.nonce τ) k).2))) 0 (.w p.A image)
  let pick ← ask (.offsets t.row p.A mu fun τ => (ts.idxOf? τ).map fun n => enc' 14 fun k => (w (1536 * n + k)).2 + image τ k)
  let c (τ : ℕ) : Option Shared.Gauss.Chal := (pick τ).map (·.c); let live := ts.filter (c · ≠ none)
  if live = [] then pure false else do
  let v ← openChecked t i (fun o => ofP (byAttempt live 1 fun τ _ => testShare t p.maskedKey ((c τ).getD 0) τ o)) (.testValue c)
  let testVal (τ : ℕ) := (live.idxOf? τ).map fun n => (v n).1
  let accept ← openChecked t i (fun o => ofP (byAttempt live 1 fun τ _ =>
    ∑ j ∈ range 120 with Admitted t.row ((testVal τ).getD 0) j, (o (.noise τ) (1 + j)).1)) (.accept testVal)
  let taken := live.filter fun τ => (accept (live.idxOf τ)).1 = 1
  if taken = [] then pure false else do
  let z (o : OutputShares) (τ : ℕ) : Vec 5 Fq := fun k => (o (.nonce τ) k).2 + scale ((c τ).getD 0) (fun k => (o .key k).2) k
  .send { body := fun o => { toCoordinator := ofQ (byAttempt taken 1280 fun τ => nth (z o τ)) } } fun _ _ => .fail
/-- An online phase on a ready batch, for a request that names the batch, rising attempts that are left, a message and its
kind: 1 for four rounds, which a signer alone takes, and 2 for six. -/
def onlineRun (keep : OutputShares) (p : ReadyBatch) (opening : Bytes) : Run G (Last Bool) := do
  let H ← get; let l := H.l
  let some [sid, ts, msg, [kind]] := decodeParts opening | lift (halt .refused)
  let numbers := ts.tail.map (·.val); let isShort : Bool := decide (kind = 1)
  lift (need (sid = l.sid ∧ ts = counted numbers ∧ (kind = 1 ∨ kind = 2) ∧ numbers.length ∈ Icc 1 32 ∧ numbers.Pairwise (· < ·) ∧
    (∀ τ ∈ numbers, p.image τ ≠ none) ∧ (isShort → l.party ∈ l.task.signers)) .refused)
  let dg ← lift (hashAt "sign" [l.digest, ts, msg, [kind]])
  set { H with l := { l with runBelow := .inr 0, digest := dg, start := l.n, attempts := ts.tail.length, live := 0, picks := [], fast := isShort },
               full := 0, asked := ts.tail, masked := p.maskedKey }
  if isShort then (fun | Last.done _ => .done false | .last m => .last m) <$> lateShort K keep (serve keep) (fastSigning H.l.task H.l.party p numbers msg)
  else late K keep (serve keep) (signingHere H.l.task H.l.party p numbers msg)

/-- A session that waits: its state, and what it does with the answer. -/
abbrev Waiting (G : Setup) (β : Type) := Got → Prog Query Query.Ans (Except Halt (β × Here G))
end Refine.Helped
