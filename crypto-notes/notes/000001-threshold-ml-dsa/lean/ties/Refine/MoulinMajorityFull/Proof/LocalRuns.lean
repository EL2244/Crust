import Refine.MoulinMajorityFull.Proof.LocalFlow
/-! # Whole runs on bytes

setup is what the game's startRun does once the task has passed its tests: it reads the source (twice outside a
batch), tests the host keys that it encapsulates to, and forms the ciphertexts, the nonce and a rounding party's
seeds. pass gives the outputs that a run keeps past its commit point. serve answers the calls of the steps after it,
and store writes a share as key::store does. The runs here are a key generation, a resharing at an old or a new party,
and a signing session. The batch is in Proof.LocalRunsK.

*What differs from the game.* store writes bytes to the disk, and halts if a file may stand under the committee's hash
or the write is not confirmed. The game keeps stored shares in its state, and makes that test in the layer of
approvals. A failed read of the source ends a run, and a key of draws with a half of zeros marks the source as failed.
An old party's last message in a resharing and the last message of a signing session end the run with no reply. A
signing session that has no attempt to answer ends with no message and keeps its batch. Stored shares, reports and
pair keys are bytes. -/
open Rust MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
variable {G : Setup} (K : Kem)

/-- What a run reads beside its task: the host keys of the other parties (hostKey), the committee on which it stores a
share and the party's point there, the name of the old stored share (origin), and the shares and pair keys of the
stored share that it starts from. -/
structure Duty (G : Setup) where
  (hostKey : Party G → Bytes := fun _ => []) (committee : Bytes := []) (point : ℕ := 0) (origin : Bytes := [])
  (share : Vals := 0) (keys : Party G → Bytes := fun _ => [])

/-- The start of a run once its task has passed the tests. It reads the source at the purpose 2 in a batch, and else at 0
and then at 1, tests the host key of each party that the first round addresses, and forms the ciphertexts, the nonce
and a rounding party's seeds. -/
def setup (d : Duty G) : Run G Unit := do
  let H ← get; let l := H.l; let t := l.task; let j := l.party
  let some u ← lift (query (.fresh (if t.attempts = 0 then 0 else 2))) | lift (halt .source)
  let targets := (l.fields.filter (j ∈ ·.senders t)).flatMap (·.targets t j)
  let (sent, pos) ← lift (targets.foldlM (fun (acc : List (Party G × Bytes × Coins) × ℕ) i => do
      need (K.key (d.hostKey i))
      let y := K.enc (d.hostKey i) (fix 32 (u.read acc.2 32))
      pure (acc.1 ++ [(i, y.1, y.2)], acc.2 + 32)) ([], 0))
  let (u, pos) ← if t.attempts = 0 then do
      let some v ← lift (query (.fresh 1)) | lift (halt .source)
      pure (v, 0)
    else pure (u, pos)
  let nonce := u.read pos 64
  let seeds := (List.range (if j ∈ t.rounders then t.candidates else 0)).map fun c => u.read (pos + 64 + 64 * c) 64
  let sentOf : Party G → Bytes × Coins := fun i => ((sent.find? (·.1 = i)).map fun x => (x.2.1, x.2.2)).getD ([], 0)
  let l' : Link G := { l with nonce := nonce }
  set ({ H with l := l', seeds := seeds, keys := d.keys, sent := sentOf } : Here G)

/-- The outputs that a run keeps past its commit point, with the wide masks of a key generation or the shares of the
stored share in a batch or at an old party of a resharing. A signer of a packed batch goes on as in a plain batch
among the signers. -/
def pass (κ : PrepResult G) (share : Vals) : Run G OutputShares := do
  let H ← get; let t := H.l.task; let j := H.l.party; let o := H.own
  let out := κ.out j o + Pi.single .pad (padOver j t.parties o.streams .online)
  set (if t.slots = 0 then { H with l := { H.l with runBelow := .inr 0 } } else
    { H with l := { H.l with runBelow := .inr 0, task := t.afterCommit, n := 17 }, past := (Transcript.afterCommit ⟨t, H.past⟩).past })
  pure (match t with
    | .keygen _ => out + Pi.single .wideMask H.wide
    | .batch .. => Function.update out .key share
    | .reshare S .. => fun x => if j ∉ S then (if x = .keyMask then out x else 0) else match x with
        | .key => share | .pad => out .pad - out .part | .checkCoin | .blind => out x | _ => 0)

/-- key::store: forms the stored share of this key with these shares, and writes it under the committee's hash. It halts
if the disk does not say that the name is free or does not confirm the write, and else keeps the report. -/
def store (d : Duty G) (key : KeyInfo) (share : Vals) : Run G Unit := do
  let H ← get
  let A ← lift (query (.ora (.a key.rho)))
  let T := MoulinMajority.pack [(true, 1536)] (ofQ (nth key.t))
  let image ← lift (hashAt "image" [MoulinMajority.pack [(true, 1536)] (ofQ (nth (A.app (both (nth key.t)).1)))])
  let others := (((G.members (G.committee H.l.party)).sort (· ≤ ·)).filter (· ≠ H.l.party)).flatMap H.keys
  let parts := [text "moulin-m-1", H.l.digest, d.committee, MoulinMajority.le 1 d.point, List.ofFn key.rho, T, image, d.origin,
    MoulinMajority.pack [(false, 2944)] share, MoulinMajority.pack [(true, 1280)] share, others]
  let close ← lift (hashAt "record" [H.l.digest, encode parts])
  let rh ← lift (hashAt "cohort" [d.committee])
  let lacks ← lift (query (.lacks (fix 64 rh)))
  lift (need lacks .disk)
  let made ← lift (query (.create (fix 64 rh) (encode (parts ++ [close]))))
  lift (need made .disk)
  set { H with report := encode [rh, H.l.digest, List.ofFn key.rho, T, text "moulin-m-1", d.origin] }

/-- Answers the calls of the steps after the commit point from the oracles and the disk. -/
def serve (d : Duty G) (keep : OutputShares) : (x : Ask) → Run G x.Ans
  | .matrix rho => lift (query (.ora (.a rho)))
  | .weights sid ω => lift (query (.ora (.tie sid ω)))
  | .spend key A m => lift (digest (fun y => query (.ora (.h y))) (key.pk A) m)
  | .offsets r A mu wt => lift ((fun v τ => if h : τ < 32 then v ⟨τ, h⟩ else none) <$>
      each 32 fun τ => (wt τ).elim (pure none) (pickOffset r (fun y => query (.ora (.h y))) A mu))
  | .store key share => store d key (share keep)
  | .report _ => pure ()

/-- The broadcast part of reply number n, counted from 1, or the empty one if there is none. -/
def Here.reply (H : Here G) (n : ℕ) : Broadcast G := H.past.reverse.getD (n - 1) {}

def keyRun (d : Duty G) : Run G (Last Bytes) := do
  setup K d
  let H ← get
  let .done κ ← early K (H.l.task.plan.party H.l.task H.l.party) | lift (halt .fail)
  let keep ← pass κ 0
  let H ← get
  let e ← late K keep (serve d keep) (keygenFinish H.l.task H.l.party (H.reply 1).sid 0 0)
  match e with | .done _ => (Last.done ·.report) <$> get | .last m => pure (.last m)
def reshareRun (d : Duty G) (key : KeyInfo) (ρ : ℕ) : Run G (Last Bytes) := do
  setup K d
  let H ← get
  let .done κ ← early K (H.l.task.plan.party H.l.task H.l.party) | lift (halt .fail)
  let keep ← pass κ d.share
  let H ← get
  let e ← late K keep (serve d keep) (resharing H.l.task H.l.party key ρ 0)
  match e with | .done _ => (Last.done ·.report) <$> get | .last m => pure (.last m)

/-- The six rounds of a signing session on the attempts ts and the message m, as the code runs them. They are the game's
signing, except where no attempt gets a challenge or none is accepted: the session then ends with the value false and
no further message, and the game's steps abort. -/
def signingHere (t : MoulinMajority.Task G) (i : Party G) (p : ReadyBatch) (ts : List ℕ) (m : Bytes) : PostCommit G Bool := do
  let mu ← ask (.spend p.key p.A m); let image (τ : ℕ) := if τ ∈ ts then (p.image τ).getD 0 else 0
  let _ ← exchange { echo := t.parties }
  let (w, _) ← openBatched t i (0, 1536 * ts.length)
    (fun o => ofQ (byAttempt ts 1536 fun τ => nth (imageOf p.A fun k => (o (.nonce τ) k).2))) 0 (.w p.A image)
  let pick ← ask (.offsets t.row p.A mu fun τ => (ts.idxOf? τ).map fun n => enc' 14 fun k => (w (1536 * n + k)).2 + image τ k)
  let c (τ : ℕ) : Option Shared.Gauss.Chal := (pick τ).map (·.c); let live := ts.filter (c · ≠ none)
  if live = [] then pure false else do
  let v ← openChecked t i (fun o => ofP (byAttempt live 1 fun τ _ => testShare t p.maskedKey ((c τ).getD 0) τ o)) (.testValue c)
  let testVal (τ : ℕ) := (live.idxOf? τ).map fun n => (v n).1
  let acc ← openChecked t i (fun o => ofP (byAttempt live 1 fun τ _ =>
    ∑ j ∈ range 120 with Admitted t.row ((testVal τ).getD 0) j, (o (.noise τ) (1 + j)).1)) (.accept testVal)
  let taken := live.filter fun τ => (acc (live.idxOf τ)).1 = 1
  if taken = [] then pure false else do
  let z (o : OutputShares) (τ : ℕ) : Vec 5 Fq := fun k => (o (.nonce τ) k).2 + scale ((c τ).getD 0) (fun k => (o .key k).2) k
  .send { body := fun o => { toCoordinator := ofQ (byAttempt taken 1280 fun τ => nth (z o τ)) } } fun _ _ => .fail
/-- A signing session of a ready batch on an opening, whose three parts are the run identifier, the attempts and the
message. It halts unless the identifier is the batch's and the attempts are a counted list, and it ends with its last
message or with none. -/
def onlineRun (d : Duty G) (keep : OutputShares) (p : ReadyBatch) (opening : Bytes) : Run G (Last Bool) := do
  let H ← get; let l := H.l
  let some [sid, ts, msg] := decodeParts opening | lift (halt .fail)
  lift (need (sid = l.sid ∧ ts = counted (ts.tail.map (·.val))))
  let dg ← lift (hashAt "sign" [l.digest, ts, msg])
  set { H with l := { l with runBelow := .inr 0, digest := dg, start := l.n, attempts := ts.tail.length, live := 0, picks := [] } }
  late K keep (serve d keep) (signingHere H.l.task H.l.party p (ts.tail.map (·.val)) msg)
end Refine.MoulinMajorityFull
