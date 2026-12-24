import Refine.GlazeLasting.Statement.SetupSteps
import Refine.GlazeLasting.Statement.SetupRuns
import Refine.GlazeLasting.Statement.Store
/-! # The rounds of a party in a set-up (section 5 of specs/glaze-lasting.md)

O stands for the hashes of the engine's channel, E for the engine, plan for the program on it, and G and X for the trees. The caller raises the count before each start, gives fresh bytes, ends each older run, holds no store for the key and has the
same key at both ends of each pair. No call tests these duties. Only Shared.Claim rests on one of them, the equal keys. -/
noncomputable section
namespace Refine.GlazeLasting.Setup
open Classical Rust
open Common (Bytes)
open Moulin (P)
open Glaze (F cshake stream)
open Refine.MoulinUnaided (RowsOf)
open MoulinUnaided.Wire (Calls Chan Checking Coins Engine Form Landed Prep Round encode len readMod toss tossing)
open Trees (Prover Verifier)
open glaze_lasting (error.Abort)

/-- What a party keeps of the engine: its share of v, the MAC row, and by receiver the shares that step 1 hands over. -/
structure Kept where (v : List F) (row : RowsOf 1 8204) (handed : List (List F))
/-- The program, on the shares of fresh values and of products, the flag of the least party and the opened squares. It gives the shares that open in
round 4, and on their sums what the party keeps and what the final check reads. -/
abbrev Plan (ω : Type) := List F → List F → Bool → List F → Except error.Abort (List F × (List F → Kept × ω))

/-- A run that awaits the reply to its round. The lists ends, proving, holding, provers and verifiers stand by partner. -/
structure Run' (ε ω : Type) where
  (ask : Ask) (round : ℕ) (ch : Chan) (waiting : Round) (π : Pairs) (own later : Bytes) (coins : Coins) (key : Option Bytes)
  (prep : Prep ε) (rnds : List Bytes) (listed : Option (Landed × ℕ)) (commitments : Bytes)
  (made : Option (List F → Kept × ω)) (seen : Option ω) (kept : Option Kept) (row : Option (RowsOf 1 8204))
  (rest : List F) (w : List ℤ) (share : List ZQ) (mine : Option Own)
  (ends : List End) (proving : List (Option Prover)) (holding : List (Option Verifier)) (provers : List Prover) (verifiers : List Verifier)
  (first : Option First) (lanes : List ℤ) (second : Option Second) (mac : Checking) (commits : Option Landed)
inductive Step | send (y : Bytes) | done (σ : Store)

/-- A step refuses, or has no value if a draw does not end. -/
abbrev Go := ExceptT error.Abort Option
def drawn {α : Type} (x : Option α) : Go α := ExceptT.mk (x.map .ok)
def tested {α : Type} (x : Except error.Abort α) : Go α := ExceptT.mk (some x)
def engined {α : Type} (x : Except MoulinUnaided.Wire.Abort α) : Go α := tested (x.mapError .Engine)
def owed {α : Type} (x : Option α) : Go α := engined (MoulinUnaided.Wire.due x)

namespace Run'
variable {ε ω : Type} [moulin_core.Ext] (O : Calls) (E : Engine ε ω) (plan : Plan ω) (G : Trees.Grown) (X : Trees.Fns) (r : Run' ε ω)
/-- The message of a round on the channel. -/
def send (round : ℕ) (data : List Bytes) : Bytes × Run' ε ω :=
  let R : Round := ⟨r.ask.fields E round, data⟩; (r.ch.message O R, { r with ch := r.ch.sent, waiting := R })
/-- Round 0, where ready says that the reference string serves the task. It tests neither the form of the key nor that the N keys are not zero and differ, which Member::of does. -/
def start (ready : Prop) (μ : Member) (a : Ask) (task : Bytes) (count : ℕ) (fresh : Bytes) : Except error.Abort (Bytes × Run' ε ω) := do
  need (task = encode a.task ∧ count < 1024 ∧ μ.key = a.key) .Task
  need (μ.T = a.T ∧ μ.pairs.length = a.N) .Task
  need ready .Task
  need (∃ y ∈ fresh, y ≠ 0) .Bytes
  let own := μ.pairs[μ.party]!; let all := List.range a.N
  let x := Mldsa.read (stream cshake "glaze-lasting/setup-start" [own, le 1 μ.party, task, le 8 count, fresh]) 0 192
  let coins : Coins := ⟨x.take 64, some ((x.drop 64).take 64), fun _ => none⟩
  let nonce ← (coins.nonce O a.task).mapError .Engine
  let r : Run' ε ω := ⟨a, 0, a.channel μ.party ((μ.keysOn "glaze-joined/engine-pair" all)[·]!) true, ⟨[], []⟩, .of μ all, own, x.drop 128, coins, none,
    .start, [], none, [], none, none, none, none, [], [], [], none, [], [], [], [], [], none, [], none, ⟨"stored", none⟩, none⟩
  pure (r.send O E 0 [nonce])
/-- Rounds 1 to 9, on the reply l. -/
def engine (ready : Prop) (l : Landed) : Go (Bytes × Run' ε ω) := do
  tested (need ready .Task)
  if r.round = 0 then
    let coins ← engined (r.coins.derive O r.ch.sid)
    let (commitments, rnds) ← engined (tossing O r.ch coins [4, 5])
    let (prep, d) ← engined (r.prep.upload O E r.ch coins 3)
    pure ({ r with coins, key := some (Draws.key r.later r.ch.sid), later := .replicate 64 0, commitments, rnds, prep }.send O E 1 d)
  else if r.round = 1 then
    let (prep, d) ← engined ({ r.prep with listed := some (l, 0) }.key O E r.ch r.coins l 1)
    pure ({ r with prep }.send O E 2 d)
  else if r.round = 2 then
    let (prep, d) ← engined (r.prep.multiply O E r.ch r.coins l)
    pure ({ r with prep }.send O E 3 d)
  else if r.round = 3 then
    let prep ← engined (r.prep.takeProducts E r.ch l 0)
    let (x, next) ← tested (plan prep.fresh prep.products (r.ch.place = 0) (l.values P 0))
    pure ({ r with prep := { prep with products := [] }, made := some next }.send O E 4 (Prep.opening O r.ch x).data)
  else
    let r ← if r.round = 4 then (fun next => let y := next (l.values P 0); { r with made := none, kept := some y.1, seen := some y.2 }) <$> owed r.made else pure r
    let (prep, coins, R) ← engined (r.prep.finalCheck O E r.ch r.coins l (← owed r.seen) (r.round - 4))
    pure ({ r with prep, coins }.send O E (r.round + 1) R.data)
/-- Steps 1 and 2. -/
def handOver : Go (Bytes × Run' ε ω) := do
  let kept ← owed r.kept; let key ← owed r.key
  let (beside, rest) ← drawn (Setup.handOver r.ask r.π key r.ch.dg kept.handed)
  let (lifted, w) ← drawn (lift r.ask r.π key r.ch.dg kept.v)
  let x := { r with kept := none, rest, w, row := some kept.row, commitments := [] }.send O E 10 [lifted, r.commitments]
  pure (x.1 ++ beside, x.2)
/-- The message on the link to partner k in a round, from the partner's turn in the round before. -/
def toward (k round : ℕ) (turn : Bytes) : Go (Bytes × Run' ε ω) := do
  let key ← owed r.key; let own := r.π.place; let j := partner own k
  let some e := r.ends[k]? | throw .State
  let x := e.turn G key (round - 11) turn
  let out ← tested x.1
  let (out, r) ← if round = proves (Grows own j) then do
      let strings ← owed x.2.sending
      let y := (← owed r.mine).commit key G X r.ch.sid own j strings
      pure (out ++ y.2, { r with ends := r.ends.set k { x.2 with sending := none }, proving := r.proving.set k (some y.1) })
    else pure (out, { r with ends := r.ends.set k x.2 })
  pure (if linked round own j = 0 then [] else sealed r.π r.ch.sid r.ch.dg j round out, r)
/-- One step for each partner, with the messages in a row after out. -/
def each (out : Bytes) (step : Run' ε ω → ℕ → Go (Bytes × Run' ε ω)) : Go (Bytes × Run' ε ω) :=
  (List.range (r.ask.N - 1)).foldlM (init := (out, r)) fun x k => (fun y => (x.1 ++ y.1, y.2)) <$> step x.2 k
/-- Steps 3 and 4. -/
def deal (l : Landed) (sums : Bytes) : Go (Bytes × Run' ε ω) := do
  tested (need (MoulinUnaided.Wire.Fits [.mod P r.rest.length] sums) .Form)
  let values := List.zipWith (· + ·) (readMod P sums) r.rest; let own := r.π.place
  let (out, share) ← drawn (Setup.deal r.ask r.π r.ch.dg (l.values P 0) r.w)
  let key ← owed r.key
  let ends ← drawn ((r.ask.others own).mapM fun j => (ofPair key own j values).map fun x => End.start r.ch.sid own j x.1 x.2)
  { r with listed := some (l, 1), share, rest := [], w := [], ends, proving := ends.map fun _ => none, holding := ends.map fun _ => none }.each out
    fun r k => r.toward G X k 11 []
/-- The message inner of partner k, and the next message to it. -/
def answer (k : ℕ) (inner : Bytes) : Go (Bytes × Run' ε ω) := do
  let own := r.π.place; let j := partner own k; let c := turnIn r.round (Grows j own)
  let r ← if r.round = proves (Grows j own) then do
      let some e := r.ends[k]? | throw .State
      let p ← owed e.receiving
      let v ← tested (hold G X r.ch.sid j own p.choices p.strings (inner.drop c))
      pure { r with ends := r.ends.set k { e with receiving := none }, holding := r.holding.set k (some v) }
    else pure r
  if r.round < 18 then r.toward G X k (r.round + 1) (inner.take c) else pure ([], r)
/-- The replies to rounds 11 to 18. All tags are tested before any message is read. -/
def onLinks (y : Bytes) : Go (Bytes × Run' ε ω) := do
  let own := r.π.place; let c := r.ask.summed r.round own; let size k := linked r.round (partner own k) own
  let some opened := (List.range (r.ask.N - 1)).mapM fun k => if size k = 0 then some [] else
    unsealed r.π r.ch.sid r.ch.dg (partner own k) r.round ((y.drop (c + ∑ i ∈ Finset.range k, size i)).take (size k)) | throw .Tag
  let r ← if r.round = 11 then do
      let share ← tested (dealt r.ask r.share (y.take c))
      let key ← owed r.key; let row ← owed r.row
      let mine ← drawn (Own.new r.π key r.ch.dg (share.take 8192) fun l => row.mask 0 (.ofNat _ (8192 + l)))
      pure { r with share, mine := some mine }
    else pure r
  let (out, r) ← r.each [] fun r k => r.answer G X k opened[k]!
  if r.round < 18 then pure (out, r) else
    let provers ← owed (r.proving.mapM id); let verifiers ← owed (r.holding.mapM id)
    pure ({ r with ends := [], proving := [], holding := [], provers, verifiers }.send O E 19 [r.rnds.getD 0 []])
/-- Toss ι, from the echo l. -/
def tossed (l : Landed) (ι : ℕ) : Go Bytes := do let (k, i) ← owed r.listed; (·.total) <$> engined (toss O r.ch.sid k i (ι - 4) l 0 ι)
/-- Step 8. -/
def claim (l : Landed) : Go (Bytes × Run' ε ω) := do
  let first ← drawn (First.new r.ch.dg (← r.tossed O l 4))
  let mine ← owed r.mine
  let claims ← drawn (first.claims r.π r.ch.dg (r.share.take 8192) mine.y)
  pure ({ r with first := some first }.send O E 20 [packZ ((List.ofFn (first.sum mine.rows)).take 12), packZ claims,
    hashes r.ask r.π r.ch.dg 20 (r.provers.map fun p : Prover => first.sum p.tags)])
/-- Its tests, on the digest before the reply. -/
def claimed (before : Bytes) (l : Landed) : Go (Bytes × Run' ε ω) := do
  let first ← owed r.first
  let rows ← tested (Setup.listed r.ask (l.common.getD 0 []) 12)
  tested (test r.ask r.π before 20 (l.own.getD 2 []) r.verifiers rows (r.verifiers.map fun v => first.sum v.keys))
  let lanes ← tested (Setup.lanes r.ask ((Form.summed ⟨36, 44, 0⟩ r.ask.N).read (l.common.getD 1 [])))
  pure ({ r with lanes }.send O E 21 [r.rnds.getD 1 []])
/-- Step 10. -/
def tie (l : Landed) : Go (Bytes × Run' ε ω) := do
  let total ← r.tossed O l 5
  let first ← owed r.first
  let second ← drawn (Second.new r.ask r.ch.dg first total)
  let mine ← owed r.mine; let row ← owed r.row; let own := r.π.place
  let δ := (row.held (own = 0) 0).check ⟨second.factor first, -second.constant r.lanes⟩
  let (mac, R) ← engined (Checking.start O r.ch "key-commit" "key-open" (some (r.coins, δ)))
  pure ({ r with first := none, mine := none, row := none, second := some second, mac, commits := none }.send O E 22
    [R.data.getD 0 [], packZ ((List.ofFn (second.sum own mine.rows)).take 23), hashes r.ask r.π r.ch.dg 22 (r.provers.map fun p : Prover => second.sum own p.tags)])
/-- Its tests. -/
def tied (before : Bytes) (l : Landed) : Go (Bytes × Run' ε ω) := do
  let second ← owed r.second
  let R ← tested (Setup.listed r.ask (l.common.getD 1 []) 23)
  tested (test r.ask r.π before 22 (l.own.getD 2 []) r.verifiers R (r.verifiers.zipIdx.map fun (v, k) => second.sum (partner r.π.place k) v.keys))
  tested (second.ties R r.lanes)
  pure ({ r with second := none, commits := some l }.send O E 23 [r.mac.rnd.getD []])
/-- C5 and C6, and step 11. -/
def store (l : Landed) : Go Store := do
  engined (r.mac.settle O r.ch.sid (← owed r.commits) l)
  pure ⟨r.ask.key, r.ch.dg, r.ch.sid, r.own, r.π.place, r.ask.T, r.ask.N, r.share, r.provers.map fun x => { x with tags := x.tags.take 683 },
    r.verifiers.map fun x => { x with keys := x.keys.take 683 }⟩
/-- The reply y: its length, then the links or the channel, then the step of the round. After a refusal or the store no run is left. -/
def take (ready : Prop) (y : Bytes) : Go (Step × Option (Run' ε ω)) := do
  let a := r.ask; let own := r.π.place; let fields := a.fields E r.round
  let c := len (fields.flatMap (·.common r.ch.parties)) + len (fields.flatMap (·.own r.ch.parties own))
  tested (need (y.length = c + (a.summed r.round own + ∑ k ∈ Finset.range (a.N - 1), linked r.round (partner own k) own)) .Form)
  let next (x : Go (Bytes × Run' ε ω)) := (fun x => (Step.send x.1, some { x.2 with round := r.round + 1 })) <$> x
  if 11 ≤ r.round ∧ r.round < 19 then next (r.onLinks O E G X y) else
    let (l, ch) ← engined (r.ch.receive O r.waiting (y.take c))
    let s := { r with ch }
    if r.round < 9 then next (s.engine O E plan ready l) else if r.round = 9 then next (s.handOver O E)
    else if r.round = 10 then next (s.deal G X l (y.drop c)) else if r.round = 19 then next (s.claim O E l)
    else if r.round = 20 then next (s.claimed O E r.ch.dg l) else if r.round = 21 then next (s.tie O E l)
    else if r.round = 22 then next (s.tied O E r.ch.dg l) else (fun σ => (.done σ, none)) <$> s.store O l
end Run'

end Refine.GlazeLasting.Setup
