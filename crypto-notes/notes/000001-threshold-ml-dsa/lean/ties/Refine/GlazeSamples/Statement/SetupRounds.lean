import Refine.GlazeSamples.Statement.SetupDesk
import Refine.GlazeSamples.Statement.SetupKeys
import Refine.GlazeSamples.Statement.Load
import Refine.GlazeSamples.Statement.Transfers
import Refine.GlazeLasting.Statement.SetupRounds
/-! # The rounds of a party in a set-up (section 5 of specs/glaze-lasting-samples.md)

O stands for the hashes of the engine's channel, E for the engine, plan for the program on it, G for the trees of transfers and K for step 6. The caller
raises the count before each start, gives fresh bytes, ends each older run, holds no store for the key and has the same key at both ends of each pair.
It keeps one form and one count of set-ups for a key, and the form that its entry names is the one of its deal (section 9). One repeat of bytes and count gives a partner the own secret. No call of the
set-up tests these duties, and no claim rests on them. Before a set-up Member::of alone tests that row and key name the plain form, and that pair keys are not zero and differ. -/
noncomputable section
namespace Refine.GlazeSamples.Setup
open Classical Rust
open Common (Bytes)
open Moulin (P)
open Glaze (F cshake stream)
open _root_.Refine.MoulinUnaided (RowsOf)
open MoulinUnaided.Wire (Calls Chan Checking Coins Engine Form Landed Prep Round encode len readMod toss tossing)
open GlazeLasting (ZQ Member Pairs need packZ unpackZ)
open GlazeLasting.Setup (Ask Go Grows Kept Plan dealt drawn engined lift ofPair owed partner proves sealed tested unsealed)
open Keys (Held Own Part listOf)
open Transfers (End)
open Tie (First Second)
open glaze_lasting (error.Abort)

/-- A run that awaits the reply to its round. The lists ends, proving, holding, provers and verifiers stand by partner. -/
structure Run (ε ω : Type) where
  (ask : Ask) (round : ℕ) (ch : Chan) (waiting : Round) (π : Pairs) (own later : Bytes) (coins : Coins) (key : Option Bytes)
  (prep : Prep ε) (rnds : List Bytes) (listed : Option (Landed × ℕ)) (commitments : Bytes)
  (made : Option (List F → Kept × ω)) (seen : Option ω) (kept : Option Kept) (row : Option (RowsOf 1 8204))
  (rest : List F) (w : List ℤ) (share : List ZQ) (mine : Option Own) (samples : Bytes)
  (ends : List End) (proving : List (Option Part)) (holding : List (Option Held)) (provers : List Side) (verifiers : List (List ℤ × Side))
  (first : Option First) (lanes : List ℤ) (second : Option Second) (mac : Checking) (commits : Option Landed)
inductive Step | send (y : Bytes) | done (σ : Store)

/-- The long tags or keys of a pair, and the joined ones on all places. -/
def shrunk (x : Part) : Side := ⟨listOf 199680 x.long, listOf 8207 fun v => Tags.joinQ fun c => x.table (c * 8207 + v)⟩
/-- Where the sealed messages of the partners lie in the reply y, from byte c on, and the end of the last one. -/
def spans (a : Ask) (round own : ℕ) (y : Bytes) (c : ℕ) : Option (List (ℕ × ℕ) × ℕ) :=
  (List.range (a.N - 1)).foldlM (init := ([], c)) fun (s, i) k => (Shape.span round (partner own k) own y i).map fun x => (s ++ [x], x.2)

namespace Run
variable {ε ω : Type} [moulin_core.Ext] (O : Calls) (E : Engine ε ω) (plan : Plan ω) (G : GlazeLasting.Trees.Grown) (K : Keys.Fns) (r : Run ε ω)
/-- The message of a round on the channel. -/
def send (round : ℕ) (data : List Bytes) : Bytes × Run ε ω :=
  let R : Round := ⟨Shape.fields r.ask E round, data⟩; (r.ch.message O R, { r with ch := r.ch.sent, waiting := R })
/-- Round 0, where ready says that the reference string serves the task. -/
def start (ready : Prop) (μ : Member) (a : Ask) (y : Bytes) (count : ℕ) (fresh : Bytes) : Except error.Abort (Bytes × Run ε ω) := do
  need (y = encode (task a) ∧ count < 1024 ∧ μ.key = a.key) .Task
  need (μ.T = a.T ∧ μ.pairs.length = a.N) .Task
  need ready .Task
  need (∃ x ∈ fresh, x ≠ 0) .Bytes
  let own := μ.pairs[μ.party]!; let all := List.range a.N
  let x := Mldsa.read (stream cshake "glaze-samples/setup-start" [own, le 1 μ.party, y, le 8 count, fresh]) 0 192
  let coins : Coins := ⟨x.take 64, some ((x.drop 64).take 64), fun _ => none⟩
  let nonce ← (coins.nonce O (task a)).mapError .Engine
  let r : Run ε ω := ⟨a, 0, channel a μ.party ((μ.keysOn "glaze-joined/engine-pair" all)[·]!) true, ⟨[], []⟩, .of μ all, own, x.drop 128, coins, none,
    .start, [], none, [], none, none, none, none, [], [], [], none, [], [], [], [], [], [], none, [], none, ⟨"stored", none⟩, none⟩
  pure (r.send O E 0 [nonce])
/-- Rounds 1 to 9, on the reply l. -/
def engine (ready : Prop) (l : Landed) : Go (Bytes × Run ε ω) := do
  tested (need ready .Task)
  if r.round = 0 then
    let coins ← engined (r.coins.derive O r.ch.sid)
    let (commitments, rnds) ← engined (tossing O r.ch coins [4, 5])
    let (prep, d) ← engined (r.prep.upload O E r.ch coins 3)
    pure ({ r with coins, key := some (GlazeLasting.Draws.key r.later r.ch.sid), later := .replicate 64 0, commitments, rnds, prep }.send O E 1 d)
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
def handOver : Go (Bytes × Run ε ω) := do
  let kept ← owed r.kept; let key ← owed r.key
  let (beside, rest) ← drawn (GlazeLasting.Setup.handOver r.ask r.π key r.ch.dg kept.handed)
  let (lifted, w) ← drawn (lift r.ask r.π key r.ch.dg kept.v)
  let x := { r with kept := none, rest, w, row := some kept.row, commitments := [] }.send O E 10 [lifted, r.commitments]
  pure (x.1 ++ beside, x.2)
/-- The message on the link to partner k in a round, from the partner's turn in the round before. With step 6 it follows the length of its counters. -/
def toward (k round : ℕ) (turn : Bytes) : Go (Bytes × Run ε ω) := do
  let key ← owed r.key; let own := r.π.place; let j := partner own k
  let some e := r.ends[k]? | throw .State
  let x := e.turn G key (round - 11) turn
  let out ← tested x.1
  let (head, out, r) ← if round = proves (Grows own j) then do
      let strings ← owed x.2.sending
      let (part, y, counters) ← tested (K.commit (← owed r.mine) r.ch.sid key own j strings)
      let z := Packed.counters counters
      tested (need (z.length < 2 ^ 16) .Nobody)
      pure (le 2 z.length, out ++ y ++ z, { r with ends := r.ends.set k { x.2 with sending := none }, proving := r.proving.set k (some part) })
    else pure ([], out, { r with ends := r.ends.set k x.2 })
  pure (head ++ if Shape.linked round own j = 0 then [] else sealed r.π r.ch.sid r.ch.dg j round out, r)
/-- One step for each partner, with the messages in a row after out. -/
def each (out : Bytes) (step : Run ε ω → ℕ → Go (Bytes × Run ε ω)) : Go (Bytes × Run ε ω) :=
  (List.range (r.ask.N - 1)).foldlM (init := (out, r)) fun x k => (fun y => (x.1 ++ y.1, y.2)) <$> step x.2 k
/-- Steps 3 and 4. -/
def deal (l : Landed) (sums : Bytes) : Go (Bytes × Run ε ω) := do
  tested (need (MoulinUnaided.Wire.Fits [.mod P r.rest.length] sums) .Form)
  let values := List.zipWith (· + ·) (readMod P sums) r.rest; let own := r.π.place
  let (out, share) ← drawn (GlazeLasting.Setup.deal r.ask r.π r.ch.dg (l.values P 0) r.w)
  let key ← owed r.key
  let ends ← drawn ((r.ask.others own).mapM fun j => (ofPair key own j values).map fun x => End.start r.ch.sid own j x.1 x.2)
  { r with listed := some (l, 1), share, rest := [], w := [], ends, proving := ends.map fun _ => none, holding := ends.map fun _ => none }.each out
    fun r k => r.toward G K k 11 []
/-- The share, the values and their samples, on the sums of step 3. -/
def list (sums : Bytes) : Go (Bytes × Run ε ω) := do
  let share ← tested (dealt r.ask r.share sums)
  let key ← owed r.key; let row ← owed r.row
  let values ← drawn (K.values r.π key r.ch.dg (share.take 8192) fun l => row.mask 0 (.ofNat _ (8192 + l)))
  let (mine, y) ← drawn (K.own r.ch.sid r.π.place key values)
  pure ({ r with share, mine := some mine }.send O E 12 [y])
/-- The message inner of partner k, and the next message to it. -/
def answer (k : ℕ) (inner : Bytes) : Go (Bytes × Run ε ω) := do
  let own := r.π.place; let j := partner own k; let c := Shape.turn r.round (Grows j own)
  let r ← if r.round = proves (Grows j own) then do
      let some e := r.ends[k]? | throw .State
      let p ← owed e.receiving
      let v ← K.hold r.ch.sid j own p.choices p.strings (inner.drop c) ((r.samples.drop (151830 * j)).take 151830)
      pure { r with ends := r.ends.set k { e with receiving := none }, holding := r.holding.set k (some v) }
    else pure r
  if r.round < 18 then r.toward G K k (r.round + 1) (inner.take c) else pure ([], r)
/-- The replies to rounds 11 to 18, on the digest before the reply. All tags are tested before any message is read. -/
def onLinks (before y : Bytes) (s : List (ℕ × ℕ)) : Go (Bytes × Run ε ω) := do
  let own := r.π.place
  let some opened := (List.range (r.ask.N - 1)).mapM fun k => let x := (y.take s[k]!.2).drop s[k]!.1
    if x = [] then some [] else unsealed r.π r.ch.sid before (partner own k) r.round x | throw .Tag
  let (out, r) ← if r.round = 11 then r.list O E K (y.take (r.ask.summed 11 own)) else pure ([], r)
  let (out, r) ← r.each out fun r k => r.answer G K k opened[k]!
  pure (if r.round < 18 then (out, r) else { r with ends := [], samples := [] }.send O E 19 [r.rnds.getD 0 []])
/-- Toss ι, from the echo l. -/
def tossed (l : Landed) (ι : ℕ) : Go Bytes := do let (k, i) ← owed r.listed; (·.total) <$> engined (toss O r.ch.sid k i (ι - 4) l 0 ι)
/-- Step 8. -/
def claim (l : Landed) : Go (Bytes × Run ε ω) := do
  let first ← drawn (First.new r.ch.dg (← r.tossed O l 4))
  let mine ← owed r.mine
  let y := packWide (listOf 4 fun l => first.weighed mine.secret (mine.masks l) l) ++
    packZ (listOf 2 fun l => ∑ i ∈ Finset.range 8207, (first.lanes[l]!)[i]! * mine.values i)
  let parts ← owed (r.proving.mapM id)
  let claims ← drawn (first.claims r.π r.ch.dg (listOf 8192 mine.values) (listOf 12 fun l => mine.values (8192 + l)))
  pure ({ r with first := some first, proving := [], provers := parts.map shrunk }.send O E 20 [y, packZ claims,
    Tie.hashes r.ask r.π 20 r.ch.dg y (parts.map fun x : Part => Tie.packed (first.trees x.trees x.masks) (first.column x.table))])
/-- Its tests, on the digest before the reply. -/
def claimed (before : Bytes) (l : Landed) : Go (Bytes × Run ε ω) := do
  let first ← owed r.first
  let some all := (List.range r.ask.N).mapM fun j => Tie.opened (l.entry 0 j) | throw .Form
  tested (Tie.tagged r.ask r.π 20 before (l.own.getD 2 []))
  let held ← owed (r.holding.mapM id)
  tested (Tie.test r.ask r.π 121 before (l.own.getD 2 []) (l.common.getD 0 []) (held.zipIdx.map fun (x, k) => let (own, u) := all[partner r.π.place k]!
    Tie.packed (fun j => (x.missing (j / 4) * own[j % 4]! - first.trees x.keys.trees x.keys.masks j) % Q2)
      fun j => first.column x.keys.table j - x.digits (j / 2) * u[j % 2]!))
  let lanes ← tested (GlazeLasting.Setup.lanes r.ask ((Form.summed ⟨36, 44, 0⟩ r.ask.N).read (l.common.getD 1 [])))
  pure ({ r with lanes, holding := [], verifiers := held.map fun x : Held => (listOf 20 x.digits, shrunk x.keys) }.send O E 21 [r.rnds.getD 1 []])
/-- Step 10. -/
def tie (l : Landed) : Go (Bytes × Run ε ω) := do
  let total ← r.tossed O l 5
  let first ← owed r.first
  let second ← drawn (Second.new r.ask first r.ch.dg total)
  let mine ← owed r.mine; let row ← owed r.row; let own := r.π.place
  let y := packZ [second.sum own (listOf 8207 mine.values)]
  let δ := (row.held (own = 0) 0).check ⟨second.factor first, -second.constant r.lanes⟩
  let (mac, R) ← engined (Checking.start O r.ch "key-commit" "key-open" (some (r.coins, δ)))
  pure ({ r with first := none, row := none, second := some second, mac, commits := none }.send O E 22
    [R.data.getD 0 [], y, Tie.hashes r.ask r.π 22 r.ch.dg y (r.provers.map fun p : Side => packZ [second.sum own p.joined])])
/-- Its tests. -/
def tied (before : Bytes) (l : Landed) : Go (Bytes × Run ε ω) := do
  let second ← owed r.second
  let some rho := (List.range r.ask.N).mapM fun j => (unpackZ 1 (l.entry 1 j)).map (·[0]!) | throw .Form
  tested (Tie.tagged r.ask r.π 22 before (l.own.getD 2 []))
  tested (Tie.test r.ask r.π 17 before (l.own.getD 2 []) (l.common.getD 1 []) (r.verifiers.zipIdx.map fun ((d, v), k) => let j := partner r.π.place k
    packZ [second.sum j v.joined - Tags.joinQ (fun c => d[c]!) * rho[j]!]))
  tested (second.ties rho r.lanes)
  pure ({ r with second := none, commits := some l }.send O E 23 [r.mac.rnd.getD []])
/-- C5 and C6, and step 11. -/
def store (l : Landed) : Go Store := do
  engined (r.mac.settle O r.ch.sid (← owed r.commits) l)
  let mine ← owed r.mine; let cut (x : Side) := { x with joined := x.joined.take 8192 }
  pure ⟨r.ask.key, r.ch.dg, r.ch.sid, r.own, r.π.place, r.ask.T, r.ask.N, r.share, listOf 9984 mine.secret,
    List.zipWith (fun p (d, v) => ⟨cut p, d, cut v⟩) r.provers r.verifiers⟩
/-- The reply y: its length, then the channel and the links, then the step of the round. After a refusal or the store no run is left. -/
def take (ready : Prop) (y : Bytes) : Go (Step × Option (Run ε ω)) := do
  let a := r.ask; let own := r.π.place; let fields := Shape.fields a E r.round
  let c := len (fields.flatMap (·.common r.ch.parties)) + len (fields.flatMap (·.own r.ch.parties own))
  let some (s, last) := spans a r.round own y (c + a.summed r.round own) | throw .Form
  tested (need (y.length = last) .Form)
  let next (x : Go (Bytes × Run ε ω)) := (fun x => (Step.send x.1, some { x.2 with round := r.round + 1 })) <$> x
  if 11 ≤ r.round ∧ r.round < 19 ∧ r.round ≠ 12 then next (r.onLinks O E G K r.ch.dg y s) else
    let (l, ch) ← engined (r.ch.receive O r.waiting (y.take c))
    let t := { r with ch }
    if r.round < 9 then next (t.engine O E plan ready l) else if r.round = 9 then next (t.handOver O E)
    else if r.round = 10 then next (t.deal G K l (y.drop c)) else if r.round = 12 then next ({ t with samples := l.common.getD 0 [] }.onLinks O E G K r.ch.dg y s)
    else if r.round = 19 then next (t.claim O E l) else if r.round = 20 then next (t.claimed O E r.ch.dg l) else if r.round = 21 then next (t.tie O E l)
    else if r.round = 22 then next (t.tied O E r.ch.dg l) else (fun σ => (.done σ, none)) <$> t.store O l
end Run

/-- The run is that of the member μ. -/
def Named {ε ω : Type} (μ : Member) (r : Run ε ω) : Prop :=
  r.ask.key = μ.key ∧ r.π.place = μ.party ∧ r.ask.T = μ.T ∧ r.ask.N = μ.pairs.length ∧ r.own = μ.pairs[μ.party]!
/-- **Set-up and load join**, in the text. A start gives a named run and each reply keeps it so. A store that ends a named run, and that the code holds, has the
form of a store of the member, so its bytes load by Load.Meaning. Nothing is said of its share, own secret, keys or name. -/
def Loads : Prop := ∀ [moulin_core.Ext] (ε ω : Type) O (E : Engine ε ω) plan G K (μ : Member) ready,
  (∀ a y count fresh z, μ.Sized → Run.start O E ready μ a y count fresh = .ok z → Named μ z.2) ∧
  ∀ (r : Run ε ω) y z, Named μ r → (r.take O E plan G K ready y).run = some (.ok z) → (∀ s ∈ z.2, Named μ s) ∧ ∀ σ s, z.1 = .done σ → IsStore s σ → Load.Of σ μ

end Refine.GlazeSamples.Setup
