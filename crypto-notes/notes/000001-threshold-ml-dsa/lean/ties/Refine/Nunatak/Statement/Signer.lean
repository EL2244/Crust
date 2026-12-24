import Refine.Nunatak.Statement.EngineValues
import Refine.Nunatak.Statement.Check
import Nunatak.Engine.Statement.Wire
import Refine.Nunatak.Statement.Adder
/-!
# A signer of a batch against the model of the engine

engine.rs's Signer runs one signer's side of the exchange of a batch. The model (Nunatak.Engine, Batch and Real) runs
it on values: from its inputs I and the dealer's part P, a signer takes the other's next body if Inputs.accepts does and answers
with Inputs.nextBody. SignerAt says that a Signer holds the values of a state of that run: the adder's evaluators at the
openings so far, its prover and its verifier at the levels so far, the coins, the counts and the transcript as bytes.

On the wire each body is its bytes (Statement.EngineBody) and a MAC over the transcript and those bytes, padded by a stream of
seed C under a name of the transcript (wrap). step is one call of exchange on any bytes: it takes the pad off and checks the MAC
(unwrap), reads the body and checks each part in the order of the code (readBody, with the kind of each abort), and wraps the
model's next body. Exchanges says that the crate's calls do this, and Takes that step takes a body exactly when the model's
signer does, with the same reply and the same next state.

Opens says how the dealer's part begins the run. The oracles of the model are answered by a function ans, which Serves ties to
the crate's hashes.
-/
noncomputable section
namespace Refine.Nunatak.Engine.Exchange
open Aeneas Aeneas.Std Result Common Rust _root_.Nunatak _root_.Nunatak.Engine _root_.Nunatak.Protocol Classical
open _root_.Nunatak.Adder (Bit bit)
open _root_.Nunatak.Engine.Inputs (halvesOf coinsIn levelsIn coinsOut levelsOut otherFromPart)
open nunatak (Abort)

abbrev Replies := (x : Call gfField etaMac) → Call.Reply gfField etaMac x
abbrev In := Nunatak.Engine.Inputs gfField etaMac
abbrev Got := Nunatak.Engine.Part gfField etaMac
abbrev St := RunState gfField etaMac
/-- The result of a program of the engine, with its calls answered by ans. The programs of the engine draw nothing. -/
def val {α : Type} (ans : Replies) : Ask gfField etaMac α → α
  | .ret a => a
  | .draw l k => val ans (k l.support_nonempty.some)
  | .ask x k => val ans (k (ans x))
/-- The count of values at each level of a signer's proof. -/
def levelCount (p : Plan) : ℕ → ℕ := Check.count (signerSlots p)
/-- The bodies of a transcript are normal at their places. -/
def NormalRun (p : Plan) (bs : List (Body gfField)) : Prop := InTurn p ⟨0, 0, levelCount p⟩ ⟨0, 0, levelCount p⟩ bs
/-- What a signer's keys and the crate's outside calls give it: the key's hash, its pair keys with the dealer and with the other
signer, the MAC, the names and streams of the pads, and the answers of the model's oracles. -/
structure Setup where
  (tr own common : Bytes) (mac : Mac) (padName : Bytes → Bytes → Bytes) (pad : Bytes → Signer → ℕ → ℕ → Fin 256) (ans : Replies)
/-- The laws of the calls that a signer makes: its two seeds, the oracles, the MAC and digests of the dealer's part, the MAC, the pads, and the MAC of an end, which is
over the transcript with the end's flag set, for bodies in normal form. -/
structure Serves [nunatak.Ext] (S : Setup) (I : In) : Prop where
  seeds : Seeded S.own I.seedD ∧ Seeded S.common I.seedC ∧ CoinWords
  oracles : Answers S.tr I.rq.plan S.ans
  dealt : if I.me = 0 then SealsOne I.rq.plan (I.seedD I.sid).linkMac S.ans
    else SealsTwo I.rq.plan (I.seedD I.sid).linkMac S.ans ∧ Digests I.rq.plan I.sid S.ans
  mac : Macs S.mac
  padName : ∀ s x, nunatak.hash.pad_name s x ⦃ r => bytes r.val = S.padName (bytes s.val) (bytes x.val) ⦄
  pad : ∀ k s (l : Slice U8) n i, bytes k.val = S.common → bytes l.val = labelOf "pad" i →
    nunatak.hash.stream k s l n ⦃ r => Mldsa.Gives r (S.pad (bytes s.val) i n.val) 0 ⦄
  fin : ∀ i gs bs b, gs.length = 6 → b.fin = none → NormalRun I.rq.plan (bs ++ [b]) →
    let k := (I.seedC I.sid).exchangeMac
    let x := exchangeMacInput gfEnc I.rq.plan (levelCount I.rq.plan) (levelCount I.rq.plan) i (gs, bs) b true
    b32Bytes (S.ans (.mac k (.fin i (gs, bs ++ [b])))) = .ofFn (S.mac (b32Bytes k) x.1 x.2)

variable (S : Setup) (I : In) (P : Got) (st : St)
/-! ## One call of the exchange -/

def mineN : ℕ := (halvesOf st true).length
def theirsN : ℕ := (halvesOf st false).length
def Ended (l : List (Body gfField)) : Prop := l.filterMap (·.fin) ≠ []
def Bare (b : Body gfField) : Prop := b.first = none ∧ b.halves = [] ∧ b.coin = none ∧ b.level = none ∧ b.fin = none
/-- The places of the signer's next body and of the other's. -/
def atMine : At := ⟨mineN st, levelsOut st, levelCount I.rq.plan⟩
def atTheirs : At := ⟨theirsN st, (levelsIn st).length, levelCount I.rq.plan⟩
/-- The transcript so far, as bytes. -/
def told : Bytes :=
  transcriptBytes gfEnc I.rq.plan (levelCount I.rq.plan) (levelCount I.rq.plan) (I.transcript (val S.ans (I.digests P)) st.mine st.theirs)
def refuse (c : Prop) (e : Abort) : Reader Unit := if c then throw e else pure ()
/-- The last point of the dealer's proof and the other's final pair of it, which must pass with the signer's own. -/
def readFirst : Reader (gfField.E × FinalPair gfField) := do
  let own := val S.ans (I.firstPart P st)
  let x : gfField.E × FinalPair gfField := (← element, ← element, ← element)
  refuse (x.1 ≠ own.1 ∨ ¬ if I.me = 0 then Check.test own.2 x.2 else Check.test x.2 own.2) .Proof
  pure x
/-- The other's half of opening o. -/
def readHalf (o : ℕ) : Reader (Opening .commit) := do
  refuse (I.total ≤ o) .Malformed
  halfFrom I.rq.plan o <$> cut (8 * halfWords I.rq.plan o)
/-- The next coin of the signer's own proof with its tag, once the signer has formed n of its halves. -/
def readCoin (n : ℕ) : Reader (gfField.E × gfField.E) := do
  let k := (coinsIn st).length
  refuse (5 ≤ k ∨ n < I.total ∨ levelsOut st < k) .Order
  let x : gfField.E × gfField.E := (← element, ← element)
  let κ := (I.seedD I.sid).coinKeys I.me
  refuse (x.2 ≠ κ.1 * x.1 + κ.2 (.ofNat 5 k)) .Tag
  pure x
/-- The next level of the other's proof, and with the fifth the test of that proof. -/
def readLevel : Reader (LevelVals gfField) := do
  let j := (levelsIn st).length
  refuse (5 ≤ j ∨ coinsOut st ≤ j) .Order
  let v ← levelAt (levelCount I.rq.plan j) <$> cut (32 * levelCount I.rq.plan j)
  refuse (j = 4 ∧ ¬ val S.ans (I.otherPasses P st (levelsIn st ++ [v]))) .Proof
  pure v
/-- The other's end, after the rest b of its body. -/
def readEnd (b : Body gfField) : Reader B32 := do
  let T := I.transcript (val S.ans (I.digests P)) st.mine st.theirs
  let t ← b32At <$> cut 32
  refuse (Ended st.theirs ∨ t ≠ S.ans (.mac (I.seedC I.sid).exchangeMac (.fin I.other (T.1, T.2 ++ [b])))) .Mac
  pure t
/-- Signer::read: the parts of a plain body, each checked as it is read. -/
def readBody : Reader (Body gfField) := do
  let has ← flagged
  refuse (has ≠ decide (st.theirs = [])) .Malformed
  let first ← if has then some <$> readFirst S I P st else pure none
  let count := number (← cut 1)
  let halves ← (List.range count).mapM fun i => readHalf I (theirsN st + i)
  let coin ← optional (readCoin I st (max (mineN st) (theirsN st + count)))
  let level ← optional (readLevel S I P st)
  let fin ← optional (readEnd S I P st ⟨first, halves, coin, level, none⟩)
  let b : Body gfField := ⟨first, halves, coin, level, fin⟩
  refuse ((← get) ≠ [] ∨ Bare b) .Malformed
  pure b
/-- The pad of body number n of signer i after the transcript T, under the pair key of seed C. -/
def padOf (i : Signer) (n : ℕ) (T : Bytes) (len : ℕ) : Bytes :=
  Mldsa.read (S.pad (S.padName (b64Bytes I.sid) T) i n) 0 len
def bodyMac (i : Signer) (T x : Bytes) : Bytes :=
  .ofFn (S.mac (b32Bytes (I.seedC I.sid).exchangeMac) (labelOf "body" i) (T ++ x))
/-- A plain body on the wire: its MAC after it, and both padded. -/
def wrap (i : Signer) (n : ℕ) (T x : Bytes) : Bytes := xorWith (x ++ bodyMac S I i T x) (padOf S I i n T (x.length + 32))
/-- The plain body of bytes on the wire, if its MAC holds. -/
def unwrap (i : Signer) (n : ℕ) (T y : Bytes) : Except Abort Bytes :=
  let z := xorWith y (padOf S I i n T y.length)
  if y.length < 32 then .error .Malformed
  else if z.drop (y.length - 32) ≠ bodyMac S I i T (z.take (y.length - 32)) then .error .Mac else .ok (z.take (y.length - 32))
/-- The signer's next body after the state st: none once both have ended, Malformed if the coin of its next level is a point (not the first coin, the seed of the weights) that is a node,
and Order if it has nothing to send before the end, as when a coin came before the other's last half. -/
def reply : Except Abort (Option (Body gfField)) :=
  let b := val S.ans (I.nextBody P st)
  if 0 < levelsOut st ∧ ∃ x ∈ (coinsIn st)[levelsOut st]?, ∃ i, x.1 = gfNode i then .error .Malformed
  else if coinsIn st ≠ [] ∧ theirsN st < I.total then .error .Order
  else if Bare b then if st.delivered then .ok none else .error .Order else .ok (some b)
/-- The state after the signer sends b, and the bytes that it sends. -/
def sent (b : Body gfField) : Bytes × St :=
  (wrap S I I.me st.mine.length (told S I P st) (bodyBytes gfEnc I.rq.plan (atMine I st) b), { st with mine := st.mine ++ [b] })
/-- **Signer::exchange** on the bytes y: the reply and the next state, or the abort. -/
def step (y : Bytes) : Except Abort (Option Bytes × St) := do
  if 1024 ≤ st.theirs.length then throw .Order
  let x ← unwrap S I I.other st.theirs.length (told S I P st) y
  let b ← (readBody S I P st).run' x
  let st := { st with theirs := st.theirs ++ [b] }
  match ← reply S I P st with
  | none => pure (none, st)
  | some out => pure (some (sent S I P st out).1, (sent S I P st out).2)

/-! ## What a signer holds -/

/-- The side of the model that a side of the crate is. The engine runs neither side of the band form. -/
def modelSide : nunatak.adder.Side → Side | .Nonce | .BandNonce => .nonce | .Commit | .BandCommit => .commit
/-- The signer's values on coordinate c of a side, over all its items. -/
def ownLocals : (side : nunatak.adder.Side) → ℕ → Adder.Local (shape side).n
  | .Nonce, c => I.loc P st .nonce (split .nonce c).1 (split .nonce c).2
  | .Commit, c => I.loc P st .commit (split .commit c).1 (split .commit c).2
  | .BandNonce, _ | .BandCommit, _ => ⟨0, 0, if I.me = 0 then 1 else 0⟩
/-- The bits of r, the opened bits and the bits received, by place, on coordinate c of a side. -/
def rBits (s : Side) (c : ℕ) : ℕ → Bit := (I.indices st s (split s c).1 (split s c).2).2
def eBits (s : Side) (c : ℕ) : ℕ → Bit := I.openedOn st s (split s c).1 (split s c).2
def gotBits (s : Side) (c : ℕ) : ℕ → Bit := I.sentOn st false s (split s c).1 (split s c).2
def sideWords (s : Side) : ℕ := I.rq.plan.items s * itemWords s
/-- An evaluator after d openings of its side. -/
def EvalAt (side : nunatak.adder.Side) (e : nunatak.adder.Evaluator) (d : ℕ) : Prop :=
  let s := modelSide side
  (∃ r, (∀ c, bit (r c) = rBits I st s c) ∧ Refine.Nunatak.At side (sideWords I s) (ownLocals I P st side) r e) ∧
  e.first = decide (I.me = 0) ∧ e.done.val = d ∧ ∀ c < 64 * sideWords I s,
    laneAt e.carry.val c = shareAt (shape side) (ownLocals I P st side c) (rBits I st s c) (eBits I st s c) (3 + d) ∧
    ∀ j < d, bitAt e.opened j c = eBits I st s c (3 + j)
/-- The halves received on a side, for its first d openings. -/
def GotAt (s : Side) (planes : nunatak.adder.Planes) (d : ℕ) : Prop :=
  Shaped planes (s.n - 3) (sideWords I s) ∧ ∀ c < 64 * sideWords I s, ∀ j < min d (s.n - 3), bitAt planes j c = gotBits I st s c (3 + j)
/-- The values that stay: keys, plan, seeds and what the dealer's part gave. -/
structure Fixed (x : nunatak.engine.Signer) : Prop where
  me : x.first = decide (I.me = 0)
  sid : bytes x.sid.val = b64Bytes I.sid
  plan : IsPlan x.plan I.rq.plan ∧ I.rq.plan.Ok
  common : bytes x.common.val = S.common
  matrix : IsMat x.a I.A
  old : x.old_rounding.val.length = I.rq.plan.old.length ∧
    ∀ i, ∀ g ∈ x.old_rounding.val[i]?, Below 8 g.val (I.gOld (I.rq.plan.fresh + i))
  swap : let own := val S.ans (I.firstPart P ⟨none, [], [], false⟩)
    bytes x.last.val = fieldBytes own.1 ∧ (gf x.swap.1, gf x.swap.2) = own.2
  peer : (gf x.peer_final.1, gf x.peer_final.2) = (otherFromPart P).1 ∧ x.shown_tags.val.map gf = .ofFn (otherFromPart P).2
  keys : gf x.own_keys.1 = ((I.seedD I.sid).coinKeys I.me).1 ∧ x.own_keys.2.val.map gf = .ofFn ((I.seedD I.sid).coinKeys I.me).2
  coins : bytes x.peer_coins.weights.val = fieldBytes ((I.seedD I.sid).coins I.other).1 ∧
    x.peer_coins.points.val.map gf = .ofFn (points ((I.seedD I.sid).coins I.other))
  sizes : nats x.level_sizes.val = (List.range 5).map (32 * levelCount I.rq.plan ·)
/-- The adder at the openings so far. The signer's halves are its true ones, and at most one is ahead of the other's. -/
structure Adding (x : nunatak.engine.Signer) : Prop where
  counts : x.done.val = theirsN st ∧ x.sent.val = mineN st ∧ theirsN st ≤ mineN st ∧ mineN st ≤ theirsN st + 1 ∧
    mineN st ≤ I.total
  honest : ∀ o, ∀ h ∈ (halvesOf st true)[o]?, h = I.myHalf P st o
  nonce : match x.nonce with
    | none => I.rq.plan.fresh = 0
    | some e => 0 < I.rq.plan.fresh ∧ EvalAt I P st .Nonce e (min (theirsN st) 16)
  commit : match x.commit with
    | none => theirsN st ≤ I.nonceOpenings ∧ mineN st ≤ I.nonceOpenings ∧
        ∃ h ∈ x.commit_held, HoldsLocal .Commit (sideWords I .commit) (ownLocals I P st .Commit) h.shares
    | some e => I.nonceOpenings ≤ theirsN st ∧ EvalAt I P st .Commit e (theirsN st - I.nonceOpenings)
  got : GotAt I st .nonce x.nonce_got (theirsN st) ∧ GotAt I st .commit x.commit_got (theirsN st - I.nonceOpenings)
/-- The coins of the signer's own proof so far, and those of the other's. -/
def ownCoins : Check.Coins Check.gfReading :=
  ⟨val S.ans (weightsOf ((coinsIn st).getD 0 0).1), fun k => ((coinsIn st).getD (k.val + 1) 0).1,
    Check.Field.stream gfField ((I.seedD I.sid).proof I.me) (Check.offset (signerSlots I.rq.plan) 4),
    (I.seedC I.sid).proof I.me 0⟩
def peerCoins : Check.Coins Check.gfReading :=
  ⟨val S.ans (weightsOf ((I.seedD I.sid).coins I.other).1), points ((I.seedD I.sid).coins I.other), 0,
    (I.seedC I.sid).proof I.other 0⟩
/-- The two proofs at the levels so far. They begin once every opening is done. -/
structure Proving (x : nunatak.engine.Signer) : Prop where
  counts : x.levels_sent.val = levelsOut st ∧ x.peer_levels.val = (levelsIn st).length ∧ x.shown.val = coinsOut st ∧
    levelsOut st ≤ (coinsIn st).length ∧ (coinsIn st).length ≤ min 5 (levelsOut st + 1) ∧
    (levelsIn st).length ≤ coinsOut st ∧ coinsOut st ≤ 5 ∧ (0 < coinsOut st → theirsN st = I.total) ∧
    (coinsIn st ≠ [] → mineN st = I.total) ∧ x.peer_ok = decide ((levelsIn st).length = 5)
  coins : List.Forall₂ (fun (c : nunatak.proof.Coin nunatak.field.Gf256) (y : (GF × GF) × ℕ) => match c with
    | .Weights seed => y.2 = 0 ∧ bytes seed.val = fieldBytes y.1.1
    | .Point z => y.2 ≠ 0 ∧ gf z = y.1.1
    | .Oracle .. => False) x.own_coins.val (coinsIn st).zipIdx
  prover : match x.prover with
    | none => levelsOut st = 0 ∧ coinsOut st = 0 ∧ x.verifier = none
    | some y => theirsN st = I.total ∧ ∃ u v, Check.tab Check.gfReading u = (I.firstTables P st).2.1 ∧
        Check.tab Check.gfReading v = (I.secondTables st I.me).2.1 ∧
        Check.ProverAt y (I.firstTables P st).1 u v (ownCoins S I st) (levelsOut st)
  verifier : x.prover.isSome → match x.verifier with
    | none => (levelsIn st).length = 5
    | some y => (levelsIn st).length < 5 ∧ ∃ v l, Check.tab Check.gfReading v = (I.secondTables st I.other).2.1 ∧
        Check.tab Check.gfReading l = (I.secondTables st I.other).2.2 ∧
        Check.SideAt y.side false (I.secondTables st I.other).1 v l (peerCoins S I) (Check.given₂
          (I.secondTables st I.other).1.sum fun i => Check.Field.vals gfField ((levelsIn st).getD i 0)) (levelsIn st).length
  streams : (∃ f, Draws ((I.seedD I.sid).proof I.me) f ∧
      Mldsa.Gives x.with_v1 f (32 * Check.used (signerSlots I.rq.plan) (levelsOut st))) ∧
    (∃ f, Draws ((I.seedC I.sid).proof I.me) f ∧ Mldsa.Gives x.with_v2 f (if levelsOut st = 5 then 32 else 0)) ∧
    ∃ f, Draws ((I.seedC I.sid).proof I.other) f ∧ Mldsa.Gives x.with_p f (if (levelsIn st).length = 5 then 32 else 0)
/-- The transcript, the counts of bodies and the ends. The signers take turns until both have ended. -/
structure Linked (x : nunatak.engine.Signer) : Prop where
  transcript : bytes x.transcript.val = told S I P st ∧
    x.transcript.val.length ≤ 384 + 2 ^ 19 * (st.mine.length + st.theirs.length)
  normal : NormalRun I.rq.plan (I.transcript 0 st.mine st.theirs).2
  counts : x.count_sent.val = st.mine.length ∧ x.count_got.val = st.theirs.length ∧ st.theirs.length ≤ 1024 ∧
    (st.mine.length + I.me.val = st.theirs.length + 1 ∨ st.delivered ∧ st.mine.length ≤ st.theirs.length + 1)
  flags : x.swapped = decide (st.theirs ≠ []) ∧ x.ended = decide (Ended st.mine) ∧ x.peer_ended = decide (Ended st.theirs) ∧
    (Ended st.mine → levelsOut st = 5 ∧ (levelsIn st).length = 5 ∧ st.theirs ≠ [])
/-- **The relation** between a signer that waits for the other's next body and the state of the model's run. -/
structure SignerAt (x : nunatak.engine.Signer) : Prop where
  fixed : Fixed S I P x
  adding : Adding I P st x
  ahead : mineN st = min (theirsN st + 1) I.total ∨ st.mine = [] ∧ st.theirs = []
  proving : Proving S I P st x
  begun : (theirsN st = I.total → x.prover.isSome) ∧ levelsOut st = (coinsIn st).length
  linked : Linked S I P st x
  run : st.part = some P ∧ st.failed = false ∧ x.failed = false

/-! ## The claims -/

/-- **The calls of a signer**, on all bytes under 2^30. -/
structure Exchanges [nunatak.Ext] (x : nunatak.engine.Signer) : Prop where
  exchange : ∀ y : Slice U8, y.val.length < 2 ^ 30 → nunatak.engine.Signer.exchange x y ⦃ r x' =>
    match step S I P st (bytes y.val) with
    | .error e => r = .Err e ∧ x'.failed = true
    | .ok (out, st') => ∃ z, r = .Ok z ∧ z.map (bytes ·.val) = out ∧ SignerAt S I P st' x' ∧ x'.tags = x.tags ⦄
  finished : nunatak.engine.Signer.finished x ⦃ b => b = decide st.delivered ⦄
  awaits : nunatak.engine.Signer.awaits_reply x ⦃ b => b = decide (¬ st.delivered) ⦄
  /-- A delivered batch gives the model's rounding of each fresh nonce and masked high bits of each attempt. -/
  prepared : nunatak.engine.Signer.prepared x ⦃ r => if st.delivered then ∃ y, r = .Ok y ∧ y.sid = x.sid ∧ y.plan = x.plan ∧
      y.tags = x.tags ∧ y.rounding.val.length = I.rq.plan.fresh ∧ y.masked.val.length = I.rq.plan.attempts.length ∧
      (∀ k, ∀ g ∈ y.rounding.val[k]?, Below 8 g.val (I.gFresh st (toCap k))) ∧
      ∀ a, ∀ w ∈ y.masked.val[a]?, Below 16 w.val (I.w1Hat st (toCap a))
    else r = .Err .Order ⦄
def Signs : Prop := Words64 → ∀ [nunatak.Ext] S I P st x, Serves S I → SignerAt S I P st x → Exchanges S I P st x
/-- Once exchange has refused, it gives Order and leaves the signer as it was, prepared gives Order, and finished gives false. -/
def Stays : Prop := ∀ [nunatak.Ext] (x : nunatak.engine.Signer) y, x.failed = true →
  nunatak.engine.Signer.exchange x y = ok (.Err .Order, x) ∧ nunatak.engine.Signer.finished x = ok false ∧
  nunatak.engine.Signer.prepared x = ok (.Err .Order)
/-- The keys and kept roundings from which a signer begins the run of I. -/
structure Starts (keys : nunatak.engine.Keys) (old : List (alloc.vec.Vec U8)) : Prop where
  tr : bytes keys.tr.val = S.tr ∧ I.sid = S.ans (.sid I.rq) ∧ I.rq.plan.Ok
  keys : keys.party.val = (I.rq.plan.roles (roleOf I.me)).val ∧ IsMat keys.a I.A ∧
    bytes (keys.pair.val[(I.rq.plan.roles (lacking (pieceOf I.me))).val]!).val = S.own ∧
    bytes (keys.pair.val[(I.rq.plan.roles 0).val]!).val = S.common
  old : old.length = I.rq.plan.old.length ∧ ∀ i, ∀ g ∈ old[i]?, Below 8 g.val (I.gOld (I.rq.plan.fresh + i))
  once : I.rq.plan.old.Nodup
/-- The dealer's part for the signer in the bytes y: its MAC must hold, and then the pad comes off (Real's RAsk.part). It has
the length of the plan's part and tags in range. -/
def partIn (y : Bytes) : Except Abort (Got × Bytes) :=
  let seed := I.seedD I.sid
  let p := I.rq.plan
  let n := if I.me = 0 then oneLen p else twoLen p
  let x : Got := if I.me = 0 then .inl (oneOf p y) else .inr (twoOf p y)
  let P : Got := match x with
    | .inl z => .inl ((z - seed.padOne).restrict I.rq)
    | .inr z => .inr ((z - seed.padTwo (toCount p.fresh) (toCount p.attempts.length)).restrict I.rq)
  if y.length < 32 then .error .Malformed
  else if y.length ≠ n + 32 then
    if y.drop (y.length - 32) ≠ .ofFn (S.mac (b32Bytes seed.linkMac) (lab "dealer") (y.take (y.length - 32))) then .error .Mac
    else .error .Malformed
  else if y.drop n ≠ b32Bytes (S.ans (.mac seed.linkMac (match x with | .inl z => .one z | .inr z => .two z))) then .error .Mac
  else if (Part.tags gfField etaMac P).isNone then .error .Malformed else .ok (P, y.take n)
/-- The bytes z are the signer's tags for signing in its part. -/
def HoldsTags (z : Bytes) : Prop := z.length = 6912 + 86 * I.rq.plan.attempts.length ∧
  (tailOf I.rq.plan.attempts.length (List.replicate 224 0 ++ z) 0).2.2 = match P with
    | .inl p => p.2.2.2 | .inr p => p.2.2.2.2
/-- **The start of a run.** E₁ takes its part and sends its first body after the part for E₂, which it carries. E₂ takes its
part and E₁'s first body, and answers. -/
structure Opens [nunatak.Ext] (keys : nunatak.engine.Keys) (old : alloc.vec.Vec (alloc.vec.Vec U8)) : Prop where
  first : I.me = 0 → ∀ rq y w : Slice U8, bytes rq.val = requestBytes S.tr I.rq → y.val.length < 2 ^ 30 → w.val.length < 2 ^ 30 →
    nunatak.engine.open_first keys rq old y w ⦃ r => match partIn S I (bytes y.val) with
      | .error e => r = .Err e
      | .ok (P, _) =>
        let out := sent S I P ⟨some P, [], [], false⟩ (val S.ans (I.nextBody P ⟨some P, [], [], false⟩))
        ∃ x z, r = .Ok (x, z) ∧ bytes z.val = le 4 w.val.length ++ bytes w.val ++ out.1 ∧ SignerAt S I P out.2 x ∧
          HoldsTags I P (bytes x.tags.val) ⦄
  second : I.me = 1 → ∀ plan n₁ n₂ (y : Slice U8), IsPlan plan I.rq.plan → bytes n₁.val = b32Bytes I.rq.n₁ →
    bytes n₂.val = b32Bytes I.rq.n₂ → y.val.length < 2 ^ 30 → nunatak.engine.open_second keys plan n₁ n₂ old y ⦃ r =>
      match (do let n ← cut 4; let part ← cut (number n); pure part : Reader Bytes) (bytes y.val) with
      | .error e => r = .Err e
      | .ok (part, rest) => match (do
          let (P, _) ← partIn S I part
          let (out, st) ← step S I P ⟨some P, [], [], false⟩ rest
          pure (P, out, st) : Except Abort (Got × Option Bytes × St)) with
        | .error e => r = .Err e
        | .ok (P, out, st) => ∃ x z, r = .Ok (x, z) ∧ out = some (bytes z.val) ∧ SignerAt S I P st x ∧
            HoldsTags I P (bytes x.tags.val) ⦄
def Begun : Prop := Words64 → ∀ [nunatak.Ext] S I keys old, Serves S I → Starts S I keys old.val → Opens S I keys old
/-- **Round 0, the tags on a request, and the refusals of the start.** -/
structure Rounds [nunatak.Ext] : Prop where
  begin : ∀ r p n, IsPlan r p → p.Ok → nunatak.engine.begin r n ⦃ y => bytes y.val = planBytes p ++ bytes n.val ⦄
  readBegin : ∀ y : Slice U8, y.val.length < 2 ^ 30 → nunatak.engine.read_begin y ⦃ r => match r with
    | .Ok (r, n) => ∃ p, IsPlan r p ∧ p.Ok ∧ bytes y.val = planBytes p ++ bytes n.val
    | .Err e => e = .Malformed ∧ ∀ (p : Plan) (n : Bytes), p.Ok → p.old.Nodup → n.length = 32 → bytes y.val ≠ planBytes p ++ n ⦄
  tag : ∀ k sid (first : Bool) s seed i, Seeded (bytes k.val) seed → bytes sid.val = b64Bytes s → first = decide (i = 0) →
    nunatak.engine.request_tag k sid first ⦃ t => bytes t.val = b32Bytes ((seed s).requestTag i) ⦄
  noRequest : ∀ keys (x : Slice U8) old y w, x.val.length < 2 ^ 30 →
    (∀ rq : Request, rq.plan.Ok → rq.plan.old.Nodup → bytes x.val ≠ requestBytes (bytes keys.tr.val) rq) →
    nunatak.engine.open_first keys x old y w = ok (.Err .Malformed)
  notFirst : ∀ keys (x : Slice U8) old y w (rq : Request), rq.plan.Ok → rq.plan.old.Nodup →
    bytes x.val = requestBytes (bytes keys.tr.val) rq →
    keys.party.val ≠ (rq.plan.roles 1).val ∨ old.val.length ≠ rq.plan.old.length →
    nunatak.engine.open_first keys x old y w = ok (.Err .Order)
  notSecond : ∀ keys plan n₁ n₂ old y, keys.party ≠ plan.roles.second ∨ old.val.length ≠ plan.old.val.length →
    nunatak.engine.open_second keys plan n₁ n₂ old y = ok (.Err .Order)
def Rounded : Prop := Words64 → ∀ [nunatak.Ext], Rounds
/-- val is the model's law under fixed answers, and the parts that bytes name are restricted to the plan, as Real takes them. -/
def Valued : Prop := (∀ ans (I : In) P st, (∀ b, fixed ans (I.take P st b) = .pure (val ans (I.take P st b))) ∧
    fixed ans (I.nextBody P st) = .pure (val ans (I.nextBody P st)) ∧ fixed ans (I.digests P) = .pure (val ans (I.digests P))) ∧
  ∀ (rq : Request) y, (oneOf rq.plan y).restrict rq = oneOf rq.plan y ∧ (twoOf rq.plan y).restrict rq = twoOf rq.plan y
/-- A signer reads its seeds at the batch's name and at the names of the plan's old nonces alone. -/
def Local : Prop := ∀ (I : In) (seedD seedC : Sid → Seed gfField etaMac),
  (∀ s, s = I.sid ∨ s ∈ I.rq.plan.old.map (·.1) → seedD s = I.seedD s ∧ seedC s = I.seedC s) →
  let I' : In := { I with seedD := seedD, seedC := seedC }
  ∀ P st, I'.take P st = I.take P st ∧ I'.nextBody P st = I.nextBody P st ∧ I'.digests P = I.digests P ∧
    I'.gFresh st = I.gFresh st ∧ I'.w1Hat st = I.w1Hat st
/-- The model's next body is normal at its place, from any state, so the bytes that a signer sends name it. -/
def Normals : Prop := ∀ ans (I : In) P st, I.rq.plan.Ok → Normal I.rq.plan (atMine I st) (val ans (I.nextBody P st)) ∧
  ∀ k < 5, levelCount I.rq.plan k ≤ 128
/-- **The model's signer.** From a state that a signer holds and that is not delivered, the plain body y passes the crate's
checks exactly when it names a body that Inputs.take takes, with the same reply and next state. -/
def Takes : Prop := ∀ S I P st x (y : Bytes), SignerAt S I P st x → ¬ st.delivered → ∀ b out,
  ((readBody S I P st).run' y = .ok b ∧ reply S I P { st with theirs := st.theirs ++ [b] } = .ok out) ↔
    bodyAt I.rq.plan (atTheirs I st) y = some b ∧ ∃ d, val S.ans (I.take P st b) =
      (some (out, d), { st with theirs := st.theirs ++ [b], mine := st.mine ++ out.toList })

/-! ## The byte game -/

/-- The crate's bytes of a body at a place, and the body that bytes name there. -/
def encAt (p : Plan) (_ : Signer) (a : Wire.Place) : Body gfField → Bytes := bodyBytes gfEnc p ⟨a.1, a.2, levelCount p⟩
def decAt (p : Plan) (_ : Signer) (a : Wire.Place) : Bytes → Option (Body gfField) := bodyAt p ⟨a.1, a.2, levelCount p⟩
/-- The length of a pad in the byte game. Each body is shorter. -/
abbrev padLen : ℕ := 2 ^ 20
/-- **The crate's bytes are a code** of the byte game. -/
def Coded : Prop := Function.Injective b64Bytes ∧ (∀ g, (b64Bytes g).length = 64) ∧ (∀ p i a, decAt p i a [] = none) ∧
  ∀ (I : In) (P : Got) (st : St), I.rq.plan.Ok → Leaves (fun b =>
    let e := encAt I.rq.plan I.me (Wire.placeAfter st.mine)
    decAt I.rq.plan I.me (Wire.placeAfter st.mine) (e b) = some b ∧ (e b).length = (e b.shape).length ∧ (e b).length + 32 ≤ padLen)
    (I.nextBody P st)
def crateCode (h : Coded) : Wire.Code gfField etaMac padLen := ⟨encAt, decAt, b64Bytes, h.1, h.2.1, h.2.2.1, h.2.2.2⟩
/-- The names of pads, the MACs of bodies and the pads are those of the byte game's oracles gh and records pads. -/
structure Links (gh : (y : Wire.Hash) → y.Reply) (pads : Sid → Wire.Pads padLen) : Prop where
  padName : ∀ T, S.padName (b64Bytes I.sid) T = b64Bytes (gh (.name I.sid T))
  mac : ∀ k i x, S.mac (b32Bytes k) (labelOf "body" i) x = gh (.mac k i x)
  pad : ∀ s i (n : Fin 1025) (j : Fin padLen), S.pad (b64Bytes s) i n.val j.val = pads s i n j
/-- The link of the run at the state st. -/
def linkAt : View gfField := ⟨I.sid, I.me, I.rq.plan, val S.ans (I.digests P), st.mine, st.theirs, true⟩
/-- **step is the byte game's call**: unwrap, then Inputs.take, then wrap of the reply. The first body of E₁ is wrapped alike. -/
def Wired : Prop := ∀ (h : Coded) S I P st gh pads, Links S I gh pads →
  let hash (y : Wire.Hash) : Prog Empty (fun e => e.elim) y.Reply := pure (gh y)
  let pad (s i n) : Prog Empty (fun e => e.elim) (Fin padLen → Fin 256) := pure (pads s i n)
  let k := (I.seedC I.sid).exchangeMac
  (∀ b, st.mine.length + I.me.val = st.theirs.length → st.mine.length ≤ 1024 → (sent S I P st b).1.length ≤ padLen →
    Wire.wrap (crateCode h) hash k pad (linkAt S I P st) b = pure (sent S I P st b).1) ∧
  ∀ x (y : Bytes), SignerAt S I P st x → ¬ st.delivered →
    ∃ o, Wire.unwrap (crateCode h) hash k pad (linkAt S I P st) y = pure o ∧ match o with
      | none => ∃ e, step S I P st y = .error e
      | some b => match val S.ans (I.take P st b) with
        | (none, _) => ∃ e, step S I P st y = .error e
        | (some (out, d), st') => d = decide st'.delivered ∧ step S I P st y =
            .ok (out.map fun b' => (sent S I P { st with theirs := st.theirs ++ [b] } b').1, st')

end Refine.Nunatak.Engine.Exchange
