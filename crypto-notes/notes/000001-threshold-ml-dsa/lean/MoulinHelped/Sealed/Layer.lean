import MoulinHelped.Sealed.Party
import MoulinMajority.Model.Bytes.Encoding
import MoulinHelped.Model.KeyOnly
/-! # Helped Moulin under the sealed layer: batches, the deposit and online phases

This file writes section 15 of specs/moulin-majority.md for the batches of helped Moulin, plain and packed, with the
deposit and with online phases of four and of six rounds. It is `MoulinMajority/Sealed/Layer` with the changes below. What the header of
that file lists as ideal, left out, given to the adversary or different in the code holds here, but for its words on the deposit
and on online phases in the clear, which hold for six rounds alone. `Sealed/Keys` runs key generation and resharing under the layer.

The holders tag after round 18. The deposit is the last sealed round among them: a helper seals its term, a signer an empty message,
both add the hashes of expected tags, and no reply follows. Its pad reads a hash of the identifier and the key less its mask. The
first hash of a phase covers its kind. A helper opens a six-round phase with no approval. In four rounds each message lies under the
pad of its context. The first context is the first hash, and each later one hashes the context before, public values and the sum. A
signer keeps its share of its own verdict, tests it before round 4, and sends zeros if it fails. The good party is a signer, so beside
T - 1 corrupt signers the one honest signer bears no hit.

Ideal, left out or different. A pad is one uniform stream for both fields. A later context hashes the challenges (round 2) or the test
values (rounds 3 and 4) and the key less its mask, where the specification lists the coefficients of cc*, the admitted cells and the
key less its mask in round 2 alone; with equal builds all follow from the chain and H. A sum is cut to its length, where the code
refuses it. A sum that comes after round 4, or a reply after round 6 of a six-round phase, is a step that sends nothing, so it counts as a hit at a copy. The code hashes the
context of the deposit and the later contexts under one label, with two parts and three. A helper erases nothing that it keeps. The
rule for the kind of phase is the adversary's. -/
noncomputable section
namespace MoulinHelped.Sealed
open Classical Finset Function Common Common.Threshold
open MoulinMajority MoulinHelped.Sessions
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {V α : Type}

/-- A view tag, a tag on failed, or a sum of such tags. -/
abbrev Mark := Fin 48 → Fin 256
/-- The hash that binds a seed or a run key. -/
abbrev Bind := Fin 192 → Fin 256
/-- The period and the bytes of the source. -/
abbrev Source := ℕ × Dig
/-- The eight streams of a dither. -/
abbrev Eight := Fin 8 → Stream
inductive Label | view | failed
/-- The sum of tags, bit by bit. -/
def total (l : List Mark) : Mark := l.foldr (fun a b k => a k ^^^ b k) 0
/-- The bytes m under the stream s. -/
def under (s : Stream) (m : Bytes) : Bytes := m.mapIdx fun k b => b ^^^ nth s k

/-- The inputs of hashes that name something: the identifier, the transcript hash of a batch, the start and the steps of an
online phase, the context of the deposit, the contexts of four rounds with the public values that the next step uses, and a
private part with its sum of tags. -/
inductive Hashed (G : Setup)
  | rid (t : Task G) (nonces : Party G → Dig) | view (th : Dig) (r : Broadcast G) (list : Party G → Dig)
  | opening (th : Dig) (fast : Bool) (ts : List ℕ) (msg : Bytes) | next (th : Dig) (r : Broadcast G)
  | deposit (rid : Dig) (masked : ℕ → Moulin.Fp) | context (v : Dig) (step : Step) (masked : ℕ → Moulin.Fp) (sum : Vals)
  | part (handed : Bool → Party G → Vals) (tags : Party G → Mac) (sum : Option Mark)
/-- The stream of a pad, in both fields. -/
abbrev Lane := Fin (2 ^ 21) → Twin
instance : Fintype Lane := have : Finite Twin := inferInstance; .ofFinite _
/-- The uses of a pair key: a run key, a tag from a to b on an entry, a view tag or a tag on failed, and a pad on a context. -/
inductive Keyed (G : Setup)
  | run (rid : Dig) (p : Party G × Party G) | echo (a b : Party G) (th : Dig) (e : Vals) | mark (l : Label) (a b : Party G) (v : Dig)
  | pad (v : Dig) (p : Party G × Party G)
abbrev Keyed.Ans : Keyed G → Type | run .. => Dig | echo .. => Mac | mark .. => Mark | pad .. => Lane
/-- The points of Hash, PRF and XOF. -/
inductive Point (G : Setup)
  | hash (x : Hashed G) | keyed (k : Dig) (u : Keyed G)
  | draw (hedge : Dig) (s : Source) | nonce (dr : Dig) (i : Party G) (period : ℕ) | secret (dr : Dig) (i : Party G) (period : ℕ)
  | seeds (sv th : Dig) (i : Party G) | streams (rk : Dig) (a b : Party G) | bindKey (rk rid : Dig) (p : Party G × Party G)
  | bindSeed (seed nonce : Dig) (i : Party G) (c : Fin 64) | dither (seed rid salt : Dig) (i : Party G) (c : Fin 64)
  | markHash (v : Dig) (a b : Party G) (y : Mark) | cover (l : Label) (sum : Mark) (v : Dig) (i : Party G)
abbrev Point.Ans : Point G → Type
  | keyed _ u => u.Ans | seeds .. => Fin 64 → Dig | streams .. => PairStreams | bindKey .. | bindSeed .. => Bind
  | dither .. => Eight | cover .. => Stream | _ => Dig
instance : Fintype Stream := .ofFinite _
def Keyed.law : (u : Keyed G) → PMF u.Ans | run .. => unif _ | echo .. => unif _ | mark .. => unif _ | pad .. => unif _
def Point.law : (x : Point G) → PMF x.Ans
  | keyed _ u => u.law | dither .. => unif _
  | hash _ => unif _ | draw .. => unif _ | nonce .. => unif _ | secret .. => unif _ | seeds .. => unif _ | streams .. => unif _
  | bindKey .. => unif _ | bindSeed .. => unif _ | markHash .. => unif _ | cover .. => unif _
/-- H, ExpandA and the hash of the tie weights, and the oracle of this file. -/
abbrev Oracle (G : Setup) := Ora ⊕ Point G
abbrev Oracle.Ans (G : Setup) : Oracle G → Type := Two Ora.Ans Point.Ans
def Oracle.law (G : Setup) : (z : Oracle G) → PMF (Oracle.Ans G z) := laws Ora.law Point.law

/-! ## What a process asks of its keys -/
/-- A sealed message: the tags for the other parties, the hashes of the expected tags in a last message, and the bytes under the stream. -/
abbrev Closed := List Mark × List Dig × Bytes
/-- Calls of oracles; the nonce and the seeds of a draw; a run key; a tag and its test; sealing among the parties s on the hash
v; the test of a sum; the test of one handed tag; the pad of the deposit in the session rid; a message of four rounds under its pad,
with n values, where own says that the round holds verdicts; and Verdict on such a message and the sum y. -/
inductive Want (G : Setup)
  | ora (z : Ora) | hash (x : Hashed G) | pub (x : Point G) | nonce (s : Source) | seeds (s : Source) (th : Dig)
  | runKey (j : Party G) (rid : Dig) | tag (j : Party G) (th : Dig) (e : Vals) | check (j : Party G) (th : Dig) (e : Vals) (y : Mac)
  | close (l : Label) (v : Dig) (s : Finset (Party G)) (last : Bool) (m : Bytes)
  | due (v : Dig) (s : Finset (Party G)) (sum : Mark) | expects (v : Dig) (j : Party G) (y : Mark)
  | deposit (rid v : Dig) (s : Finset (Party G)) | padded (v : Dig) (s : Finset (Party G)) (n : ℕ × ℕ) (own : Bool) (m : Vals)
  | verdict (v : Dig) (s : Finset (Party G)) (n : ℕ × ℕ) (m y : Vals)
abbrev Want.Ans : Want G → Type
  | ora z => z.Ans | pub x => x.Ans | seeds .. => Fin 64 → Dig | tag .. => Mac | close .. => Closed
  | check .. | due .. | expects .. | verdict .. => Bool | deposit .. | padded .. => Vals | _ => Dig
abbrev Steps (G : Setup) := Prog (Want G) Want.Ans
def want (x : Want G) : Steps G x.Ans := .ask x .ret
/-- The parties of s but i, in rising order. -/
def others (s : Finset (Party G)) (i : Party G) : List (Party G) := (s.erase i).sort (· ≤ ·)
/-- The pad of party i over s, from the streams of its pairs. -/
def padOf {Q : Type} {R : Q → Type} (i : Party G) (s : Finset (Party G)) (lane : Party G → Prog Q R Lane) : Prog Q R Vals :=
  List.sum <$> (others s i).mapM fun j => (fun y => if i < j then nth y else -nth y) <$> lane j
/-- Place k, below n.2, holds the verdict of party i when k modulo the size of s is the index of i in s. -/
def Owns (s : Finset (Party G)) (n : ℕ × ℕ) (i : Party G) (k : ℕ) : Prop := k < n.2 ∧ k % #s = (s.sort (· ≤ ·)).idxOf i
/-- The part of the padded message y that leaves: n values, with 0 at the places of the sender's own verdict. -/
def leaves (s : Finset (Party G)) (n : ℕ × ℕ) (own : Bool) (i : Party G) (y : Vals) : Vals :=
  cut n fun k => ((y k).1, if own ∧ Owns s n i k then 0 else (y k).2)
def at' (x : Point G) : Prog (Oracle G) (Oracle.Ans G) x.Ans := .ask (.inr x) .ret
/-- Party i answers from its pair keys, its hedge and the oracles. -/
def Want.real (i : Party G) (keys : Party G → Dig) (hedge : Dig) : (x : Want G) → Prog (Oracle G) (Oracle.Ans G) x.Ans
  | .ora z => .ask (.inl z) .ret
  | .hash x => at' (.hash x)
  | .pub x => at' x
  | .nonce s => do at' (.nonce (← at' (.draw hedge s)) i s.1)
  | .seeds s th => do at' (.seeds (← at' (.secret (← at' (.draw hedge s)) i s.1)) th i)
  | .runKey j rid => at' (.keyed (keys j) (.run rid (pairOf i j)))
  | .tag j th e => at' (.keyed (keys j) (.echo i j th e))
  | .check j th e y => (fun v => decide (y = v)) <$> at' (.keyed (keys j) (.echo j i th e))
  | .close l v s last m => do
    let give ← (others s i).mapM fun j => at' (.keyed (keys j) (.mark l i j v))
    let due ← (others s i).mapM fun j => at' (.keyed (keys j) (.mark l j i v))
    let hashes ← if last then ((others s i).zip due).mapM fun x => at' (.markHash v x.1 i x.2) else pure []
    pure (give, hashes, under (← at' (.cover l (total due) v i)) (List.replicate 48 0 ++ m))
  | .due v s sum => (fun l => decide (sum = total l)) <$> (others s i).mapM fun j => at' (.keyed (keys j) (.mark .view j i v))
  | .expects v j y => (fun v => decide (y = v)) <$> at' (.keyed (keys j) (.mark .view j i v))
  | .deposit _ v s => padOf i s fun j => at' (.keyed (keys j) (.pad v (pairOf i j)))
  | .padded v s n own m => (fun y => leaves s n own i (m + y)) <$> padOf i s fun j => at' (.keyed (keys j) (.pad v (pairOf i j)))
  | .verdict v s n m y => (fun w => decide (∀ k, Owns s n i k → (y k).2 + ((m + w) k).2 = 0)) <$>
      padOf i s fun j => at' (.keyed (keys j) (.pad v (pairOf i j)))

/-! ## A process -/
/-- An inner message of a sealed round: the message, the seeds that stand for its audited dithers, and its tags. -/
abbrev Inner (G : Setup) := Message G × (Fin 64 → Option Dig) × (Party G → Mac)
/-- The bytes of an inner message. Their number reads the task, the sender and the common parts so far. -/
structure Wire (G : Setup) where
  size : Task G → Party G → List (Broadcast G) → ℕ
  code : (t : Task G) → (i : Party G) → (past : List (Broadcast G)) → Inner G → Fin (size t i past) → Fin 256
  fits : ∀ t i past, 48 + size t i past ≤ 2 ^ 25
/-- A set-up, the threshold that requests name for each number of a key, and the bytes of inner messages. -/
structure Form (G : Setup) (V : Type) where (driver : Driver G V) (level : List KeyInfo → ℕ → ℕ) (wire : Wire G)
/-- The task, the draw and its nonce; the identifier, the hash after round 1 and the present hash; the common parts from round 2 on;
the number of steps under the identifier; the inner memory; for each online phase its first and its present hash or context; and
for each four-round phase its last message before the pad. -/
structure Proc (G : Setup) where
  (t : Task G) (source : Source) (nonce : Dig) (rid first th : Dig := 0) (past : List (Broadcast G) := []) (age : ℕ := 0)
  (live : Bool := true) (memory : Memory G := {}) (phase : ℕ → Dig × Dig := 0) (quick : ℕ → Option Vals := fun _ => none)
/-- What the network asks of a process: take the reply to round 1, a later reply of the batch, handed tags or End, open an online
phase of either kind, take the entries and tags of a reply in six rounds, or take the sum of a reply in four. -/
inductive Input (G : Setup) (V : Type)
  | first (nonces list : Party G → Dig)
  | reply (r : Broadcast G) (handed : Bool → Party G → Vals) (tags : Party G → Mac) (sum : Option Mark) (list : Party G → Dig)
  | handed (marks : Party G → Mark) | stop | sign (k : ℕ) (r : Request (types G V)) | online (k : ℕ) (l : Party G → Vals) (tags : Party G → Mac)
  | fast (k : ℕ) (r : Request (types G V)) | sum (k : ℕ) (y : Vals)
/-- Start process p on a task and a draw, copy a process, or give it an input. -/
inductive Order (G : Setup) (V : Type) | start (p : ℕ) (t : Task G) (s : Source) | copy (p p' : ℕ) | give (p : ℕ) (x : Input G V)
/-- Nothing, the nonce, the message of round 2 with the hashes of seeds and of run keys, a sealed message, a complaint, or a
message of six rounds with its tags, or a message of four rounds. -/
inductive Word (G : Setup)
  | nothing | nonce (u : Dig) | deal (b : Message G) (seeds keys : List Bind) | sealed (y : Closed) | complaint (j : Party G)
  | clear (b : Message G) (tags : Party G → Mac) | summed (y : Vals)
/-- The values at the parties of s, and 0 at the others. -/
def only {β : Type} [Zero β] (s : Finset (Party G)) (x : Party G → β) (j : Party G) : β := if j ∈ s then x j else 0
/-- The parties that tag the message formed after d replies: the holders alone after round 18. -/
def taggers (t : Task G) (d : ℕ) : Finset (Party G) := if 18 ≤ d then t.holders else t.parties
/-- The parties with which i has a run key that it binds and discloses. -/
def partners (t : Task G) (i : Party G) : List (Party G) := (others t.parties i).filter fun j => t.slots ≠ 0 ∨ i ∈ t.dealers ∨ j ∈ t.dealers
/-- The numbers of the seeds of party i. -/
def places (t : Task G) (i : Party G) : List (Fin 64) := if i ∈ t.rounders then (List.finRange 64).filter (·.1 < t.candidates) else []
variable (a : Proc G) (i : Party G)
/-- The number of replies that the batch has taken. -/
def Proc.depth : ℕ := if a.memory.batch.isSome then a.past.length + 1 else 0
/-- The batch or its load waits for a reply from round 2 on. -/
def Proc.waits : Bool := match a.memory.phases 0, a.memory.batch with
  | some b, _ => b.wait.isSome | none, some b => b.wait.isSome | none, none => false
def ready (m : Memory G) : Bool := (m.phases 0).any (·.result.join.isSome)
/-- The last message is the echo committed. -/
def commits (m : Memory G) : Bool := (m.phases 0).isNone && m.batch.any (·.log.head?.any (·.1.step matches .commit))
/-- The inner steps read streams under run keys, test tags on the hash old and make tags on the hash new. -/
def needs (rid old new : Dig) : (x : Need G) → Steps G x.Ans
  | .ora z => want (.ora z)
  | .stream _ j true => do want (.pub (.streams (← want (.runKey j rid)) i j))
  | .stream _ j false => do want (.pub (.streams (← want (.runKey j rid)) j i))
  | .tag _ j _ _ e => want (.tag j new e)
  | .check _ j _ _ e y => want (.check j old e y)
variable (D : Form G V) (l : Shares G)
/-- One inner step in run k, with the coins c. -/
def Proc.inner (c : Sessions.Coins G) (old new : Dig) (k : ℕ) (x : Command (types G V) ⊕ In G) : Steps G (Out G × Memory G) :=
  (step D.level i l c a.memory k x).via (needs i a.rid old new)
/-- The process drops the batch. -/
def Proc.drop (w : Word G) : Steps G (Option (Word G × Proc G)) := pure (some (w, { a with live := false }))
/-- The reply to round 1. The party tests its hash and its nonce, forms the identifier, and sends its deal in the clear. -/
def Proc.begin (nonces list : Party G → Dig) : Steps G (Option (Word G × Proc G)) := do
  if list i ≠ (← want (.hash (.part 0 0 none))) ∨ nonces i ≠ a.nonce then a.drop .nothing else
  let rid ← want (.hash (.rid a.t (only a.t.parties nonces))); let th ← want (.hash (.view rid {} (only a.t.parties list)))
  let a := { a with rid := rid, first := th, th := th }
  let y ← a.inner i D l 0 th th 0 (.inl (.other (.task a.t)))
  let seeds ← want (.seeds a.source th)
  let u ← (places a.t i).mapM fun c => want (.pub (.bindSeed (seeds c) a.nonce i c))
  let v ← (partners a.t i).mapM fun j => do want (.pub (.bindKey (← want (.runKey j rid)) rid (pairOf i j)))
  pure (some (match y.1.1 with | .sent b => .deal b u v | _ => .nothing, { a with memory := y.2 }))
/-- The dither of party i from eight streams. -/
def ditherAt (s : Eight) : Pair := ditherOf (G.roundingRow (G.committee i)) (nth s)
/-- The dithers of a rounding party, from its seeds and the first salt, on the reply to round 2. -/
def Proc.coins (salt : Dig) : Steps G (Sessions.Coins G) := if a.depth = 1 ∧ i ∈ a.t.rounders then do
    let seeds ← want (.seeds a.source a.first)
    (fun v _ => v) <$> each 64 fun c => ditherAt i <$> want (.pub (.dither (seeds c) a.rid salt i c))
  else pure 0
/-- The bytes of an inner message, with seeds in place of the audited dithers. -/
def Proc.bytes (b : Message G) (seeds : Fin 64 → Dig) (tags : Party G → Mac) : Bytes :=
  List.ofFn (D.wire.code a.t i a.past ({ b with seeds := fun _ => none }, fun c => (b.seeds c).map fun _ => seeds c, tags))
/-- The batch once it is ready: its run and its attempts. -/
def pool (m : Memory G) : Option (Phase G × ReadyBatch) := (m.phases 0).bind fun b => b.result.join.map (b, ·)
/-- The deposit. A holder keeps its term, a helper seals it, and a signer seals an empty message. No reply follows. -/
def Proc.deposit : Steps G (Option (Word G × Proc G)) := do
  let some (b, p) := pool a.memory | a.drop .nothing
  let pad ← want (.deposit a.rid (← want (.hash (.deposit a.rid p.maskedKey))) a.t.holders)
  let term := depositShare b.transcript.task i p (update b.own .pad pad)
  let z ← want (.close .view a.th (taggers a.t a.depth) true (a.bytes i D (if i ∈ a.t.signers then {} else { sum := term }) 0 0))
  pure (some (.sealed z, { a with memory.phases := update a.memory.phases 0 (some { b with own := update b.own .part term }) }))
/-- A reply of the batch from round 2 on. The party tests its hash, then the sum, then the inner reply. -/
def Proc.reply (r : Broadcast G) (handed : Bool → Party G → Vals) (tags : Party G → Mac) (sum : Option Mark) (list : Party G → Dig) :
    Steps G (Option (Word G × Proc G)) := do
  let s := taggers a.t a.depth
  if list i ≠ (← want (.hash (.part handed tags sum))) then a.drop .nothing else
  if ¬ (← if a.depth = 1 then pure sum.isNone else sum.elim (pure false) fun y => want (.due a.th s y)) ∨ r.request.1 ≠ [] then a.drop .nothing else
  let th ← want (.hash (.view a.th r (only s list)))
  let y ← a.inner i D l (← a.coins i r.sid) a.th th 0 (.inr (.reply r handed tags))
  let a := { a with th := th, past := r :: a.past, memory := y.2 }
  match y.1.1 with
  | .sent b => do
    let last := i ∉ a.t.holders ∧ commits a.memory
    let z ← want (.close .view th (taggers a.t a.depth) last (a.bytes i D b (← want (.seeds a.source a.first)) y.1.2))
    pure (some (.sealed z, { a with live := ¬ last }))
  | .complaint j => a.drop (.complaint j)
  | _ => a.deposit i D
/-- Handed tags. The party complains of the first party whose tag is not the expected one, and drops the batch. -/
def Proc.handed (marks : Party G → Mark) : Steps G (Option (Word G × Proc G)) := do
  let l := others (taggers a.t a.depth) i
  let ok ← l.mapM fun j => want (.expects a.th j (marks j))
  a.drop (((l.zip ok).find? (!·.2)).elim .nothing (.complaint ·.1))
/-- The bytes of a disclosure: the seeds, then the run keys. -/
def disclosure (seeds keys : List Dig) : Bytes := (seeds ++ keys).flatMap List.ofFn
/-- End. A party that has not sent committed seals its seeds and run keys under the tags on failed. -/
def Proc.stop : Steps G (Option (Word G × Proc G)) := if (a.memory.phases 0).isSome ∨ commits a.memory then pure none else do
  let seeds ← want (.seeds a.source a.first); let keys ← (partners a.t i).mapM fun j => want (.runKey j a.rid)
  a.drop (.sealed (← want (.close .failed a.rid a.t.parties true (disclosure ((places a.t i).map seeds) keys))))
/-- The word for an answer in an online phase. -/
def spoken (y : Out G) : Word G := match y.1 with | .sent b => .clear b y.2 | .complaint j => .complaint j | _ => .nothing
/-- A six-round phase opens. Its hash starts from that of the batch, the kind, the attempts and the message. -/
def Proc.sign (k : ℕ) (r : Request (types G V)) : Steps G (Option (Word G × Proc G)) := do
  let .attempts ts := r.aux | pure none
  let th ← want (.hash (.opening a.th false ts r.msg))
  let y ← a.inner i D l 0 th th (k + 1) (.inl (.sign r))
  pure (if y.1.1 matches .sent _ then some (spoken y.1, { a with memory := y.2, phase := update a.phase k (th, th) }) else none)
/-- The reply that the entries x form, after the step s: a list in the common part, entries in the private part, or nothing. -/
def formed (s : Outgoing G OutputShares) (x : Party G → Vals) : Broadcast G × (Bool → Party G → Vals) :=
  if s.spread then ({}, fun b => if b then 0 else x) else if s.lists then ({ list := x }, 0) else ({}, 0)
/-- A reply in a six-round phase. It holds entries and tags alone. -/
def Proc.online (k : ℕ) (x : Party G → Vals) (tags : Party G → Mac) : Steps G (Option (Word G × Proc G)) := do
  let some b := a.memory.phases (k + 1) | pure none
  let (some _, some (s, _)) := (b.wait, b.log.head?) | pure none
  let (r, handed) := formed s (only a.t.holders x)
  let th ← want (.hash (.next (a.phase k).2 r))
  let y ← a.inner i D l 0 (a.phase k).2 th (k + 1) (.inr (.reply r handed tags))
  pure (some (spoken y.1, { a with memory := y.2, phase := update a.phase k ((a.phase k).1, th) }))
/-- The number of values in a round of four, for the attempts ts. -/
def sizeOf (t : Task G) (ts : List ℕ) : Step → ℕ × ℕ
  | .w .. => (0, 1536 * ts.length)
  | .testValue c => let n := (ts.filter (c · ≠ none)).length; (n, 8 * n)
  | .accept v => let n := (ts.filter (v · ≠ none)).length; (4 * n, 8 * #t.signers * n)
  | .release v => (1280 * (ts.filter (v · ≠ none)).length, 0)
  | _ => 0
/-- The attempts of a phase. -/
def attemptsOf (b : Phase G) : List ℕ := ((b.transcript.past.find? (·.request.1 ≠ [])).getD {}).request.1
/-- The run b of four-round phase k sends the step f under the pad of the context v. -/
def Proc.padded (k : ℕ) (b : Phase G) (v : Dig) (f : Outgoing G OutputShares)
    (next : Broadcast G → (Party G → Vals) → PostCommit G (Option ReadyBatch)) : Steps G (Option (Word G × Proc G)) := do
  let m := (f.body (additiveShares b.transcript.task i b.own)).sum
  let y ← want (.padded v a.t.signers (sizeOf a.t (attemptsOf b) f.step) (f.step matches .accept _) m)
  pure (some (.summed y, { a with
    memory.phases := update a.memory.phases (k + 1) (some { b with wait := some next, log := (f, {}) :: b.log })
    phase := update a.phase k ((a.phase k).1, v), quick := update a.quick k (some m) }))
/-- A four-round phase opens at a signer. Its first context is its first hash. -/
def Proc.fast (k : ℕ) (r : Request (types G V)) : Steps G (Option (Word G × Proc G)) := do
  let (.attempts ts, some (b, p)) := (r.aux, pool a.memory) | pure none
  if ¬ Fresh D.level l a.memory (k + 1) b.transcript.task p.key p r ts then pure none else
  let v ← want (.hash (.opening a.th true ts r.msg))
  let .send f next ← (asked ((fun _ => none) <$> fastSigning b.transcript.task i p ts r.msg)).via (want <| .ora ·) | pure none
  let left : ReadyBatch := { p with image := fun τ => if τ ∈ ts then none else p.image τ }
  Proc.padded { a with memory.phases := update a.memory.phases 0 (some { b with result := some (some left) }), phase := update a.phase k (v, v) } i k
    ⟨i, ⟨b.transcript.task, { request := (ts, r.msg), fast := true } :: b.transcript.past⟩, b.own, [], none, none⟩ v f next
/-- A reply in a four-round phase. The next context covers the public values and the sum. Before round 4 the signer tests its
verdict, and sends zeros if it fails. -/
def Proc.sum (k : ℕ) (y : Vals) : Steps G (Option (Word G × Proc G)) := do
  let (some b, some m, some (_, p)) := (a.memory.phases (k + 1), a.quick k, pool a.memory) | pure none
  let (some next, some (s, _)) := (b.wait, b.log.head?) | pure none
  let n := sizeOf a.t (attemptsOf b) s.step; let y := cut n y
  let b := { b with transcript := ⟨b.transcript.task, { sum := y } :: b.transcript.past⟩, wait := none }
  let ends (w : Word G) := pure (some (w, { a with memory.phases := update a.memory.phases (k + 1) (some b) }))
  let .send f next ← (asked (next { sum := y } 0)).via (want <| .ora ·) | ends .nothing
  let ok ← if f.step matches .release _ then want (.verdict (a.phase k).2 a.t.signers n m y) else pure true
  if ¬ ok then ends (.summed 0) else
  a.padded i k b (← want (.hash (.context (a.phase k).2 f.step p.maskedKey y))) f next
/-- One input. A process that has dropped its batch refuses all, and so does one for which the input is out of turn, but for one reply after the last round of an online phase. -/
def Proc.take (armed : List (Request (types G V))) (x : Input G V) : Steps G (Option (Word G × Proc G)) :=
  if ¬ a.live then pure none else match x with
  | .first nonces list => if a.depth = 0 then a.begin i D l nonces list else pure none
  | .reply r handed tags sum list => if a.waits then a.reply i D l r handed tags sum list else pure none
  | .handed marks => if a.waits ∧ 2 ≤ a.depth then a.handed i marks else pure none
  | .stop => if a.waits then a.stop i else pure none
  | .sign k r => if ready a.memory ∧ (i ∈ a.t.signers → r ∈ armed) then a.sign i D l k r else pure none
  | .online k x tags => if (a.quick k).isNone then a.online i D l k x tags else pure none
  | .fast k r => if i ∈ a.t.signers ∧ r ∈ armed then a.fast i D l k r else pure none
  | .sum k y => a.sum i k y

/-! ## The scheme -/
/-- The approved requests and the processes of a machine. -/
structure Desk (G : Setup) (V : Type) where (armed : List (Request (types G V)) := []) (procs : ℕ → Option (Proc G) := fun _ => none)
/-- The word, and for a step under an identifier its task, the identifier and the number of the steps under this identifier before it in this process, a count that a copy takes over. -/
abbrev Said (G : Setup) := Word G × Option (Task G × Dig × ℕ)
/-- The tests on a task. -/
def Admits (t : Task G) : Prop := t.Ok ∧ t matches .batch .. ∧ i ∈ t.parties ∧ (share l t i).isSome
/-- One step of machine i. -/
def Desk.step (d : Desk G V) : Command (types G V) ⊕ Order G V → Steps G (Said G × Desk G V)
  | .inl (.sign r) => pure ((.nothing, none), { d with armed := r :: d.armed })
  | .inl _ => pure ((.nothing, none), d)
  | .inr (.start p t s) => if d.procs p = none ∧ Admits i l t then
      (fun u => ((.nonce u, none), { d with procs := update d.procs p (some { t := t, source := s, nonce := u }) })) <$> want (.nonce s)
    else pure ((.nothing, none), d)
  | .inr (.copy p p') => pure ((.nothing, none), if d.procs p' = none then { d with procs := update d.procs p' (d.procs p) } else d)
  | .inr (.give p x) => do
    let some a := d.procs p | pure ((.nothing, none), d)
    let some (w, b) ← a.take i D l d.armed x | pure ((.nothing, none), d)
    pure ((w, if b.depth = 0 then none else some (b.t, b.rid, a.age)),
      { d with procs := update d.procs p (some { b with age := if b.depth = 0 then 0 else a.age + 1 }) })
/-- What a machine stores: its shares, its pair keys and its hedge. -/
abbrev Store (G : Setup) := Shares G × (Party G → Dig) × Dig
/-- The scheme. The set-up plays the game of Probed/Model/Game and names the shares to keep, as in Sealed/Party. -/
@[reducible] def layered : Scheme (types G V) (Oracle G) (Oracle.Ans G) where
  In := Order G V
  Out := Said G
  State := Store G × Desk G V
  setup := do
    let ((v, keep), z) ← (D.driver.serve Sessions.core .init).via fun z => .ask (.inl z) .ret
    let K ← sample (unif (Party G × Party G → Dig)); let hedge ← sample (unif (Party G → Dig))
    let l := z.2.stored.filter (keep ·.2.1)
    pure ((l.map (·.2.1), v), fun i => ((mine l i, fun j => K (pairOf i j), hedge i), {}), ())
  card _ i := i
  given := Given D.level
  coins := .pure ()
  step i _ x _ s := onOracles ((fun y => ((y.1, []), s.1, y.2)) <$> (s.2.step i D s.1.1 x).via (Want.real i s.1.2.1 s.1.2.2))
  ideal _ _ x := x.elim
  verify _ k msg σ := (do KeyOnly.accepts hash 55 ⟨k.1, ← call (Ora.a k.1), k.2⟩ msg σ : X _).via fun z => .ask (.inl z) .ret

/-! ## The budget -/
variable {D} (w : Log (layered D))
/-- The numbers that the steps of party j under the identifier rid carry. -/
def ages (j : Party G) (rid : Dig) : List ℕ := w.events.filterMap fun
  | .step i _ _ (_, some (_, x, n)) _ => if i = j ∧ x = rid then some n else none
  | _ => none
/-- Party j is honest, and its steps under rid lie on one line: no two of them start from one state of the session, or from the
states of two runs with one nonce. -/
def Good (j : Party G) (rid : Dig) : Prop := ¬ w.Corrupt j ∧ (ages w j rid).Nodup
/-- Each session under which an honest party stepped has a good signer. -/
def Budget : Prop := ∀ i run x y t rid n notes, .step i run x (y, some (t, rid, n)) notes ∈ w.events → ∃ g ∈ t.signers, Good w g rid
/-- Static corruption. The claims add the bound of Setup.Ok on each committee: at most f corrupt parties of N, with f < T and 2 f < N. -/
def model (D : Form G V) : Model (layered D) := .static fun c => c.T - 1
/-- The chance of a forgery at a level, counted at approval, within the budget. -/
def forgery (D : Form G V) (level : Fin 5) (A : Threshold.Adversary (layered D) (Forgery (types G V))) : ℝ :=
  (model D).adv (.random (Oracle.law G)) G.corrupt (fun f g => do pure ((← (model D).unapproved level f g) ∧ Budget g.log)) A
end MoulinHelped.Sealed
