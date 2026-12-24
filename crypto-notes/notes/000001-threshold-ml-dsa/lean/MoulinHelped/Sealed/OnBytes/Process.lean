import MoulinHelped.Sealed.Party
import MoulinHelped.Model.Bytes.Encoding
import MoulinHelped.Model.KeyOnly
/-! # Helped Moulin under the sealed layer, on bytes: the process

The process of `Sealed/Layer`, where each input comes as bytes and each hash and tag reads bytes. A reply is cut into the inner reply,
the sum of tags and the list of hashes, and the inner reply is read by the forms of its round. The identifier covers the parts of the task
and the nonces. Each transcript hash covers the bytes of the common part, the first one too. The hash of a private part covers its bytes
with the sum. A tag covers the name of its echo and the bytes of the entry. The draw reads its purpose, and the audit is drawn from the
oracle. The context of the deposit covers the identifier and the key less its mask in slots. A request names its kind, and each later context
of four rounds covers the context before, the bytes of the public values that the signer uses, and the bytes of the sum.

A reply that cannot be read, handed tags or End out of turn end a batch that runs. A failed step of a phase, or a reply that it cannot read,
erases the ready batch. A failed verdict, or a phase with no attempt left, keeps it.

`Wire` leaves the formats open, and `OnBytes/Wire` fixes them. The oracle still has one kind of point for each label, which names
parties of the setup and answers with field elements under run keys and for pads: `OnBytes/Game` computes each point from Hash, XOF and PRF.
The set-up over ideal channels, the uniform pair keys and hedges, static corruption and the budget are those of `Sealed/Layer`.
`OnBytes/Game` lists the limits. -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes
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
/-- The purpose and the period in one number, whose low 64 bits are the period, and the bytes of the source. -/
abbrev Source := ℕ × Dig
/-- The eight streams of a dither. -/
abbrev Eight := Fin 8 → Stream
inductive Label | view | failed
/-- The sum of tags, bit by bit. -/
def total (l : List Mark) : Mark := l.foldr (fun a b k => a k ^^^ b k) 0
/-- The bytes m under the stream s. -/
def under (s : Stream) (m : Bytes) : Bytes := m.mapIdx fun k b => b ^^^ nth s k

/-- What a later context of four rounds reads beside the context before: the public values and the sum as bytes, whose lengths tell the number
of attempts with a challenge. -/
structure Told where (live : ℕ) (facts common : Bytes)
/-- The bytes that the hashes read: the parts of a task with the nonces, a common part with the list of hashes of private parts,
the start and the steps of an online phase, the context of the deposit, the later contexts of four rounds, and a private part that
ends with its sum of tags. -/
inductive Raw
  | rid (parts : List Bytes) (row : List Dig) | view (th : Dig) (common : Bytes) (row : List Dig)
  | opening (th : Dig) (fast : Bool) (ts : List ℕ) (msg : Bytes) | next (th : Dig) (common : List ℕ)
  | deposit (rid : Dig) (masked : Bytes) | context (v : Dig) (told : Told) | part (y : Bytes)
/-- The nonces by party, the parts of the task, and the nonces in a row. -/
structure Nonces (G : Setup) where (of : Party G → Dig) (parts : List Bytes) (row : List Dig)
instance : CoeFun (Nonces G) fun _ => Party G → Dig := ⟨Nonces.of⟩
/-- The hashes of private parts by party, the bytes of the common part, and the hashes in a row. -/
structure Listing (G : Setup) where (of : Party G → Dig) (common : Bytes) (row : List Dig)
instance : CoeFun (Listing G) fun _ => Party G → Dig := ⟨Listing.of⟩
/-- The sum of tags, the hash on which the party stood, the party, and the bytes of its private part with the sum. -/
structure Ending (G : Setup) where (sum : Option Mark) (th : Option Dig) (i : Party G) (bytes : Bytes)
/-- The input of a hash as the party has read it, beside its bytes. -/
inductive Hashed (G : Setup)
  | rid (t : Task G) (nonces : Nonces G) | view (th : Dig) (r : Broadcast G) (list : Listing G)
  | opening (th : Dig) (fast : Bool) (ts : List ℕ) (msg : Bytes) | next (th : Dig) (r : Broadcast G)
  | deposit (rid : Dig) (masked : Bytes) | context (v : Dig) (step : Step) (masked : ℕ → Moulin.Fp) (sum : Vals) (told : Told)
  | part (handed : Bool → Party G → Vals) (tags : Party G → Mac) (sum : Ending G)
/-- The hash reads the bytes alone. -/
def Hashed.raw : Hashed G → Raw
  | rid _ u => .rid u.parts u.row | view th _ u => .view th u.common u.row | opening th fast ts msg => .opening th fast ts msg
  | next th r => .next th r.aux | deposit v y => .deposit v y | context v _ _ _ z => .context v z | part _ _ u => .part u.bytes
/-- What a tag covers: the name of the echo and the bytes of the entry, or values that no such bytes give back. -/
abbrev Tagged := (Bytes × Bytes) ⊕ Vals
/-- The stream of a pad, in both fields. -/
abbrev Lane := Fin (2 ^ 21) → Twin
instance : Fintype Lane := have : Finite Twin := inferInstance; .ofFinite _
/-- The uses of a pair key: a run key, a tag from a to b on an entry, a view tag or a tag on failed, and a pad on a context. -/
inductive Keyed (G : Setup)
  | run (rid : Dig) (p : Party G × Party G) | echo (a b : Party G) (th : Dig) (e : Tagged) | mark (l : Label) (a b : Party G) (v : Dig)
  | pad (v : Dig) (p : Party G × Party G)
abbrev Keyed.Ans : Keyed G → Type | run .. => Dig | echo .. => Mac | mark .. => Mark | pad .. => Lane
/-- The points of Hash, PRF and XOF. -/
inductive Point (G : Setup)
  | hash (x : Raw) | keyed (k : Dig) (u : Keyed G)
  | draw (hedge : Dig) (s : Source) | nonce (dr : Dig) (i : Party G) (period : ℕ) | secret (dr : Dig) (i : Party G) (period : ℕ)
  | seeds (sv th : Dig) (i : Party G) | streams (rk : Dig) (a b : Party G) | bindKey (rk rid : Dig) (p : Party G × Party G)
  | bindSeed (seed nonce : Dig) (i : Party G) (c : Fin 64) | dither (seed rid salt : Dig) (i : Party G) (c : Fin 64)
  | markHash (v : Dig) (a b : Party G) (y : Mark) | cover (l : Label) (sum : Mark) (v : Dig) (i : Party G)
  | audit (rid : Dig) (word : Bytes)
abbrev Point.Ans : Point G → Type
  | keyed _ u => u.Ans | seeds .. => Fin 64 → Dig | streams .. => PairStreams | bindKey .. | bindSeed .. => Bind
  | dither .. => Eight | cover .. | audit .. => Stream | _ => Dig
instance : Fintype Stream := .ofFinite _
def Keyed.law : (u : Keyed G) → PMF u.Ans | run .. => unif _ | echo .. => unif _ | mark .. => unif _ | pad .. => unif _
def Point.law : (x : Point G) → PMF x.Ans
  | keyed _ u => u.law | dither .. => unif _
  | hash _ => unif _ | draw .. => unif _ | nonce .. => unif _ | secret .. => unif _ | seeds .. => unif _ | streams .. => unif _
  | bindKey .. => unif _ | bindSeed .. => unif _ | markHash .. => unif _ | cover .. => unif _ | audit .. => unif _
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
  | runKey (j : Party G) (rid : Dig) | tag (j : Party G) (th : Dig) (e : Tagged) | check (j : Party G) (th : Dig) (e : Tagged) (y : Mac)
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
  | .hash x => at' (.hash x.raw)
  | .pub x => at' x
  | .nonce s => do at' (.nonce (← at' (.draw hedge s)) i (s.1 % 2 ^ 64))
  | .seeds s th => do at' (.seeds (← at' (.secret (← at' (.draw hedge s)) i (s.1 % 2 ^ 64))) th i)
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
/-- The public part of a run: its transcript, and its last step with the senders of its echo and the kind of its entries. -/
structure Face (G : Setup) where
  (task : Task G := .keygen 0) (past : List (Broadcast G) := []) (step : Step := .other) (echo : Finset (Party G) := ∅) (lists spread : Bool := false)
/-- How bytes are written and read. size and code give an inner message, whose length reads the task, the sender and the common parts
so far. task reads the parts of a task on the public list of kept shares. nonces, word, common and own read a reply of the batch after
d replies: the nonces, the word under which the audit is drawn, the common part with the stream of the audit, and the private part of
a party beside its own last entry. tagged and untagged write and read what a tag covers. entries reads a reply in six rounds, listed and
unlisted write and read its list, and calm says that a phase may end on these entries with no fault. sum reads a reply in four rounds, and facts
writes the public values that a context covers. dealt and clear give the messages that leave unsealed. -/
structure Wire (G : Setup) where
  size : Task G → Party G → List (Broadcast G) → ℕ
  code : (t : Task G) → (i : Party G) → (past : List (Broadcast G)) → Inner G → Fin (size t i past) → Fin 256
  fits : ∀ t i past, 48 + size t i past ≤ 2 ^ 25
  task : List KeyInfo → List Bytes → Option (Task G)
  nonces : Task G → Bytes → Option (Party G → Dig)
  word : Task G → Bytes → Bytes
  common : Task G → ℕ → Dig → Stream → Bytes → Option (Broadcast G)
  own : Task G → ℕ → Party G → Vals → Bytes → Option ((Bool → Party G → Vals) × (Party G → Mac))
  tagged : Face G → Party G → Vals → Bytes × Bytes
  untagged : Bytes × Bytes → Vals
  entries : Face G → Party G → Vals → Bytes → Bytes → Option ((Party G → Vals) × (Party G → Mac))
  listed : Face G → (Party G → Vals) → Bytes
  unlisted : Task G → ℕ → Bytes → Party G → Vals
  calm : Face G → (Party G → Vals) → Bool
  sum : Face G → Party G → Bytes → Bytes → Option Vals
  facts : Task G → List ℕ → Step → (ℕ → Moulin.Fp) → Vals → Bytes
  dealt : Face G → Party G → Message G → Bytes → Bytes
  clear : Face G → Party G → Message G → (Party G → Mac) → Bytes
/-- What a tag of party j covers for the entry e. -/
def Wire.said (W : Wire G) (f : Face G) (j : Party G) (e : Vals) : Tagged :=
  if W.untagged (W.tagged f j e) = e then .inl (W.tagged f j e) else .inr e
/-- A set-up, the threshold that requests name for each number of a key, and the bytes of inner messages. -/
structure Form (G : Setup) (V : Type) where (driver : Driver G V) (level : List KeyInfo → ℕ → ℕ) (wire : Wire G)
/-- The task, the draw, its nonce and the parts of the task; the identifier, the hash after round 1 and the present hash; the common parts from round 2 on;
the number of steps under the identifier; the inner memory; for each online phase its first and its present hash or context; and
for each four-round phase its last message before the pad. -/
structure Proc (G : Setup) where
  (t : Task G) (source : Source) (nonce : Dig) (parts : List Bytes := []) (rid first th : Dig := 0) (past : List (Broadcast G) := []) (age : ℕ := 0)
  (live : Bool := true) (memory : Memory G := {}) (phase : ℕ → Dig × Dig := 0) (quick : ℕ → Option Vals := fun _ => none)
/-- An input as the process has read it: the reply to round 1, a later reply of the batch with the bytes of its private part, handed tags
or End, the opening of an online phase of either kind, the entries and tags of a reply in six rounds, or the sum of a reply in four. drop ends a
batch that runs, spoil a ready one, and pass is refused. -/
inductive Input (G : Setup) (V : Type)
  | first (nonces : Party G → Dig) (list : Listing G)
  | reply (r : Broadcast G) (handed : Bool → Party G → Vals) (tags : Party G → Mac) (sum : Option Mark) (list : Listing G) (own : Bytes)
  | handed (marks : Party G → Mark) | stop | sign (k : ℕ) (r : Request (types G V)) | online (k : ℕ) (l : Party G → Vals) (tags : Party G → Mac)
  | fast (k : ℕ) (r : Request (types G V)) | sum (k : ℕ) (y : Vals)
  | drop | spoil (k : ℕ) | pass
/-- What the network gives a process: a reply of the batch, handed tags, End, a request for phase k, or a reply in it. -/
inductive Feed | reply (y : Bytes) | handed (y : Bytes) | stop | sign (k : ℕ) (y : Bytes) | online (k : ℕ) (y : Bytes)
/-- Start process p on a task with its parts and a draw, copy a process, or feed it. give hands it an input that is read already: it
is a step of the proof, and a run with it wins nothing. -/
inductive Order (G : Setup) (V : Type)
  | start (p : ℕ) (t : Task G) (s : Source) (parts : List Bytes) | copy (p p' : ℕ) | give (p : ℕ) (x : Input G V) | feed (p : ℕ) (y : Feed)
/-- Nothing, the nonce, the message of round 2 with the hashes of seeds and of run keys, a sealed message, a complaint, a
message of six rounds with its tags, a message of four rounds, or the bytes of a message. -/
inductive Word (G : Setup)
  | nothing | nonce (u : Dig) | deal (b : Message G) (seeds keys : List Bind) | sealed (y : Closed) | complaint (j : Party G)
  | clear (b : Message G) (tags : Party G → Mac) | summed (y : Vals) | octets (m : Bytes)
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
def faceAt {H O Q β : Type} {R : Q → Type} (b : Run G H O Q R β) : Face G := match b.log.head? with
  | some (s, _) => ⟨b.transcript.task, b.transcript.past, s.step, s.echo, s.lists, s.spread⟩
  | none => { task := b.transcript.task, past := b.transcript.past }
/-- The public part of run k. -/
def faceOf (m : Memory G) (k : ℕ) : Face G := match m.phases k, m.batch with
  | some b, _ => faceAt b | none, some b => if k = 0 then faceAt b else {} | none, none => {}
variable (D : Form G V) (l : Shares G)
/-- The inner steps read streams under run keys, and test tags on the hash old as the run f names them. -/
def needs (rid old : Dig) (f : Face G) : (x : Need G) → Steps G x.Ans
  | .ora z => want (.ora z)
  | .stream _ j true => do want (.pub (.streams (← want (.runKey j rid)) i j))
  | .stream _ j false => do want (.pub (.streams (← want (.runKey j rid)) j i))
  | .tag .. => pure 0
  | .check _ j _ _ e y => want (.check j old (D.wire.said f j e) y)
/-- One inner step in run k, with the coins c. The tags on the hash new come last. -/
def Proc.inner (c : Sessions.Coins G) (old new : Dig) (k : ℕ) (x : Command (types G V) ⊕ In G) : Steps G (Out G × Memory G) := do
  let y ← (step D.level i l c a.memory k x).via (needs i D a.rid old (faceOf a.memory k)); let f := faceOf y.2 k
  let tags ← match y.1.1 with
    | .sent b => if i ∈ f.echo then each G.n fun j => want (.tag j new (D.wire.said f i (b.entry j))) else pure 0
    | _ => pure 0
  pure ((y.1.1, tags), y.2)
/-- The process drops the batch. -/
def Proc.drop (w : Word G) : Steps G (Option (Word G × Proc G)) := pure (some (w, { a with live := false }))
/-- The reply to round 1. The party tests its hash and its nonce, forms the identifier, and sends its deal in the clear. -/
def Proc.begin (nonces : Party G → Dig) (list : Listing G) : Steps G (Option (Word G × Proc G)) := do
  if list i ≠ (← want (.hash (.part 0 0 ⟨none, none, i, []⟩))) ∨ nonces i ≠ a.nonce then a.drop .nothing else
  let rid ← want (.hash (.rid a.t ⟨only a.t.parties nonces, a.parts, (a.t.parties.sort (· ≤ ·)).map nonces⟩))
  let th ← want (.hash (.view rid {} { list with of := only a.t.parties list }))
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
/-- The key less its mask, in slots. -/
def slotted (d : ℕ → Moulin.Fp) : Bytes := pack [(false, 2816)] (ofP fun n => slot d (n / 256) (n % 256))
/-- The deposit. A holder keeps its term, a helper seals it, and a signer seals an empty message. No reply follows. -/
def Proc.deposit : Steps G (Option (Word G × Proc G)) := do
  let some (b, p) := pool a.memory | a.drop .nothing
  let pad ← want (.deposit a.rid (← want (.hash (.deposit a.rid (slotted p.maskedKey)))) a.t.holders)
  let term := depositShare b.transcript.task i p (update b.own .pad pad)
  let z ← want (.close .view a.th (taggers a.t a.depth) true (a.bytes i D (if i ∈ a.t.signers then {} else { sum := term }) 0 0))
  pure (some (.sealed z, { a with memory.phases := update a.memory.phases 0 (some { b with own := update b.own .part term }) }))
/-- A reply of the batch from round 2 on. The party tests its hash, then the sum, then the inner reply. -/
def Proc.reply (r : Broadcast G) (handed : Bool → Party G → Vals) (tags : Party G → Mac) (sum : Option Mark) (list : Listing G) (own : Bytes) :
    Steps G (Option (Word G × Proc G)) := do
  let s := taggers a.t a.depth
  if list i ≠ (← want (.hash (.part handed tags ⟨sum, some a.th, i, own⟩))) then a.drop .nothing else
  if ¬ (← if a.depth = 1 then pure sum.isNone else sum.elim (pure false) fun y => want (.due a.th s y)) ∨ r.request.1 ≠ [] then a.drop .nothing else
  let th ← want (.hash (.view a.th r { list with of := only s list }))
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
/-- The reply that the entries x form in the run f: a list in the common part with its bytes, entries in the private part, or nothing. -/
def formed (f : Face G) (x : Party G → Vals) : Broadcast G × (Bool → Party G → Vals) :=
  if f.spread then ({}, fun b => if b then 0 else x) else if f.lists then ({ list := x, aux := (D.wire.listed f x).map (·.val) }, 0) else ({}, 0)
/-- A reply in a six-round phase. It holds entries and tags alone. -/
def Proc.online (k : ℕ) (x : Party G → Vals) (tags : Party G → Mac) : Steps G (Option (Word G × Proc G)) := do
  let some b := a.memory.phases (k + 1) | pure none
  let (some _, some _) := (b.wait, b.log.head?) | pure none
  let (r, handed) := formed D (faceAt b) (only a.t.holders x)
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
/-- The number of attempts among ts that have a challenge. -/
def liveOf (ts : List ℕ) : Step → ℕ
  | .testValue c => (ts.filter (c · ≠ none)).length
  | .accept v | .release v => (ts.filter (v · ≠ none)).length
  | _ => 0
/-- What the context for the step f reads, after the sum y of n values. -/
def toldOf (t : Task G) (ts : List ℕ) (n : ℕ × ℕ) (f : Step) (masked : ℕ → Moulin.Fp) (y : Vals) : Told :=
  ⟨liveOf ts f, D.wire.facts t ts f masked y, pack [(false, n.1), (true, n.2)] y⟩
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
  a.padded i k b (← want (.hash (.context (a.phase k).2 f.step p.maskedKey y (toldOf D a.t (attemptsOf b) n f.step p.maskedKey y)))) f next
/-- Phase k gets a reply that it cannot read, and the process drops the batch. -/
def Proc.spoil (k : ℕ) : Steps G (Option (Word G × Proc G)) := pure ((a.memory.phases (k + 1)).map fun _ => (.nothing, { a with live := false }))
/-- One input. A process that has dropped its batch refuses all, and so does one for which the input is out of turn. -/
def Proc.take (armed : List (Request (types G V))) (x : Input G V) : Steps G (Option (Word G × Proc G)) :=
  if ¬ a.live then pure none else match x with
  | .first nonces list => if a.depth = 0 then a.begin i D l nonces list else pure none
  | .reply r handed tags sum list own => if a.waits then a.reply i D l r handed tags sum list own else pure none
  | .handed marks => if a.waits ∧ 2 ≤ a.depth then a.handed i marks else pure none
  | .stop => if a.waits then a.stop i else pure none
  | .sign k r => if ready a.memory ∧ (i ∈ a.t.signers → r ∈ armed) then a.sign i D l k r else pure none
  | .online k x tags => if (a.quick k).isNone then a.online i D l k x tags else pure none
  | .fast k r => if i ∈ a.t.signers ∧ r ∈ armed then a.fast i D l k r else pure none
  | .sum k y => a.sum i D k y
  | .drop => if a.depth = 0 ∨ a.waits then a.drop .nothing else pure none
  | .spoil k => a.spoil k
  | .pass => pure none

/-! ## Reading bytes -/
/-- Block p of n bytes. -/
def block (n : ℕ) (y : Bytes) (p : ℕ) : Fin n → Fin 256 := fun k => y.getD (n * p + k) 0
/-- An inner reply: the length of the common part in four bytes, the common part, and the private part. -/
def unframe (y : Bytes) : Bytes × Bytes := ((y.drop 4).take (integer (y.take 4)), (y.drop 4).drop (integer (y.take 4)))
/-- The party's own entry in the last message of the batch or of the load. -/
def lastEntry (m : Memory G) : Vals := match m.phases 0, m.batch with
  | some b, _ => b.log.head?.elim 0 (·.2.entry i) | none, some b => b.log.head?.elim 0 (·.2.entry i) | none, none => 0
/-- The number of replies that an online phase has taken. -/
def Face.depth (f : Face G) : ℕ := f.past.findIdx (·.request.1 ≠ [])
/-- A reply of the batch holds the inner reply, from round 3 on the sum of tags, and a hash for each party that is still in the run.
A batch that is ready takes requests and replies of its phases alone. A request ends with its kind: 1 for four rounds and 2 for six. A reply that cannot be read
ends the batch, and so do handed tags or End out of turn while it runs. A request that cannot be read is refused, and so is a reply to a phase that has ended or has sent its last message. -/
def Proc.reads : Feed → Steps G (Input G V)
  | .reply y => if ready a.memory then pure .pass else
    let s := (taggers a.t a.depth).sort (· ≤ ·); let m := if a.depth ≤ 1 then 0 else 48
    if y.length < 64 * s.length + m then pure .drop else do
      let n := y.length - 64 * s.length - m; let row := (List.range s.length).map (block 64 (y.drop (n + m)))
      let c := unframe (y.take n); let sum := (y.drop n).take m
      let list : Listing G := ⟨fun j => row.getD (s.idxOf j) 0, c.1, row⟩
      if a.depth = 0 then pure (match D.wire.nonces a.t c.1, c.2 with | some u, [] => .first u list | _, _ => .drop) else
      let u ← if a.depth = 2 then want (.pub (.audit a.rid (D.wire.word a.t c.1))) else pure 0
      pure (match D.wire.common a.t a.depth a.rid u c.1, D.wire.own a.t a.depth i (lastEntry i a.memory) c.2 with
        | some r, some x => .reply r x.1 x.2 (if m = 0 then none else some (block 48 sum 0)) list (c.2 ++ sum)
        | _, _ => .drop)
  | .handed y => let o := others (taggers a.t a.depth) i
    pure (if ready a.memory then .pass else if 2 ≤ a.depth ∧ y.length = 48 * o.length then .handed fun j => block 48 y (o.idxOf j) else .drop)
  | .stop => pure (if ready a.memory then .pass else if a.depth = 0 ∨ (a.memory.phases 0).isSome ∨ commits a.memory then .drop else .stop)
  | .sign k y => pure (match decodeParts y, a.t.afterCommit with
    | some [rid, count, msg, [kind]], .batch _ key _ => let ts := count.tail.map (·.val)
      let r : Request (types G V) := ⟨holding G V D.level (l.map (·.2.1)) key, a.t.signers, msg, .attempts ts⟩
      if rid = List.ofFn a.rid ∧ count = counted ts ∧ msg.take 1 ≠ [255] then
        if kind = 1 then .fast k r else if kind = 2 then .sign k r else .pass else .pass
    | _, _ => .pass)
  | .online k y => pure (match a.memory.phases (k + 1) with
    | none => .pass
    | some b => match b.wait, b.log.head? with
      | some _, some (_, m) => let f := faceAt b
        if (a.quick k).isSome then
          if f.step matches .release _ then .pass else (D.wire.sum f i (unframe y).1 (unframe y).2).elim (.spoil k) (.sum k)
        else if f.echo = ∅ then .pass else match D.wire.entries f i (m.entry i) (unframe y).1 (unframe y).2 with
        | some x => let e := only a.t.holders x.1
          if f.lists ∧ ¬ f.spread ∧ D.wire.unlisted f.task f.depth (D.wire.listed f e) ≠ e then .spoil k else .online k x.1 x.2
        | none => .spoil k
      | _, _ => .pass)
/-- The run that answers. -/
def Feed.slot : Feed → ℕ | .sign k _ | .online k _ => k + 1 | _ => 0
/-- The bytes of a message of party i in the run f. -/
def printed (f : Face G) : Word G → Word G
  | .deal b u v => .octets (D.wire.dealt f i b ((u ++ v).flatMap List.ofFn))
  | .sealed y => .octets (y.1.flatMap List.ofFn ++ y.2.1.flatMap List.ofFn ++ y.2.2)
  | .clear b tags => .octets (D.wire.clear f i b tags)
  | .summed y => .octets (D.wire.clear f i { sum := y } 0)
  | w => w
/-- The step on the input x with the word w has failed: a six-round phase complains, or ends on a changed entry or on entries that do not fit. -/
def Proc.falls : Input G V → Word G → Bool
  | .online k x _, w => (a.memory.phases (k + 1)).any fun b => let f := faceAt b
    w matches .complaint _ || w matches .nothing &&
      decide (f.lists ∧ x i ≠ b.log.head?.elim 0 (·.2.entry i) ∨ ¬ D.wire.calm f (only a.t.holders x))
  | _, _ => false

/-! ## The scheme -/
/-- The approved requests and the processes of a machine. -/
structure Desk (G : Setup) (V : Type) where (armed : List (Request (types G V)) := []) (procs : ℕ → Option (Proc G) := fun _ => none)
/-- The word, and for a step under an identifier its task, the identifier and the number of the steps under this identifier before it in this process, a count that a copy takes over. -/
abbrev Said (G : Setup) := Word G × Option (Task G × Dig × ℕ)
/-- The tests on a task. -/
def Admits (t : Task G) : Prop := t.Ok ∧ t matches .batch .. ∧ i ∈ t.parties ∧ (share l t i).isSome
/-- Process p takes an input. -/
def Desk.give (d : Desk G V) (p : ℕ) (x : Input G V) : Steps G (Said G × Desk G V) := do
  let some a := d.procs p | pure ((.nothing, none), d)
  let some (w, b) ← a.take i D l d.armed x | pure ((.nothing, none), d)
  pure ((w, if b.depth = 0 then none else some (b.t, b.rid, a.age)),
    { d with procs := update d.procs p (some { b with age := if b.depth = 0 then 0 else a.age + 1 }) })
/-- The public part of the run of process p that answers y. -/
def Desk.face (d : Desk G V) (p : ℕ) (y : Feed) : Face G := (d.procs p).elim {} fun a => faceOf a.memory y.slot
/-- Process p drops its batch. -/
def Desk.erase (d : Desk G V) (p : ℕ) : Desk G V := { d with procs := update d.procs p ((d.procs p).map ({ · with live := false })) }
/-- One step of machine i. -/
def Desk.step (d : Desk G V) : Command (types G V) ⊕ Order G V → Steps G (Said G × Desk G V)
  | .inl (.sign r) => pure ((.nothing, none), { d with armed := r :: d.armed })
  | .inl _ => pure ((.nothing, none), d)
  | .inr (.start p t s parts) => if d.procs p = none ∧ Admits i l t ∧ D.wire.task (l.map (·.2.1)) parts = some t then
      (fun u => ((.nonce u, none), { d with procs := update d.procs p (some { t := t, source := s, nonce := u, parts := parts }) })) <$> want (.nonce s)
    else pure ((.nothing, none), d)
  | .inr (.copy p p') => pure ((.nothing, none), if d.procs p' = none then { d with procs := update d.procs p' (d.procs p) } else d)
  | .inr (.give p x) => d.give i D l p x
  | .inr (.feed p y) => do
    let x ← (d.procs p).elim (pure .pass) fun a => a.reads i D l y
    let z ← d.give i D l p x
    pure ((printed i D (z.2.face p y) z.1.1, z.1.2), if (d.procs p).any (·.falls i D x z.1.1) then z.2.erase p else z.2)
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
states of two runs with one identifier. -/
def Good (j : Party G) (rid : Dig) : Prop := ¬ w.Corrupt j ∧ (ages w j rid).Nodup
/-- Each session under which an honest party stepped has a good signer. -/
def Budget : Prop := ∀ i run x y t rid n notes, .step i run x (y, some (t, rid, n)) notes ∈ w.events → ∃ g ∈ t.signers, Good w g rid
/-- Each input came as bytes. -/
def Fed : Prop := ∀ i run p x y notes, .step i run (.inr (.give p x)) y notes ∉ w.events
/-- Static corruption. The claims add the bound of Setup.Ok on each committee: at most f corrupt parties of N, with f < T and 2 f < N. -/
def model (D : Form G V) : Model (layered D) := .static fun c => c.T - 1
/-- The chance of a forgery at a level, counted at approval, within the budget. -/
def forgery (D : Form G V) (level : Fin 5) (A : Threshold.Adversary (layered D) (Forgery (types G V))) : ℝ :=
  (model D).adv (.random (Oracle.law G)) G.corrupt (fun f g => do pure ((← (model D).unapproved level f g) ∧ Budget g.log ∧ Fed g.log)) A
end MoulinHelped.Sealed.OnBytes
