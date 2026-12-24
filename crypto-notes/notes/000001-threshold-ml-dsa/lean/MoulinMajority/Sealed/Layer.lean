import MoulinMajority.Sessions.Statement
import MoulinMajority.Model.Bytes.Encoding
/-! # Majority Moulin under the sealed layer: batches and online phases

This file writes section 15 of the specification for batches, plain and packed, with their online phases. The inner steps are
those of `Sessions/Party`. A machine holds its shares, its pair keys and its hedge, and runs any number of processes. The
adversary is the network and the coordinator. It names the period and the source bytes of each draw, copies any process
between two steps, and starts new processes at will. An approval of a request stays, and each process may use it.

As specs/moulin-majority-bytes.md has it: the draw, the nonce, the secret and the seeds; the identifier and the transcript hash with the
list of hashes of private parts; run keys, and the hashes of run keys and seeds in round 2; view tags of 48 bytes among the
parties still in the run, the test of the own hash and then of the sum, 48 zero bytes and the stream; hashes of expected tags in
a last message; handed tags; the disclosure under the tags on failed; online phases in the clear.

Ideal or left out. Hash, PRF and XOF are one random oracle, with one kind of point for each label. The streams of a pair are one
answer of this oracle, uniform on field elements, and the eight streams of a dither are one answer. Inner messages and replies are field elements, and
`Wire` gives the bytes of a sealed message by any code whose length is public and at most 2^25 - 48 bytes. Key generation and resharing lie in the
set-up, over ideal channels (`Sealed/Keys` runs them under the layer). The set-up is one classical program that ends before the adversary starts, so no call in superposition
comes before the last key is made, and no resharing falls between batches. The shares of corrupt parties reach the adversary through
the public value of the set-up. The store of a machine never changes, so a restart is a new process, and the rule that a run reads one
record is built in. Pair keys and hedges are uniform, so ML-KEM is absent, with its terms. The coordinator names the draw of the audit.
Erasure, expiry and the clock are absent: the budget counts hits for each session. A failed online phase leaves its batch live, and
a withdrawal of an approval does not occur. Corruption is static.

The budget ranges over all sessions of all kept keys, where the specification counts key by key. A copy that only drops on a failed
test takes a step, so it is a hit. The number of a party stands for its encapsulation key in the labels, and the draw holds no kind
of run. One pair key serves all stored sharings of a pair. No run without the layer occurs. The deposit of helped Moulin and the
three rounds are outside. An approval names the signers and the attempts, so the levels above 1 hold for approvals that name the
signing set, which the specification leaves as an option.

What gives the adversary more. Replies of a batch are not parsed, so fields that no step reads enter the hash freely, and the field
sid of the reply to round 2 is the first salt. Streams, tags and tests range over all machines. Echoes carry no label, and builds are
equal. An input out of turn is refused: it changes nothing and is no step. One reply after round 6 of an online phase is the exception: it is a step that sends
nothing, so it counts as a hit at a copy. With
several committees approvals add up as in `Sessions/Statement`. The claims ask that the set-up starts no batch. `Sealed/Witness` has a
code that decodes and a session that signs.

The reference code differs in these points. Its draw reads two bytes of purpose. Its first transcript hash covers the nonces again. It
fails where this model refuses an input, still answers handed tags after a last message, and gives up the batch on End after the
commit point. -/
noncomputable section
namespace MoulinMajority.Sealed
open Classical Finset Function Common Common.Threshold
open MoulinMajority.Sessions hiding Use Oracle Form Link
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
online phase, and a private part with its sum of tags. -/
inductive Hashed (G : Setup)
  | rid (t : Task G) (nonces : Party G → Dig) | view (th : Dig) (r : Broadcast G) (list : Party G → Dig)
  | opening (th : Dig) (ts : List ℕ) (msg : Bytes) | next (th : Dig) (r : Broadcast G)
  | part (handed : Bool → Party G → Vals) (tags : Party G → Mac) (sum : Option Mark)
/-- The uses of a pair key: a run key, a tag from a to b on an entry, and a view tag or a tag on failed. -/
inductive Keyed (G : Setup)
  | run (rid : Dig) (p : Party G × Party G) | echo (a b : Party G) (th : Dig) (e : Vals) | mark (l : Label) (a b : Party G) (v : Dig)
abbrev Keyed.Ans : Keyed G → Type | run .. => Dig | echo .. => Mac | mark .. => Mark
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
def Keyed.law : (u : Keyed G) → PMF u.Ans | run .. => unif _ | echo .. => unif _ | mark .. => unif _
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
v; the test of a sum; and the test of one handed tag. -/
inductive Want (G : Setup)
  | ora (z : Ora) | hash (x : Hashed G) | pub (x : Point G) | nonce (s : Source) | seeds (s : Source) (th : Dig)
  | runKey (j : Party G) (rid : Dig) | tag (j : Party G) (th : Dig) (e : Vals) | check (j : Party G) (th : Dig) (e : Vals) (y : Mac)
  | close (l : Label) (v : Dig) (s : Finset (Party G)) (last : Bool) (m : Bytes)
  | due (v : Dig) (s : Finset (Party G)) (sum : Mark) | expects (v : Dig) (j : Party G) (y : Mark)
abbrev Want.Ans : Want G → Type
  | ora z => z.Ans | pub x => x.Ans | seeds .. => Fin 64 → Dig | tag .. => Mac | close .. => Closed
  | check .. | due .. | expects .. => Bool | _ => Dig
abbrev Steps (G : Setup) := Prog (Want G) Want.Ans
def want (x : Want G) : Steps G x.Ans := .ask x .ret
/-- The parties of s but i, in rising order. -/
def others (s : Finset (Party G)) (i : Party G) : List (Party G) := (s.erase i).sort (· ≤ ·)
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
the number of steps under the identifier; the inner memory; and for each online phase its first and its present hash. -/
structure Proc (G : Setup) where
  (t : Task G) (source : Source) (nonce : Dig) (rid first th : Dig := 0) (past : List (Broadcast G) := []) (age : ℕ := 0)
  (live : Bool := true) (memory : Memory G := {}) (phase : ℕ → Dig × Dig := 0)
/-- What the network asks of a process: take the reply to round 1, a later reply of the batch, handed tags or End, open an online
phase, or take the entries and tags of a reply in it. -/
inductive Input (G : Setup) (V : Type)
  | first (nonces list : Party G → Dig)
  | reply (r : Broadcast G) (handed : Bool → Party G → Vals) (tags : Party G → Mac) (sum : Option Mark) (list : Party G → Dig)
  | handed (marks : Party G → Mark) | stop | sign (k : ℕ) (r : Request (types G V)) | online (k : ℕ) (l : Party G → Vals) (tags : Party G → Mac)
/-- Start process p on a task and a draw, copy a process, or give it an input. -/
inductive Order (G : Setup) (V : Type) | start (p : ℕ) (t : Task G) (s : Source) | copy (p p' : ℕ) | give (p : ℕ) (x : Input G V)
/-- Nothing, the nonce, the message of round 2 with the hashes of seeds and of run keys, a sealed message, a complaint, or a
message of an online phase with its tags. -/
inductive Word (G : Setup)
  | nothing | nonce (u : Dig) | deal (b : Message G) (seeds keys : List Bind) | sealed (y : Closed) | complaint (j : Party G)
  | clear (b : Message G) (tags : Party G → Mac)
/-- The values at the parties of s, and 0 at the others. -/
def only {β : Type} [Zero β] (s : Finset (Party G)) (x : Party G → β) (j : Party G) : β := if j ∈ s then x j else 0
/-- The parties that tag the message formed after d replies: the signers alone after round 18. -/
def taggers (t : Task G) (d : ℕ) : Finset (Party G) := if 18 ≤ d then t.signers else t.parties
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
def Proc.inner (c : Coins G) (old new : Dig) (k : ℕ) (x : Command (types G V) ⊕ In G) : Steps G (Out G × Memory G) :=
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
def Proc.coins (salt : Dig) : Steps G (Coins G) := if a.depth = 1 ∧ i ∈ a.t.rounders then do
    let seeds ← want (.seeds a.source a.first)
    (fun v _ => v) <$> each 64 fun c => ditherAt i <$> want (.pub (.dither (seeds c) a.rid salt i c))
  else pure 0
/-- The bytes of an inner message, with seeds in place of the audited dithers. -/
def Proc.bytes (b : Message G) (seeds : Fin 64 → Dig) (tags : Party G → Mac) : Bytes :=
  List.ofFn (D.wire.code a.t i a.past ({ b with seeds := fun _ => none }, fun c => (b.seeds c).map fun _ => seeds c, tags))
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
    let last := i ∉ a.t.signers ∧ commits a.memory
    let z ← want (.close .view th (taggers a.t a.depth) last (a.bytes i D b (← want (.seeds a.source a.first)) y.1.2))
    pure (some (.sealed z, { a with live := ¬ last }))
  | .complaint j => a.drop (.complaint j)
  | _ => if ready a.memory then pure (some (.nothing, a)) else a.drop .nothing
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
/-- An online phase opens on an approved request. Its hash starts from that of the batch, the attempts and the message. -/
def Proc.sign (k : ℕ) (r : Request (types G V)) : Steps G (Option (Word G × Proc G)) := do
  let .attempts ts := r.aux | pure none
  let th ← want (.hash (.opening a.th ts r.msg))
  let y ← a.inner i D l 0 th th (k + 1) (.inl (.sign r))
  pure (if y.1.1 matches .sent _ then some (spoken y.1, { a with memory := y.2, phase := update a.phase k (th, th) }) else none)
/-- The reply that the entries x form, after the step s: a list in the common part, entries in the private part, or nothing. -/
def formed (s : Outgoing G OutputShares) (x : Party G → Vals) : Broadcast G × (Bool → Party G → Vals) :=
  if s.spread then ({}, fun b => if b then 0 else x) else if s.lists then ({ list := x }, 0) else ({}, 0)
/-- A reply in an online phase. It holds entries and tags alone. -/
def Proc.online (k : ℕ) (x : Party G → Vals) (tags : Party G → Mac) : Steps G (Option (Word G × Proc G)) := do
  let some b := a.memory.phases (k + 1) | pure none
  let (some _, some (s, _)) := (b.wait, b.log.head?) | pure none
  let (r, handed) := formed s (only a.t.signers x)
  let th ← want (.hash (.next (a.phase k).2 r))
  let y ← a.inner i D l 0 (a.phase k).2 th (k + 1) (.inr (.reply r handed tags))
  pure (some (spoken y.1, { a with memory := y.2, phase := update a.phase k ((a.phase k).1, th) }))
/-- One input. A process that has dropped its batch refuses all, and so does one for which the input is out of turn, but for one reply after round 6 of an online phase. -/
def Proc.take (armed : List (Request (types G V))) (x : Input G V) : Steps G (Option (Word G × Proc G)) :=
  if ¬ a.live then pure none else match x with
  | .first nonces list => if a.depth = 0 then a.begin i D l nonces list else pure none
  | .reply r handed tags sum list => if a.waits then a.reply i D l r handed tags sum list else pure none
  | .handed marks => if a.waits ∧ 2 ≤ a.depth then a.handed i marks else pure none
  | .stop => if a.waits then a.stop i else pure none
  | .sign k r => if ready a.memory ∧ r ∈ armed then a.sign i D l k r else pure none
  | .online k x tags => a.online i D l k x tags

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
/-- The scheme. The set-up plays the game of Model/Game and names the shares to keep, as in Sessions. -/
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
/-- Static corruption. The claims add the bound of Setup.Ok on each committee. -/
def model (D : Form G V) : Model (layered D) := .static fun c => c.T - 1
/-- The chance of a forgery at a level, counted at approval, within the budget. -/
def forgery (D : Form G V) (level : Fin 5) (A : Threshold.Adversary (layered D) (Forgery (types G V))) : ℝ :=
  (model D).adv (.random (Oracle.law G)) G.corrupt (fun f g => do pure ((← (model D).unapproved level f g) ∧ Budget g.log)) A
end MoulinMajority.Sealed
