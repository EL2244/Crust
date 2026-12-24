import GyreHelped.Links.Statement.Service
import GyreHelped.Engine.Statement.Claims
/-! # Helped Gyre's engine on real links

The parties of `GyreHelped.Engine.Statement.Game`, on real links. Three things stay ideal: the hash, which is a random oracle;
what `GyreHelped.Links.Statement.Service` lists for the links (keys, coins of encapsulations and seeds are independent draws,
honest parties hold each other's true lasting keys, and names of runs do not collide); and what the last two paragraphs list. Each
key generation begins with the three steps of the links. Streams, hand-off masks, the
pads and seeds of signing, each holder's key `Kᵢ` and each helper's blind are values of the oracle under pair keys, run keys
and private seeds. Echoes, sealed lists, the last messages of key generation and labels carry MACs, which the receivers test.
Views, keys, batches, labels and the rounds of signing are named by digests of 64 bytes, and nonces are 64 bytes.

**A party's own table.** A process keeps the streams that it has read under its keys and its own key and blind. Its *own table*
(`Proc.table`) holds these and is zero elsewhere, and the process computes its plans, points and keys by the engine's code on
that table. So it reads nothing that another party holds.

**Digests.** A run's digest starts at the hash of its name, a batch's at `rid`, and each takes in every input of the view but
the coins. The marks of a dealing, a take and a passed echo are inputs too, and stand for the stage numbers of the MACs. A list
enters by the polynomials through its columns, which fix it. `kid` hashes the run, the digest at the last echo, `ρ` and `t`;
`rid` hashes `kid`, the task and the nonces of all helpers; a label hashes `kid`, `rid`, the request and the public part; and
the chain of signing starts at the hash of label, group, lane and message and takes in each reply. A coin hashes the digest
and its tag, and `G` the last digest of the chain, the signer and its seed. The inputs under the keys of signing batches,
hand-offs and signing name their run only through these digests.

**Signals.** The code passes what it sends, and each step that it takes, through a call `Signal`, and reads streams only
with the peers in `sees`. In the game each signal is answered by the value that it carries (`Signal.own`) and a party sees
all its peers, so neither changes anything. The simulator runs the same code with the corrupt peers alone and answers the
signals from the ideal game.

**What stays as in the ideal game.** Static corruption, no copy or restart of a party, and one process of key generation for
each party and run. A request names a nonce for every holder, and only the signers' are read. Its signers and senders are sets, where the implementation's label
hashes them as lists in any order, so that one set in two orders has two labels there and one here.

**Differences from the implementation.** A helper's nonce hashes its private seed, its number, a fresh seed and the task, and a
signer's its private seed, its number, a fresh seed and its count, here and in the implementation. The differences are these.
* A signer strikes its nonce without a test of the form of the public part, which gives the adversary more.
* Key generation's two batches have no nonces, where the implementation in the note hashes, for them, the party's run key
  with itself in place of the private seed. Their streams name the run and the take, and their echoes read the run's digest. This takes a
  move from the adversary, who cannot split a list of nonces among honest helpers there.
* One committee serves all runs, which takes from the adversary the move of splitting it.
* A failed test of MACs at an echo, a sealed list or a holder's last delivery changes nothing, where the implementation stops.
  This gives the adversary more tries.
* All echoes of key generation but the last go under run keys, where the implementation puts the echo on the coin of the test
  of form under the pair key. Under static corruption this changes nothing. -/
noncomputable section
namespace GyreHelped.Links
open Classical Finset Function Common Common.Channels Polynomial GyreHelped.Engine
open scoped BigOperators
variable {p : Setup} {L : Layer.LockField}

/-! ## Parties and inputs -/

/-- A party: helper `a` is party `a`, and holder `i` is party `M + i`, or helper `i`'s party in setting A. -/
abbrev Party (p : Setup) := Fin (p.M + p.N)
def party : Role p → Party p | .inl a => finSumFinEquiv (.inl a) | .inr i => finSumFinEquiv (keyDealer i)
/-- The holder whose key a role deals, if any. -/
def holderOf : Role p → Option (Fin p.N)
  | .inl a => if h : p.settingA = true ∧ a.val < p.N then some ⟨a.val, h.2⟩ else none
  | .inr i => some i
/-- A request for a hand-off, with the holders' nonces as they are. -/
structure Request (p : Setup) where
  (groups : List ℕ) (signers : Finset (Fin p.N)) (nonces : Fin p.N → Digest) (level : ℕ) (senders : Finset (Fin p.M))
/-- The rules of `Engine.Request.Rules`. -/
def Request.Rules (rq : Request p) : Prop :=
  rq.groups ≠ [] ∧ rq.groups.Nodup ∧ #rq.signers = p.T ∧ rq.level ∈ p.levels ∧
    p.D₀ + p.h + rq.level - 1 < #rq.senders ∧ p.M + p.h < 2 * #rq.senders
/-- The inputs of values under keys: the streams of a batch's or a key generation's take, a holder's key and a helper's blind
(under the private seed that stands in place of the party's run key with itself), a hand-off's masks for a group, the pads of the three rounds, and a signer's seed. -/
inductive Value (p : Setup)
  | deal (rid : Digest) (k : Fin 8) | keyDeal (r : Run p) (k : Fin 8) | key (r : Run p) | blind (r : Run p)
  | handoff (lab : Digest) (g : ℕ) | pad1 (d : Digest) | pad2 (d : Digest) | pad3 (d : Digest) | draw (d : Digest)
abbrev Value.Out (L : Layer.LockField) : Value p → Type
  | .deal .. | .keyDeal .. => Fin p.len → Fq | .key _ => Fin L.ℓ → L.F | .blind _ => Ext Fq
  | .handoff .. => Layer.Share L p.N | .pad1 _ => Fin 308 → Fq | .pad2 _ => Vec 5 Fq × Vec 6 Fq
  | .pad3 _ => Layer.Third L p.N | .draw _ => L.F
instance : (y : Value p) → Fintype (y.Out L)
  | .deal .. | .keyDeal .. | .key _ | .blind _ | .handoff .. | .pad1 _ | .pad2 _ | .pad3 _ | .draw _ => inferInstance
instance : (y : Value p) → Inhabited (y.Out L)
  | .deal .. | .keyDeal .. | .key _ | .blind _ | .handoff .. | .pad1 _ | .pad2 _ | .pad3 _ | .draw _ => ⟨0⟩
/-- The texts of MACs: an echo in a batch or in key generation, a sealed list, the last echo, a helper's last message to a
holder in setting B, and a label. -/
inductive Text (p : Setup)
  | echo (rid dg : Digest) | keyEcho (r : Run p) (dg : Digest) | sealed (r : Run p) (dg : Digest) (v : List Fq)
  | kid (r : Run p) (kid : Digest) | toHolder (r : Run p) (kid : Digest) (pk : Rho × Vec 6 Fq) (y m : List Fq)
  | label (lab : Digest)
/-- The links of the engine. Key generation's streams, draws and echoes but the last go under run keys. -/
def net (p : Setup) (L : Layer.LockField) : Net where
  R := Run p
  P := Party p
  Y := Value p
  Z := Text p
  A := TaskNo p ⊕ ℕ
  members := univ.image party
  honest := (univ.filter fun x : Role p => ¬ x.Bad).image party
  Out := Value.Out L
  lasting | .inl (.keyDeal ..) | .inl (.key _) | .inl (.blind _) | .inr (.keyEcho ..) => false | _ => true
/-- The inputs of the hash that gives digests. -/
inductive Node (p : Setup)
  | name (r : Run p) | keyNext (dg : Digest) (i : Input 1) | kid (r : Run p) (dg : Digest) (pk : Rho × Vec 6 Fq)
  | batch (kid : Digest) (t : TaskNo p) (nonces : Fin p.M → Digest) | next (dg : Digest) (i : Input p.κ)
  | label (kid rid : Digest) (rq : Request p) (pub : List (Pub p))
  | attempt (lab : Digest) (g : ℕ) (l : Fin p.κ) (msg : Bytes) | reply (d : Digest) (e : Fin 308 → Fq)
  | replies (d : Digest) (psi : Vec 5 Fq) (psi' : Vec 6 Fq)
/-- The inputs of the oracle that take no key: digests, coins and `G`. -/
inductive In (p : Setup) (L : Layer.LockField)
  | hash (x : Node p) | coin (dg : Digest) (tag : Tag) | lock (d : Digest) (j : Fin p.N) (g : L.F)
abbrev In.Out : In p L → Type | .hash _ => Digest | .coin .. => Ext Fq | .lock .. => Fin 640 → Fq
def In.law : (x : In p L) → PMF x.Out | .hash _ => unif _ | .coin .. => unif _ | .lock .. => unif _

/-! ## Processes and the state -/

/-- A process: the engine's process, whose named streams are all those that it has read; its own key and blind; its nonce; the
name of its batch; the name of its key; its digest; and the lengths of the views at which it sent MACs. -/
structure Proc (p : Setup) (L : Layer.LockField) (κ : ℕ) where
  (core : Engine.Proc p κ) (key : Fin L.ℓ → L.F) (blind : Ext Fq) (nonce : Digest) (rid kid : Option Digest) (dg : Digest)
  (made : List ℕ)
/-- The process's own table: the streams that it read when it dealt and when it took, its key and its blind. -/
def Proc.table {κ : ℕ} (x : Proc p L κ) : Table p L :=
  (fun s => if s.2.2.2.1 = x.core.party then (x.core.dealNamed.getD s.2.2.1 0) s.2.2.2.2.1 s.2.2.2.2.2
      else if s.2.2.2.2.1 = x.core.party then (x.core.takeNamed.getD s.2.2.1 0) s.2.2.2.1 s.2.2.2.2.2 else 0,
    fun s => if keyDealer s.2.1 = x.core.party then x.key s.2.2 else 0,
    fun s => if .inl s.2.1 = x.core.party then x.blind s.2.2 else 0)
/-- What a process holds from its take `k`. -/
def Proc.held {κ : ℕ} (x : Proc p L κ) (V : List (Input κ)) (k : ℕ) := x.core.held x.table (.inr ()) V k
/-- A holder's key: the name of the key, its shares, `ρ` and `t`. -/
abbrev Stored (p : Setup) (L : Layer.LockField) := Digest × Layer.KeyShare L p.N × Rho × Vec 6 Fq
/-- A take: the signer, the run of its key, the label, the request, the public part and the masks that it read. -/
structure Take (p : Setup) (L : Layer.LockField) where
  (i : Fin p.N) (run : Run p) (lab : Digest) (rq : Request p) (pub : List (Pub p)) (masks : ℕ → Fin p.M → Layer.Share L p.N)
/-- An attempt at a signer: the signer, the run, the label, the group and the lane. -/
abbrev Attempt (p : Setup) := Fin p.N × Run p × Digest × ℕ × Fin p.κ
/-- The state, as in the ideal game. A holder's nonce belongs to the key of a run, and `chain` holds the last digest of each
attempt's chain. -/
structure State (p : Setup) (L : Layer.LockField) where
  (batches : List (Proc p L p.κ)) (keys : List (Proc p L 1)) (born : List (Run p))
  (accepted : List (Fin p.N × Run p × Stored p L)) (spent : List (ℕ × ℕ)) (nonces : List (Fin p.N × Run p × Digest × Bool))
  (takes : List (Take p L)) (msg1 : Attempt p → Option Bytes) (e2 : Attempt p → Option (Fin 308 → Fq))
  (v3 : Attempt p → Option (Vec 5 Fq × Vec 6 Fq)) (chain : Attempt p → Digest)
def State.empty : State p L := ⟨[], [], [], [], [], [], [], fun _ => none, fun _ => none, fun _ => none, 0⟩

section Holds
variable (expandA : Rho → Mat) (sl : Key.Slots L)
/-- Where a helper's signing batch stands at the view `V`. -/
def Proc.signAt (x : Proc p L p.κ) (V : List (Input p.κ)) : Plan p.κ Fq (Fin x.core.task.val → Circuit.Out p.κ Fq) :=
  match x.core.party with
  | .inl j => (signOn (pubAt j) x.core.task (expandA x.core.pk.1) (x.held V 0).1 (x.held V 1).1).run V
  | .inr _ => .stop
/-- Where a helper's key generation stands at the view `V`. -/
def Proc.keyAt (x : Proc p L 1) (V : List (Input 1)) : Plan 1 Fq (KeyOut p L sl) := x.core.keyAt expandA sl x.table V
def State.keyProc (s : State p L) (x : Role p) (r : Run p) : Option (Proc p L 1) :=
  s.keys.find? fun y => y.core.party = x ∧ y.core.run = r
/-- What helper `j` keeps of run `r`, with the name of the key, once its key generation has passed. -/
def State.helperKey (s : State p L) (j : Fin p.M) (r : Run p) : Option (Digest × KeyOut p L sl) :=
  (s.keyProc (.inl j) r).bind fun x => x.kid.bind fun kid => (firstPass (x.keyAt expandA sl) x.core.view).map (kid, ·)
/-- A holder's shares from its values by coordinates. -/
def shares (w : ℕ → Fq) : Layer.KeyShare L p.N :=
  (fun v => w v.val, fun i k => sl.elt fun c => w (5 * 256 + (i.val * 256 + k.val) * sl.d + c.val))
/-- What holder `i` keeps of run `r`: helper `i`'s points in setting A, and what it stored in setting B. -/
def State.holderKey (s : State p L) (i : Fin p.N) (r : Run p) : Option (Stored p L) :=
  if p.settingA then
    if h : i.val < p.M then (s.helperKey expandA sl ⟨i.val, h⟩ r).map fun o => (o.1, shares sl (heldValues o.2), o.2.rho, o.2.t)
    else none
  else (s.accepted.find? fun y => y.1 = i ∧ y.2.1 = r).map (·.2.2)
/-- The key of run `r`, read at 0 through the points of `h + 1` honest helpers, as in the ideal game. -/
def State.keyOf (s : State p L) (r : Run p) : (Rho × Mat) × Vec 6 Fq :=
  let out (j : Fin p.M) : Option (Key.Out1 Fq) := (s.keyProc (.inl j) r).bind fun x =>
    (lastOut (fun W => (keyBatch1 x.table x.core j W).run (W.drop 2)) x.core.view).join
  let at0 (f : Key.Out1 Fq → Fq) : Fq := ∑ j ∈ p.J (p.h + 1), helperWeight (p.J (p.h + 1)) j 0 * ((out j).elim 0 f)
  let rho := Key.rhoOf fun i => at0 (·.rho i)
  ((rho, expandA rho), (expandA rho).app (fun i => at0 (·.s1 i)) + fun i => at0 (·.s2 i))
end Holds

/-! ## Moves, signals and code -/

/-- A step of a process: as in the ideal game, with no stream named, and with the MACs that a test reads. -/
inductive Step (p : Setup)
  | deal | take (got : Role p → List Fq) | send | shown (o : List (List Fq)) | echo | pass (τ : Fin p.M → Key)
  | lists (Ls : Fin p.M → List Fq) | sealed (Ls : Fin p.M → List Fq) (τ : Fin p.M → Key) | toss
/-- What the adversary asks. It calls the oracle, drives the links and the processes, and delivers all messages. -/
inductive Move (p : Setup) (L : Layer.LockField) (κ : Capsule Key)
  | oracle (x : In p L) | raw (x : (net p L).Raw κ)
  | first (x : Role p) (r : Run p) (keys : Party p → κ.EK) | second (x : Role p) (r : Run p) (fresh : Party p → κ.EK) (cts : Party p → κ.CT)
  /-- The last step of the links, after which the party's process of key generation begins. -/
  | third (x : Role p) (r : Run p) (cts : Party p → κ.CT) (tags : Party p → Key)
  | start (j : Fin p.M) (r : Run p) (t : TaskNo p) | join (n : ℕ) (nonces : Fin p.M → Digest) | step (n : PId) (st : Step p)
  | handoff (n : ℕ) (rq : Request p) | nonce (i : Fin p.N) (r : Run p)
  /-- Holder `i` takes a hand-off under its key of run `r`: `rid`, the request, the public part and the XOR of its MACs. -/
  | accept (i : Fin p.N) (r : Run p) (rid : Digest) (rq : Request p) (pub : List (Pub p)) (τ : Key)
  /-- Setting B: holder `i` reads `kid`, `ρ` and `t`, and each helper's masked values, masks' points and MAC. -/
  | receive (i : Fin p.N) (r : Run p) (kid : Digest) (pk : Rho × Vec 6 Fq) (y m : Fin p.M → List Fq) (τ : Fin p.M → Key)
  | round1 (a : Attempt p) (msg : Bytes) | round2 (a : Attempt p) (e : Fin 308 → Fq)
  | round3 (a : Attempt p) (psi : Vec 5 Fq) (psi' : Vec 6 Fq)
variable {κ : Capsule Key}
/-- What a process sends: lists of values, and a MAC for each receiver (zero where it sends none). -/
abbrev Sent (p : Setup) := List (List Fq) × (Role p → Key)
abbrev Move.Reply : Move p L κ → Type
  | .oracle x => x.Out | .raw x => x.Out | .first .. => Option (κ.EK × (Party p → Option κ.CT))
  | .second .. => Option (Party p → Option (κ.CT × Key)) | .third .. => Option ℕ | .start .. | .nonce .. => Option (ℕ × Digest)
  | .join .. => Unit | .step .. => Sent p | .handoff .. => List (Layer.Share L p.N) × (Fin p.N → Key)
  | .accept .. | .receive .. => Bool | .round1 .. => Option (Fin 308 → Fq) | .round2 .. => Option (Vec 5 Fq × Vec 6 Fq)
  | .round3 .. => Option (Layer.Third L p.N)
/-- The adversary gets the lasting public keys, and names a run and outputs a message and a signature. -/
abbrev Adversary (p : Setup) (L : Layer.LockField) (κ : Capsule Key) :=
  (Party p → κ.EK) → Prog (Move p L κ) Move.Reply (Run p × Bytes × Sig)

/-- What the code tells: a process begins, joins, needs the values of a step or has taken one, the name of a key is fixed, a
hand-off goes out, a nonce is drawn or struck, a key is stored, or a round goes out. `own` is what the party computed. -/
inductive Signal (p : Setup) (L : Layer.LockField)
  | keygen (x : Role p) (r : Run p) | start (j : Fin p.M) (r : Run p) (t : TaskNo p) (nonce : Digest) | join (n : ℕ) (rid : Digest)
  | values (n : PId) (st : Step p) (named : Role p → ℕ → Fq) (own : List (List Fq))
  | moved (n : PId) (st : Step p) (named : Role p → ℕ → Fq)
  | kid (j : Fin p.M) (r : Run p) (kid : Digest) (V : List (Input 1))
  | handoff (n : ℕ) (lab : Digest) (masks : ℕ → Fin p.N → Layer.Share L p.N) (own : List (Layer.Share L p.N))
  | nonce (i : Fin p.N) (r : Run p) (nonce : Digest)
  | accept (y : Take p L) (ok : Prop) | receive (i : Fin p.N) (r : Run p) (y m : Fin p.M → List Fq) (named : Fin p.M → ℕ → Fq)
  | round1 (a : Attempt p) (msg : Bytes) (own : Fin 308 → Fq) | round2 (a : Attempt p) (e : Fin 308 → Fq) (own : Vec 5 Fq × Vec 6 Fq)
  | round3 (a : Attempt p) (psi : Vec 5 Fq) (psi' : Vec 6 Fq) (own : Option (Layer.Third L p.N))
abbrev Signal.Reply : Signal p L → Type
  | .values .. => List (List Fq) | .handoff .. => List (Layer.Share L p.N) | .round1 .. => Fin 308 → Fq
  | .round2 .. => Vec 5 Fq × Vec 6 Fq | .round3 .. => Option (Layer.Third L p.N) | _ => Unit
/-- In the game, a signal is answered by the value that it carries. -/
def Signal.own : (x : Signal p L) → x.Reply
  | .values _ _ _ v => v | .handoff _ _ _ v => v | .round1 _ _ v => v | .round2 _ _ v => v | .round3 _ _ _ v => v
  | .keygen .. | .start .. | .join .. | .moved .. | .kid .. | .nonce .. | .accept .. | .receive .. => ()

/-- The calls of the parties' code: the links, the oracle and the signals. -/
abbrev Call (p : Setup) (L : Layer.LockField) (κ : Capsule Key) := (net p L).Ask κ ⊕ In p L ⊕ Signal p L
abbrev Call.Reply : Call p L κ → Type := Two Net.Ask.Reply (Two In.Out Signal.Reply)
abbrev Code (p : Setup) (L : Layer.LockField) (κ : Capsule Key) := Prog (Call p L κ) Call.Reply
def links (x : (net p L).Ask κ) : Code p L κ x.Reply := call (R := Call.Reply) (.inl x)
def ask (x : In p L) : Code p L κ x.Out := call (R := Call.Reply) (.inr (.inl x))
def signal (x : Signal p L) : Code p L κ x.Reply := call (R := Call.Reply) (.inr (.inr x))
def hash (x : Node p) : Code p L κ Digest := ask (.hash x)
/-- The value `y` under the key of `a` with `b` in run `r`, from `a` to `b` if `out` holds and else back. -/
def use (r : Run p) (a b : Role p) (out : Bool) (y : Value p) : Code p L κ (y.Out L) := links (.use r (party a) (party b) out y)
def tag (r : Run p) (a b : Role p) (z : Text p) : Code p L κ Key := links (.tag r (party a) (party b) z)
/-- Party `a` tests the MAC of each helper but itself, on the text `z b` of helper `b`. -/
def tested (r : Run p) (a : Role p) (z : Fin p.M → Text p) (τ : Fin p.M → Key) : Code p L κ Prop :=
  (fun v => ∀ b, v b) <$> each p.M fun b => if .inl b = a then pure True else
    links (.test r (party a) {party (.inl b)} (fun _ => z b) (τ b))

variable (sees : Role p → Prop) (cap : ℕ)
/-- A stream, zero past its end. -/
def stream (v : Fin p.len → Fq) (x : ℕ) : Fq := if h : x < p.len then v ⟨x, h⟩ else 0
/-- The streams of take `k` of the batch `rid` (or of key generation) between party `a` and the helpers, and in setting B
the holders too at key generation's take 0. -/
def streams (r : Run p) (rid : Option Digest) (k : ℕ) (a : Role p) (out : Bool) : Code p L κ (Role p → ℕ → Fq) :=
  if h : k < 8 then eachOf fun b => if sees b ∧ (b.isLeft ∨ rid = none ∧ k = 0 ∧ p.settingA = false) then
    match rid with
    | some rid => stream <$> use r a b out (.deal rid ⟨k, h⟩)
    | none => stream <$> use r a b out (.keyDeal r ⟨k, h⟩)
  else pure 0 else pure 0
/-- Before a dealing or a take, the process reads its streams, and at key generation's first dealing its key and blind. -/
def prepare {k : ℕ} (x : Proc p L k) (dealing : Bool) : Code p L κ (Proc p L k) := do
  let y := x.core
  if dealing then
    let nm ← streams sees y.run x.rid y.dealNamed.length y.party true
    let x := { x with core := { y with dealNamed := y.dealNamed ++ [nm] } }
    if x.rid = none ∧ y.dealNamed = [] ∧ sees y.party then do
      let key ← if (holderOf y.party).isSome then use y.run y.party y.party true (.key y.run) else pure 0
      let blind ← if y.party.isLeft then use y.run y.party y.party true (.blind y.run) else pure 0
      pure { x with key, blind }
    else pure x
  else
    let nm ← streams sees y.run x.rid y.takeNamed.length y.party false
    pure { x with core := { y with takeNamed := y.takeNamed ++ [nm] } }

/-- One step of helper `j`'s process `x`, number `n`, whose plan stands at `c`. `node` is the hash input that takes an input
into the digest, `echo` the text of an echo, `sent` what a dealing sends, and `last` what the last echo of key generation
sends the holders. The rules are those of `Engine.stepPlan`, with MACs in place of the log. -/
def stepProc {k : ℕ} {α : Type} (n : PId) (j : Fin p.M) (node : Digest → Input k → Node p) (echo : Text p)
    (sent : Proc p L k → Deal.Count → List (List Fq)) (last : List (List Fq)) (c : Plan k Fq α) (st : Step p) (x : Proc p L k) :
    Code p L κ (Sent p × Proc p L k) :=
  let V := x.core.view; let r := x.core.run
  let next (x : Proc p L k) (i : Input k) : Code p L κ (Proc p L k) := do
    let dg ← if i matches .coin _ then pure x.dg else hash (node x.dg i)
    pure { x with core := { x.core with view := V ++ [i] }, dg }
  let halt : Proc p L k := { x with core := { x.core with halted := true } }
  let moved (named : Role p → ℕ → Fq) (y : Proc p L k) : Code p L κ (Sent p × Proc p L k) :=
    (fun _ => (([], 0), y)) <$> signal (.moved n st named)
  let tags (z : Text p) : Code p L κ (Role p → Key) :=
    eachOf fun b => if b.isLeft ∧ b ≠ .inl j then tag r (.inl j) b z else pure 0
  if x.core.halted then pure (([], 0), x) else
  match st, c with
  | .deal, .deal a b _ => do
    let y ← prepare sees x true
    let v ← signal (.values n st (y.core.dealNamed.getLastD 0) (sent y ⟨a, b⟩))
    pure ((v, 0), ← next { y with core := { y.core with counts := y.core.counts ++ [⟨a, b⟩] } } .dealt)
  | .take got, .take _ => do
    let y ← prepare sees x false
    moved (y.core.takeNamed.getLastD 0) (← next { y with core := { y.core with got := y.core.got ++ [got] } } .taken)
  | .send, .show v _ => (fun o => ((o, 0), x)) <$>
      signal (.values n st 0 [v.mapIdx fun i y => y.value - (x.held V (takesIn V - 1)).2 (coversUsed V + i)])
  | .shown o, .show v _ => do moved 0 (← if o.length = v.length then next x (.shown (o.map lanesOf)) else pure halt)
  | .echo, .echo _ => do
    let o ← signal (.values n st 0 last)
    pure ((o, ← tags echo), { x with made := V.length :: x.made })
  | .pass τ, .echo _ => if V.length ∈ x.made then do
      if ← tested r (.inl j) (fun _ => echo) τ then moved 0 (← next x .echoed) else pure (([], 0), x)
    else pure (([], 0), x)
  | .send, .list v _ => (fun o => ((o, 0), x)) <$> signal (.values n st 0 [v.map (·.1)])
  | .lists Ls, .list v _ => do
    let own := (← signal (.values n st 0 [v.map (·.1)])).headD []
    moved 0 (← if Opens j (own.zip (v.map (·.2))) Ls then next x (.listed (polysOf p.M v.length Ls)) else pure halt)
  | .toss, .coin t _ => do moved 0 (← next x (.coin (← ask (.coin x.dg t))))
  | .send, .sealed v _ => do
    let o ← signal (.values n st 0 (if x.rid = none then [v.map (·.1)] else []))
    if x.rid = none then pure ((o, ← tags (.sealed r x.dg (o.headD []))), { x with made := V.length :: x.made })
    else pure ((o, 0), halt)
  | .sealed Ls τ, .sealed v _ => if x.rid = none ∧ V.length ∈ x.made then do
      if ← tested r (.inl j) (fun b => .sealed r x.dg (Ls b)) τ then
        let own := (← signal (.values n st 0 [v.map (·.1)])).headD []
        moved 0 (← if Opens j (own.zip (v.map (·.2))) Ls then next x (.sealed (polysOf p.M v.length Ls)) else pure halt)
      else pure (([], 0), x)
    else pure (([], 0), x)
  | _, _ => pure (([], 0), x)

variable (H : Bytes → Out) (expandA : Rho → Mat) (sl : Key.Slots L)
/-- A step of a process, as `Engine.procStep`. At its last echo of key generation a helper names the key, makes its echo on
that name, and in setting B sends each holder its masked values and masks' points under a MAC that covers them. -/
def procStep (n : PId) (st : Step p) (s : State p L) : Code p L κ (Sent p × State p L) :=
  match n with
  | .inl n => match s.batches[n]? with
    | some x => match x.core.party, x.rid with
      | .inl j, some rid => (fun y => (y.1, { s with batches := s.batches.set n y.2 })) <$>
          stepProc sees (.inl n) j .next (.echo rid x.dg) (fun y cnt => (List.finRange p.M).map
            (Deal.sent p.toGeometry cnt (y.core.streams y.table (.inr ()) x.core.dealNamed.length) j)) []
            (x.signAt expandA x.core.view) st x
      | _, _ => pure (([], 0), s)
    | none => pure (([], 0), s)
  | .inr n => match s.keys[n]? with
    | some x => match x.core.party with
      | .inl j => do
        let r := x.core.run; let c := x.keyAt expandA sl x.core.view
        let s := match st, c with
          | .send, .sealed .. => if x.core.halted ∨ r ∈ s.born then s else { s with born := s.born ++ [r] }
          | _, _ => s
        let sent (y : Proc p L 1) (cnt : Deal.Count) : List (List Fq) :=
          if x.core.dealNamed = [] then (List.finRange p.M).map (formsSent sl y.table y.core)
          else (List.finRange p.M).map (Deal.sent (Key.geo p.M p.h) cnt (y.core.streams y.table (.inr ()) x.core.dealNamed.length) j)
        match st, c with
        | .echo, .echo (.pass o) => if x.core.halted then pure (([], 0), s) else do
          let kid ← hash (.kid r x.dg (o.rho, o.t))
          signal (.kid j r kid x.core.view)
          let last := if p.settingA then [] else x.core.toHolders sl x.table o
          let ((v, τ), y) ← stepProc sees (.inr n) j .keyNext (.kid r kid) sent last c st { x with kid := some kid }
          let τ' ← eachOf fun b : Role p => match b with
            | .inr i => if p.settingA then pure 0 else
                tag r (.inl j) b (.toHolder r kid (o.rho, o.t) (v.headD []) (v.getD (i.val + 1) []))
            | .inl _ => pure (τ b)
          pure ((v, τ'), { s with keys := s.keys.set n y })
        | _, _ => (fun y => (y.1, { s with keys := s.keys.set n y.2 })) <$>
            stepProc sees (.inr n) j .keyNext (x.kid.elim (.keyEcho r x.dg) (.kid r)) sent [] c st x
      | .inr _ => match st with
        | .deal => if x.core.dealNamed = [] ∧ x.core.halted = false then do
            let y ← prepare sees x true
            let v ← signal (.values (.inr n) st (y.core.dealNamed.getLastD 0) ((List.finRange p.M).map (formsSent sl y.table y.core)))
            pure ((v, 0), { s with keys := s.keys.set n y })
          else pure (([], 0), s)
        | _ => pure (([], 0), s)
    | none => pure (([], 0), s)

/-- The take of an attempt's label at its signer, and the attempt's `D` modulo 1024 if its lane is live. -/
def State.took (s : State p L) (a : Attempt p) : Option (Take p L × Vec 6 Fq) :=
  (s.takes.find? fun y => y.i = a.1 ∧ y.run = a.2.1 ∧ y.lab = a.2.2.1).bind fun y =>
    ((y.rq.groups.idxOf? a.2.2.2.1).bind fun i => y.pub[i]?).bind fun P => if (P a.2.2.2.2).1 then none else some (y, (P a.2.2.2.2).2)
/-- A signer's share of an attempt: its masks from the senders, weighted as their points are at the lane. -/
def Take.share (y : Take p L) (a : Attempt p) : Layer.Share L p.N := Deal.handoffHeld y.rq.senders (y.masks a.2.2.2.1) a.2.2.2.2
/-- Signer `j`'s pad: the values `read i` of its pairs with the other signers, added by the lower and taken by the higher. -/
def pad {Γ : Type} [AddCommGroup Γ] (j : Fin p.N) (S : Finset (Fin p.N)) (read : Fin p.N → Bool → Code p L κ Γ) : Code p L κ Γ :=
  (fun v => ∑ i, v i) <$> each p.N fun i => if i ∈ S.erase j ∧ sees (.inr i) then
    (if j < i then read i true else Neg.neg <$> read i false) else pure 0

/-- The answer to every move. Processes and nonces number at most `cap` of each kind. -/
def answerWith : (mv : Move p L κ) → State p L → Code p L κ (mv.Reply × State p L)
  | .oracle x, s => (·, s) <$> ask x
  | .raw x, s => (·, s) <$> links (.raw x)
  | .first x r keys, s => (·, s) <$> links (.first r (party x) keys)
  | .second x r fresh cts, s => (·, s) <$> links (.second r (party x) fresh cts)
  | .third x r cts tags, s => if (p.settingA = true → x.isLeft) ∧ s.keys.length < cap then do
      if ← links (.third r (party x) cts tags) then do
        let dg ← hash (.name r)
        signal (.keygen x r)
        pure (some s.keys.length, { s with keys := s.keys ++ [⟨.start x r 0 (fun _ => 0, 0), 0, 0, 0, none, none, dg, []⟩] })
      else pure (none, s)
    else pure (none, s)
  | .start j r t, s => match s.helperKey expandA sl j r with
    | some (kid, o) => if s.batches.length < cap then do
        let ν : Digest ← links (.nonce r (party (.inl j)) (.inl t))
        signal (.start j r t ν)
        pure (some (s.batches.length, ν),
          { s with batches := s.batches ++ [⟨.start (.inl j) r t (o.rho, o.t), 0, 0, ν, none, some kid, 0, []⟩] })
      else pure (none, s)
    | none => pure (none, s)
  | .join n ns, s => match s.batches[n]? with
    | some x => if x.rid = none ∧ ∃ j, x.core.party = .inl j ∧ ns j = x.nonce then do
        let rid ← hash (.batch (x.kid.getD 0) x.core.task ns)
        signal (.join n rid)
        pure ((), { s with batches := s.batches.set n { x with rid := some rid, dg := rid } })
      else pure ((), s)
    | none => pure ((), s)
  | .step n st, s => procStep sees expandA sl n st s
  | .handoff n rq, s => match s.batches[n]? with
    | some x => match x.core.party, x.rid with
      | .inl a, some rid => match x.signAt expandA x.core.view, s.helperKey expandA sl a x.core.run with
        | .pass outs, some (kid, key) =>
          if rq.Rules ∧ a ∈ rq.senders ∧ ∀ g ∈ rq.groups, g < x.core.task.val ∧ (n, g) ∉ s.spent then do
            let out (g : ℕ) : Option (Circuit.Out p.κ Fq) := if h : g < x.core.task.val then some (outs ⟨g, h⟩) else none
            let lab ← hash (.label kid rid rq (rq.groups.map fun g => ((out g).map pubOf).getD fun _ => (true, 0)))
            let masks ← rq.groups.mapM fun g => each p.N fun j => if j ∈ rq.signers ∧ sees (.inr j) then
              use x.core.run (.inl a) (.inr j) true (.handoff lab g) else pure 0
            let mask (g : ℕ) : Fin p.N → Layer.Share L p.N := masks.getD (rq.groups.idxOf g) 0
            let msgs ← signal (.handoff n lab mask (rq.groups.map fun g => Deal.handoffSent rq.signers (match out g with
              | some o => (o.xi, o.x, Layer.packE o.e, Layer.packMask (fun i => (o.m i).value), fun i =>
                  if i ∈ rq.signers then Layer.dot L (fun e => sl.elt (key.levels rq.level i e)) (L.pack (Layer.packE o.e, o.xi, o.x))
                  else 0)
              | none => 0) (mask g)))
            let τ ← each p.N fun j => if j ∈ rq.signers then tag x.core.run (.inl a) (.inr j) (.label lab) else pure 0
            pure ((msgs, τ), { s with spent := s.spent ++ rq.groups.map (n, ·) })
          else pure (([], 0), s)
        | _, _ => pure (([], 0), s)
      | _, _ => pure (([], 0), s)
    | none => pure (([], 0), s)
  | .nonce i r, s => if (s.holderKey expandA sl i r).isSome ∧ s.nonces.length < cap then do
      let ν : Digest ← links (.nonce r (party (.inr i)) (.inr (s.nonces.countP fun e => e.1 = i ∧ e.2.1 = r)))
      signal (.nonce i r ν)
      pure (some (s.nonces.length, ν), { s with nonces := s.nonces ++ [(i, r, ν, true)] })
    else pure (none, s)
  | .accept i r rid rq pub τ, s => match s.holderKey expandA sl i r, s.nonces.idxOf? (i, r, rq.nonces i, true) with
    | some (kid, _), some k => if rq.Rules ∧ i ∈ rq.signers then do
        let s := { s with nonces := s.nonces.set k (i, r, rq.nonces i, false) }
        let lab ← hash (.label kid rid rq pub)
        let ok : Prop ← links (.test r (party (.inr i)) (rq.senders.image fun a => party (.inl a)) (fun _ => .label lab) τ)
        if ok then do
          let masks ← rq.groups.mapM fun g => each p.M fun a => if a ∈ rq.senders ∧ sees (.inl a) then
            use r (.inr i) (.inl a) false (.handoff lab g) else pure 0
          let y : Take p L := ⟨i, r, lab, rq, pub, fun g => masks.getD (rq.groups.idxOf g) 0⟩
          signal (.accept y True)
          pure (true, { s with takes := s.takes ++ [y] })
        else (fun _ => (false, s)) <$> signal (.accept ⟨i, r, lab, rq, pub, 0⟩ False)
      else pure (false, s)
    | _, _ => pure (false, s)
  | .receive i r kid pk y m τ, s => if p.settingA = false ∧ ((s.keyProc (.inr i) r).map (·.core.dealNamed ≠ [])) = some true ∧
        (s.accepted.find? fun y => y.1 = i ∧ y.2.1 = r).isNone then do
      if ← tested r (.inr i) (fun a => .toHolder r kid pk (y a) (m a)) τ then do
        let st ← streams sees r none 0 (.inr i) false
        signal (.receive i r y m fun a => st (.inl a))
        let w := Deal.holderShare (fun a => ((y a).getD · 0)) fun a =>
          Deal.maskTaken (Deal.maskSeeds p.N p.T a.val) (fun _ => st (.inl a)) i (m a)
        pure (true, { s with accepted := s.accepted ++ [(i, r, kid, shares sl w, pk)] })
      else pure (false, s)
    else pure (false, s)
  | .round1 a msg, s => match s.took a with
    | some (y, _) => if s.msg1 a = none then do
        let d ← hash (.attempt y.lab a.2.2.2.1 a.2.2.2.2 msg)
        let v ← signal (.round1 a msg (y.share a).2.2.1)
        let z ← pad sees a.1 y.rq.signers fun i out => use y.run (.inr a.1) (.inr i) out (.pad1 d)
        pure (some (v + z), { s with msg1 := update s.msg1 a (some msg), chain := update s.chain a d })
      else pure (none, s)
    | none => pure (none, s)
  | .round2 a e, s => match s.took a, s.msg1 a, s.holderKey expandA sl a.1 a.2.1 with
    | some (y, D), some msg, some (_, key, rho, t) => if s.e2 a = none then do
        let mu ← digest (fun x => (pure (H x) : Code p L κ Out)) (PK.of (rho, expandA rho) t) msg
        let c := Wrapped.chal H mu (Layer.highOfPacked D e)
        let w := Layer.weight y.rq.signers a.1 • key.1
        let d ← hash (.reply (s.chain a) e)
        let v ← signal (.round2 a e ((y.share a).1 + 8 • scale c w, (y.share a).2.1 + 16 • (expandA rho).app (scale c w)))
        let z ← pad sees a.1 y.rq.signers fun i out => use y.run (.inr a.1) (.inr i) out (.pad2 d)
        pure (some (v + z), { s with e2 := update s.e2 a (some e), chain := update s.chain a d })
      else pure (none, s)
    | _, _, _ => pure (none, s)
  | .round3 a psi psi', s => match s.took a, s.msg1 a, s.e2 a, s.holderKey expandA sl a.1 a.2.1 with
    | some (y, D), some msg, some e, some (_, key, rho, t) => if s.v3 a = none then do
        let mu ← digest (fun x => (pure (H x) : Code p L κ Out)) (PK.of (rho, expandA rho) t) msg
        let w1 := Layer.highOfPacked D e
        let c := Wrapped.chal H mu w1
        let s' := { s with v3 := update s.v3 a (some (psi, psi')) }
        if Passes D t c (w1, psi, psi') then do
          let d ← hash (.replies (s.chain a) psi psi')
          let own ← if sees (.inr a.1) then do
              let g : L.F ← use y.run (.inr a.1) (.inr a.1) true (.draw d)
              let mask : Fin 640 → Fq ← ask (.lock d a.1 g)
              let K := ((s.keyProc (keyDealer a.1) a.2.1).map (·.key)).getD 0
              pure ((y.share a).2.2.2.1 + mask, Layer.lockOf L y.rq.signers a.1 (y.share a) key K g c t (L.pack (e, psi, psi')))
            else pure 0
          let v ← signal (.round3 a psi psi' (some own))
          let z ← pad sees a.1 y.rq.signers fun i out => use y.run (.inr a.1) (.inr i) out (.pad3 d)
          pure (v.map (· + z), s')
        else (·, s') <$> signal (.round3 a psi psi' none)
      else pure (none, s)
    | _, _, _, _ => pure (none, s)

/-! ## The game -/

/-- The message is signed under run `r`: every honest signer of a label that an honest signer took under that run has sent
round 1 for it on one group and lane. -/
def State.Signed (s : State p L) (r : Run p) (m : Bytes) : Prop :=
  ∃ y ∈ s.takes, y.run = r ∧ ∃ g l, ∀ j ∈ y.rq.signers \ p.Cs, s.msg1 (j, r, y.lab, g, l) = some m
/-- The lanes taken under run `r`: the live lanes of the labels that an honest signer took. -/
def State.lanes (s : State p L) (r : Run p) : Finset (Digest × ℕ × Fin p.κ) :=
  (s.takes.filter (·.run = r)).toFinset.biUnion fun y => ((y.rq.groups.toFinset ×ˢ univ).filter fun a =>
    (s.took (y.i, r, y.lab, a)).isSome).image (y.lab, ·)
/-- The adversary with the parties, as a program over the links, the oracle and the signals. -/
def served (𝒜 : Adversary p L κ) (keys : Party p → κ.EK) : Code p L κ ((Run p × Bytes × Sig) × State p L) :=
  (𝒜 keys).serve (answerWith (fun _ => True) cap H expandA sl) .empty
/-- The links pass on, the oracle is a private random oracle, and each signal is answered by its own value. -/
def wired : (x : Call p L κ) → Prog ((net p L).Ask κ ⊕ In p L) (Two Net.Ask.Reply In.Out) x.Reply
  | .inl x => call (R := Two Net.Ask.Reply In.Out) (.inl x)
  | .inr (.inl x) => call (R := Two Net.Ask.Reply In.Out) (.inr x)
  | .inr (.inr x) => pure x.own
/-- **The game on links.** The adversary wins as in the ideal game: with a signature that the stock verifier accepts under the
key of a run that counts, on a message that is not signed under that run, in a play with at most `count` runs that count and at
most `n` lanes taken under each. -/
def game (count n : ℕ) (𝒜 : Adversary p L κ) : (net p L).Client κ := fun keys => do
  let ((r, m, σ), s) ← aside In.law ((served cap H expandA sl 𝒜 keys).via wired)
  let pk := s.keyOf expandA r
  pure ((← accepts (fun x => pure (H x)) 55 (PK.of pk.1 pk.2) m σ) ∧ r ∈ s.born ∧ ¬ s.Signed r m ∧
    s.born.length ≤ count ∧ ∀ r' ∈ s.born, #(s.lanes r') ≤ n)
end GyreHelped.Links
