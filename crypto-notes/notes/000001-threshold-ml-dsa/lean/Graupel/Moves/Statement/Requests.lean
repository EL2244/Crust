import Graupel.Moves.Statement.Sums
/-! # Graupel under adaptive corruption across resharing: requests on single attempts

The requests and rules of Adaptive/Whole/Statement/Requests for many committees. A task names its committee and the sharing
on which it runs. The record on pads and the corrupted parties are kept for each committee. No key passes through these
requests: the caller keeps the keys, reads a value below once a holder of its key is corrupted, and gives a value that a
party first read under a known key. The lists of values μ, the test frees and the flags bad serve the games of the proof,
and no reply depends on them. -/
noncomputable section
namespace Graupel.Reshare.Moves.Wide
export Graupel.Proof.Sign (Name Top Public Output raised)
export Graupel.Proof.Up (Stem Pads Seeds seals handle)
export Graupel.Reshare.Moves.Sums (Place)
export Graupel.Falls.Wide (Handle Edge Toss part behind lead)
open Classical Finset Function Common Graupel.Adaptive Graupel.Falls Graupel.Proof
variable {Z σ β : Type} {R : Z → Type} {E : Evaluator} {L : Line}

/-! ## Public data -/
/-- The hash and the table. -/
structure Setting (E : Evaluator) where (F : Primitives E) (T : Table)
/-- A task with the committee c, and the name of the sharing on which it runs. -/
structure Job (L : Line) extends Task where (c : L.Place) (name : Digest)
/-- What a party fixes when it binds to a batch: the task, the commitments to the coin, the coin and the blocks. -/
structure Fixed (E : Evaluator) (L : Line) where (t : Job L) (l : ByParty Digest) (coin : Digest) (blocks : List E.Block)
/-- What a party has seen at step W1: the batch, the bodies, the attempts and μ. -/
structure Content (E : Evaluator) (L : Line) extends Fixed E L where (x : Bodies) (I : Finset Attempt) (μ : Bytes)
/-- What fixes the name of a pad: the view so far, the attempt, and the ciphertexts that the name hashes. -/
inductive Input (E : Evaluator) (L : Line)
  | w (B : Fixed E L) (a : Attempt)
  | value (W : Content E L) (o : Seeds) (a : Attempt) (ct : Ciphertext)
  | lock (W : Content E L) (o : Seeds) (v' : ByAttempt (Fin P4)) (a : Attempt) (ct : Ciphertext) (halves : Fin 5 → RQ)
  | response (W : Content E L) (o : Seeds) (v' : ByAttempt (Fin P4)) (a : Attempt) (ct : Ciphertext)
variable (P : Setting E)
/-- The digests that a party computes. -/
def Setting.tid (t : Job L) : Digest := P.F.hash (.task t.name t.toTask)
def Fixed.rid (B : Fixed E L) : Digest :=
  P.F.hash (.blocks (P.F.hash (.batch (P.tid B.t) B.l B.coin)) (B.blocks.map fun b => P.F.hash (.block b)))
def Content.view (W : Content E L) : Digest := P.F.hash (.request (P.F.hash (.bodies (W.rid P) W.x)) W.I W.μ)
def Content.told (W : Content E L) (o : Seeds) : Digest := P.F.hash (.openers (W.view P) o)
def Content.last (W : Content E L) (o : Seeds) (v' : ByAttempt (Fin P4)) : Digest := P.F.hash (.values (W.told P o) v')
/-- The batch, the attempt, the masked value and the context of an input. -/
def Input.batch : Input E L → Fixed E L | w B _ => B | value W .. | lock W .. | response W .. => W.toFixed
def Input.attempt : Input E L → Attempt | w _ a | value _ _ a _ | lock _ _ _ a .. | response _ _ _ a _ => a
def Input.masked : Input E L → Masked | w .. => .w | value .. => .value | lock .. => .lock | response .. => .response
def Input.context : Input E L → Context
  | w B a => ⟨B.rid P, a, 0⟩
  | value W o a ct => ⟨W.told P o, a, P.F.hash (.ciphertext ct)⟩
  | lock W o v' a ct halves => ⟨W.last P o v', a, P.F.hash (.lock (P.F.hash (.ciphertext ct)) fun k => P.F.hash (.half (halves k)))⟩
  | response W o v' a ct => ⟨W.last P o v', a, P.F.hash (.ciphertext ct)⟩
/-- The name at which the pads are read, and the signers. -/
def Input.name (x : Input E L) : Masked × Context := (x.masked, x.context P)
def Input.set (x : Input E L) : Finset Party := x.batch.t.signers
/-- One attempt at one party: the party, its string, the batch, the attempt and its block. -/
structure At (E : Evaluator) (L : Line) where (j : Party) (s : Seed) (B : Fixed E L) (a : Attempt) (b : E.Block)
/-- The same after step W2, with the view, the openers and the pick. -/
structure Live (E : Evaluator) (L : Line) extends At E L where (W : Content E L) (o : Seeds) (pick : Pick)
/-- The inputs on which this party sends, as its build forms them. -/
def Live.onValue (y : Live E L) : Input E L := .value y.W y.o y.a (E.valueAt y.j P.T y.b y.a.position y.pick.2)
def Live.products (y : Live E L) (l' : Fin P4) (k : Fin 5) : Ciphertext :=
  E.switch y.j P.T k (E.lockInput y.j P.T y.b y.a.position y.pick.2 l' k)
def Live.onLock (y : Live E L) (v' : ByAttempt (Fin P4)) (l' : Fin P4) : Input E L :=
  .lock y.W y.o v' y.a (E.valueAt y.j P.T y.b y.a.position y.pick.2) fun k => (y.products P l' k).2
def Live.onResponse (y : Live E L) (v' : ByAttempt (Fin P4)) : Input E L := .response y.W y.o v' y.a (P.T.ctResponse y.pick.2)

/-! ## The rules' memory -/
/-- A batch that a party began: the task, the number of its first block, the commitment to the coin, the list on which
it was opened, and what the coin gave. -/
structure Slot (E : Evaluator) (L : Line) where (t : Job L) (no : ℕ) (c : Digest) (l : Option (ByParty Digest)) (B : Option (Fixed E L))
/-- The steps that a party took on an attempt: the block with the commitment, the view with the message, whether the
message of W1 went out, the openers with the pick, whether v was sent, and the reported values. -/
structure Try (E : Evaluator) (L : Line) where
  (fixed : Option (E.Block × Digest)) (asked : Option (Content E L × Bytes)) (sent : Bool) (steered : Option (Seeds × Option Pick))
  (told : Bool) (closed : Option (ByAttempt (Fin P4) × Fin P4))
/-- The blocks begun so far, the batches, the string of each bound batch, the attempts, the honest signers of each
attempt whose w was fixed and the number of these attempts, the openers that are known, the commitments that were opened, the tasks, the
lists on which a coin was opened, the record on pads of each committee, the machine whose corruption is under way, the name of
each share, the values μ of opened and of released messages, and a flag for two tasks or batches with one hash,
for coins that are read too early and for a pad that is given too late. -/
structure Memory (E : Evaluator) (L : Line) where
  (next : ℕ) (slot : Party → Seed → Option (Slot E L)) (bound : Party → Fixed E L → Option Seed)
  (tries : Party → Fixed E L → Attempt → Try E L) (settled : Fixed E L → Attempt → Option (Finset Party)) (count : ℕ)
  (opener : Handle → Option Opener) (opened : Handle → Bool) (tasks : List (Job L)) (listed : List (Job L × ByParty Digest))
  (book : L.Place → Book (Input E L)) (falling : Option (Seat L)) (held : Seat L → Option Digest)
  (mus freed : List Bytes) (bad : Bool)
/-- The empty memory. -/
def Memory.start : Memory E L := ⟨0, fun _ _ => none, fun _ _ => none, fun _ _ _ => ⟨none, none, false, none, false, none⟩,
  fun _ _ => none, 0, fun _ => none, fun _ => false, [], [], fun _ => .start, none, fun _ => none, [], [], false⟩
namespace Memory
variable (m : Memory E L)
/-- The record of an attempt after a step. -/
def put (j : Party) (B : Fixed E L) (a : Attempt) (y : Try E L) : Memory E L :=
  { m with tries := update m.tries j (update (m.tries j) B (update (m.tries j B) a y)) }
/-- The records on pads, after f has changed that of committee c. -/
def booked (c : L.Place) (f : Book (Input E L) → Book (Input E L)) : L.Place → Book (Input E L) := update m.book c (f (m.book c))
/-- Party j of committee c may take a step: it is not corrupted, and no corruption is under way. -/
def Free (c : L.Place) (j : Party) : Prop := m.falling = none ∧ j ∉ (m.book c).marked
/-- The data of an attempt on which j has committed, with the handle and the commitment. -/
def at' (j : Party) (B : Fixed E L) (a : Attempt) : Option (At E L × Handle × Digest) := do
  let s ← m.bound j B; let y ← m.slot j s; let f ← (m.tries j B a).fixed; let h ← handle (some a.position) (y.no + a / 7)
  pure (⟨j, s, B, a, f.1⟩, h, f.2)
/-- The same once a challenge is picked. -/
def live (j : Party) (B : Fixed E L) (a : Attempt) : Option (Live E L) := do
  let u ← m.at' j B a; let w ← (m.tries j B a).asked; let o ← (m.tries j B a).steered; let p ← o.2
  pure ⟨u.1, w.1, o.1, p⟩
/-- The input of kind k on which j sent in this attempt. For w it is the attempt itself. -/
def input (j : Party) (B : Fixed E L) (a : Attempt) : Masked → Option (Input E L)
  | .w => some (.w B a)
  | .value => (m.live j B a).map (·.onValue P)
  | .lock => do let y ← m.live j B a; let v ← (m.tries j B a).closed; pure (y.onLock P v.1 v.2)
  | .response => do let y ← m.live j B a; let v ← (m.tries j B a).closed; pure (y.onResponse P v.1)
/-- All commitments of i are opened. -/
def Bare (i : Seat L) : Prop := (∀ s, ∀ y ∈ m.slot i.2 s, y.t.c = i.1 → ∀ h ∈ handle none y.no, m.opened h) ∧
  ∀ B a, ∀ u ∈ m.at' i.2 B a, B.t.c = i.1 → m.opened u.2.1
/-- The commitment whose opener is read at the point z, if any. -/
def owner (z : Place L) : Option Handle := ((m.slot z.j z.string).filter (·.t.c = z.c)).bind fun y => match z.u with
  | .coinOpener => if z.x = ⟨P.tid y.t, 0, 0⟩ then handle none y.no else none
  | .wOpener => y.B.bind fun B => (m.at' z.j B z.x.attempt).bind fun u =>
      if u.1.s = z.string ∧ z.x = ⟨B.rid P, z.x.attempt, 0⟩ then some u.2.1 else none
  | _ => none
/-- A commitment of i to w that is not opened holds its pads at the name n in committee r. -/
def Uses (r : L.Place) (n : Masked × Context) (i : Party) : Prop :=
  ∃ B a, ∃ u ∈ m.at' i B a, B.t.c = r ∧ n = (.w, ⟨B.rid P, a, 0⟩) ∧ ¬ m.opened u.2.1
/-- A new share is noted with its name. -/
def stored : (y : Deal.Call L) → y.Reply → Memory E L
  | .keep _ _ name, some r => { m with held := update m.held r (some name) }
  | _, _ => m
/-- At the change, the machines of committee 0 hold their shares under this name. -/
def dealt (name : Digest) : Memory E L := { m with held := fun s => if s.1 = 0 then some name else none }
end Memory

/-! ## Requests and rules -/
/-- The requests. A batch is named by the party's string until it is bound, and then by its data B. read asks for the value
of the PRF at x under a key of committee c that was hidden when x was first used, and give names this value if the key was
known by then. -/
inductive Call (E : Evaluator) (L : Line)
  | ora (z : Oracle) | read (c : L.Place) (x : PrfInput) | give (c : L.Place) (x : PrfInput) (v : x.Ans)
  | coin (j : Party) (s : Seed) (t : Job L) | reveal (j : Party) (s : Seed) (l : ByParty Digest)
  | toss (j : Party) (s : Seed) (o : ByParty Opener) | bind (j : Party) (s : Seed) | fix (j : Party) (B : Fixed E L) (a : Attempt)
  | ask (j : Party) (B : Fixed E L) (x : Bodies) (I : Finset Attempt) (msg : Bytes) | settle (W : Content E L) (a : Attempt)
  | bare (j : Party) (s : Seed) | unseal (j : Party) (B : Fixed E L) (a : Attempt) | emit (j : Party) (W : Content E L)
  | steer (j : Party) (B : Fixed E L) (a : Attempt) (o : Seeds) | tell (j : Party) (B : Fixed E L) (a : Attempt)
  | close (j : Party) (B : Fixed E L) (a : Attempt) (v' : ByAttempt (Fin P4))
  | mark (i : Seat L) | sync (j : Party) (B : Fixed E L) (a : Attempt) (k : Masked) | finish
/-- The replies, where none is a refusal or a failed test. -/
abbrev Call.Reply : Call E L → Type
  | ora z => z.Ans | read _ x => x.Ans | give .. | finish => Unit | coin .. => Option Digest | reveal .. => Option Opener | toss .. => Option (Fixed E L) | bind .. => Unit
  | fix .. => Option (Digest × Rounded) | ask .. => Option Bytes | settle .. | bare .. | .unseal .. | sync .. => Unit
  | emit .. => Option (ByAttempt Opener × ByParty Key) | steer .. => Option (Option Pick) | tell .. => Option ValueShare
  | close .. => Option (LockShare × ResponseShare) | mark _ => Option RQ
/-- These requests, and those on runs of resharing. -/
abbrev Both (E : Evaluator) (L : Line) := Call E L ⊕ Deal.Call L
abbrev Both.Reply : Both E L → Type := Two Call.Reply Deal.Call.Reply
/-- Marks the requests that answer an oracle call. -/
def Both.isOra : Both E L → Bool | .inl (.ora _) | .inl (.read ..) => true | .inl _ => false | .inr y => y.reads
/-- The parts in which the games and the layer differ, with a state σ of their own. Some read the memory before the step. -/
structure Code (R : Z → Type) (E : Evaluator) (L : Line) (σ : Type) where
  /-- The oracles below, the commitment oracle, the coin's oracle and the gate's oracle. -/
  (up : (z : Top) → Prog Z R (z.Ans engine)) (commit : Stem → Opener → σ → Prog Z R (Digest × Digest × Rounded))
  (coin : Memory E L → Digest → ByParty Digest → List Digest → σ → Prog Z R (Digest × σ))
  (gate : Digest → Party → Key → Attempt → σ → Prog Z R Opener)
  /-- A pad, a gate value or coins are read, and a pad or a gate value is given. -/
  (edge : L.Place → (k : Masked) → Context → Party → Party → σ → Prog Z R (k.Pad × σ))
  (value : Gate.Edge → σ → Prog Z R (Key × σ)) (look : (z : Place L) → Prog Z R z.Ans)
  (give : L.Place → Edge → Pads → σ → Prog Z R σ) (enter : Gate.Edge → Key → σ → Prog Z R σ)
  /-- Commits to a piece of the coin or to w, opens such a commitment, and tests an opener. -/
  (lot : Handle → Seat L → Seed → Digest → σ → Prog Z R (Digest × σ)) (fix : Handle → At E L → σ → Prog Z R ((Digest × Rounded) × σ))
  (bare : Handle → Seat L → Seed → Digest → σ → Prog Z R (Opener × σ)) («unseal» : Handle → At E L → σ → Prog Z R (Opener × σ))
  (test : Stem → Digest → Opener → σ → Prog Z R (Option (Digest × Rounded) × σ))
  /-- The steps of signing. -/
  (settle : Memory E L → Content E L → Attempt → σ → Prog Z R σ) (free : Digest → Party → Attempt → Opener → σ → Prog Z R σ)
  (emit : Party → Seed → Content E L → σ → Prog Z R ((ByAttempt Opener × ByParty Key) × σ))
  (tell : Memory E L → Live E L → σ → Prog Z R (ValueShare × σ))
  (close : Memory E L → Live E L → ByAttempt (Fin P4) → Fin P4 → σ → Prog Z R ((LockShare × ResponseShare) × σ))
  /-- A corruption: the share, and the pads of i on one input. -/
  (mark : Seat L → σ → Prog Z R (RQ × σ)) (sync : Memory E L → Input E L → Party → σ → Prog Z R σ)
  /-- The test for a release at one party. Only the games of the proof read it. -/
  frees : Live E L → Fin P4 → Prop
variable (c : Code R E L σ)
/-- The value at x under a key of committee r. A point that gave an opener gives it again. Coins are read only after the
corruption of their party has ended. -/
def Code.shown (m : Memory E L) (s : σ) (r : L.Place) : (x : PrfInput) → Prog Z R (x.Ans × Memory E L × σ)
  | .pad i j k x => (fun y => (y.1, { m with book := m.booked r (·.edge (Input.name P) Input.set (k, x) i j) }, y.2)) <$> c.edge r k x i j s
  | .gate i j d k => (fun y => (y.1, m, y.2)) <$> c.value ((i, j), d, k) s
  | .coins i string u x => (·, { m with bad := m.bad || decide ¬ (m.falling = none ∧ i ∈ (m.book r).marked) }, s) <$> match u with
    | .coinOpener => (m.owner P ⟨r, i, string, .coinOpener, x⟩).elim (c.look ⟨r, i, string, .coinOpener, x⟩) fun h => pure ((m.opener h).getD 0)
    | .wOpener => (m.owner P ⟨r, i, string, .wOpener, x⟩).elim (c.look ⟨r, i, string, .wOpener, x⟩) fun h => pure ((m.opener h).getD 0)
    | u => c.look ⟨r, i, string, u, x⟩
/-- A pad or a gate value is given. -/
def Code.given (m : Memory E L) (s : σ) (r : L.Place) : (x : PrfInput) → x.Ans → Prog Z R (Memory E L × σ)
  | .pad i j k x, v => ({ m with
      book := m.booked r (·.edge (Input.name P) Input.set (k, x) i j)
      bad := m.bad || decide (m.Uses P r (k, x) i ∨ m.Uses P r (k, x) j) }, ·) <$> c.give r ((k, x), i, j) (After.whole k v) s
  | .gate i j d k, v => (m, ·) <$> c.enter ((i, j), d, k) v s
  | .coins .., _ => pure (m, s)
/-- The oracles of the game. -/
def Code.oracle (m : Memory E L) (s : σ) : (z : Oracle) → Prog Z R (z.Ans × Memory E L × σ)
  | .H x => (·, m, s) <$> c.up (.inl (.inl (.inl (.h x))))
  | .expandA ρ => (·, m, s) <$> c.up (.inr (.a ρ))
  | .halvesSk seed => (·, m, s) <$> c.up (.inr (.main seed))
  | .halvesOk seed => (·, m, s) <$> c.up (.inr (.sub seed))
  | .coinCommit tid i o => (fun y => ((y.1, y.2.1), m, s)) <$> c.commit (.coin tid i) o s
  | .coin tid l pieces => (fun r => (r.1, m, r.2)) <$> c.coin m tid l pieces s
  | .blockId coin b => (·, m, s) <$> c.up (.inl (.inr (.name coin b)))
  | .streams id => (·, m, s) <$> c.up (.inl (.inr (.gen id)))
  | .wCommit rid a i o => (fun y => ((y.1, y.2.2), m, s)) <$> c.commit (.w rid a i) o s
  | .gate view i κ a => (·, m, s) <$> c.gate view i κ a s
  | .lockMatrix rid a ct tag => (·, m, s) <$> c.up (.inl (.inl (.inr ⟨((rid, a), ct), tag⟩)))
  | .zMask rid a i uk => (·, m, s) <$> c.up (.inl (.inl (.inl (.hide (rid, a) i uk))))
/-- Tests the openers o of the parties of a list against the commitments l, and gives the streams of the tests that pass. -/
def Code.tests (stem : Party → Stem) (l : ByParty Digest) (o : ByParty Opener) :
    List Party → σ → Prog Z R (ByParty (Digest × Rounded) × σ)
  | [], s => pure (fun _ => none, s)
  | k :: ks, s => c.test (stem k) ((l k).getD 0) ((o k).getD 0) s >>= fun r =>
      (fun t => (update t.1 k r.1, t.2)) <$> Code.tests stem l o ks r.2
/-- The memory once the honest signers H have sent the lock of attempt a of B at the value l': μ is listed if the test holds at each of them. -/
def Code.note (m : Memory E L) (B : Fixed E L) (a : Attempt) (H : Finset Party) (μ : Bytes) (l' : Fin P4) : Memory E L :=
  if ∀ k ∈ H, ∃ y ∈ m.live k B a, c.frees y l' then { m with freed := μ :: m.freed } else m
/-- The rules. Each step of a batch or an attempt comes once and in order, at a party that may step. A refusal changes
nothing. -/
def Code.serve : (x : Call E L) → Memory E L × σ → Prog Z R (x.Reply × Memory E L × σ)
  | .ora z, (m, s) => c.oracle m s z
  | .read r x, (m, s) => c.shown P m s r x
  | .give r x v, (m, s) => ((), ·) <$> c.given P m s r x v
  -- B1 and B2. Before it opens, the party names the entries of the list by one test each.
  | .coin j string t, (m, s) => match handle none m.next with
    | some h => if m.Free t.c j ∧ m.held (t.c, j) = some t.name ∧ m.slot j string = none ∧ j ∈ t.signers ∧
          L.t t.c ≤ #t.signers ∧ m.next + t.extra < caps.blocks then
        (fun r => (some r.1, { m with
          next := m.next + t.extra + 1, slot := update m.slot j (update (m.slot j) string (some ⟨t, m.next, r.1, none, none⟩))
          tasks := t :: m.tasks, bad := m.bad || decide (∃ t' ∈ m.tasks, t' ≠ t ∧ P.tid t' = P.tid t) }, r.2)) <$>
          c.lot h (t.c, j) string (P.tid t) s
      else pure (none, m, s)
    | none => pure (none, m, s)
  | .reveal j string l, (m, s) => match m.slot j string with
    | some y => match handle none y.no with
      | some h => if m.Free y.t.c j ∧ y.l = none ∧ ¬ m.opened h ∧ On (· ∈ y.t.signers) l ∧ l j = some y.c then do
          let t ← c.tests (.coin (P.tid y.t)) l (fun _ => none) y.t.signers.sort s; let r ← c.bare h (y.t.c, j) string (P.tid y.t) t.2
          pure (some r.1, { m with
            slot := update m.slot j (update (m.slot j) string (some { y with l := some l })), listed := (y.t, l) :: m.listed
            opener := update m.opener h (some r.1), opened := update m.opened h true }, r.2)
        else pure (none, m, s)
      | none => pure (none, m, s)
    | none => pure (none, m, s)
  -- B3 and B4.
  | .toss j string o, (m, s) => match m.slot j string with
    | some ⟨t, no, own, some l, none⟩ => if m.Free t.c j then do
        let r ← c.tests (.coin (P.tid t)) l o t.signers.sort s
        if ∀ k ∈ t.signers, (r.1 k).isSome then do
          let coin ← c.coin m (P.tid t) l (t.signers.sort.map fun k => ((r.1 k).getD 0).1) r.2
          let α ← Up.streams c.up coin.1 t.extra
          let B : Fixed E L := ⟨t, l, coin.1, List.ofFn fun b => E.eval P.T (α b)⟩
          pure (some B, { m with slot := update m.slot j (update (m.slot j) string (some ⟨t, no, own, some l, some B⟩)) }, coin.2)
        else pure (none, m, r.2)
      else pure (none, m, s)
    | _ => pure (none, m, s)
  | .bind j string, (m, s) => pure ((), ((m.slot j string).bind (·.B)).elim m fun B =>
      if m.Free B.t.c j ∧ (∀ b ∈ B.blocks, E.passes b) ∧ ∀ B', (m.bound j B').isSome → B'.rid P ≠ B.rid P then
        { m with
          bound := update m.bound j (update (m.bound j) B (some string))
          bad := m.bad || decide (∃ k B', (m.bound k B').isSome ∧ B' ≠ B ∧ B'.rid P = B.rid P) } else m, s)
  | .fix j B a, (m, s) => match (do
      let string ← m.bound j B; let y ← m.slot j string; let b ← B.blocks[a.val / 7]?
      let h ← handle (some a.position) (y.no + a / 7); pure ((⟨j, string, B, a, b⟩ : At E L), h)) with
    | some u => if m.Free B.t.c j ∧ (m.tries j B a).fixed = none then (fun r => (some r.1,
        m.put j B a { m.tries j B a with fixed := some (u.1.b, r.1.1) }, r.2)) <$> c.fix u.2 u.1 s else pure (none, m, s)
    | none => pure (none, m, s)
  -- W1: take the attempts, fix w once all honest signers have taken them on one view, open, and send.
  | .ask j B x I msg, (m, s) => if m.Free B.t.c j ∧ I.Nonempty ∧ ∀ a ∈ I, (m.tries j B a).asked = none ∧
        On (· ∈ B.t.signers) (x a).2 ∧ ∃ u ∈ m.at' j B a, (x a).2 j = some u.2.2 then
      (fun μ => (some μ, { m with tries := update m.tries j (update (m.tries j) B fun a => if a ∈ I then
        { m.tries j B a with asked := some (⟨B, x, I, μ⟩, msg) } else m.tries j B a) }, s)) <$> digest (Up.hashing c.up) P.T.pk msg
    else pure (none, m, s)
  | .settle W a, (m, s) => let H := W.t.signers \ (m.book W.t.c).marked
    if a ∈ W.I ∧ m.settled W.toFixed a = none ∧ H.Nonempty ∧ (∀ k ∈ H, (m.tries k W.toFixed a).asked.map (·.1) = some W) ∧
        (∀ i ∈ m.falling, m.Bare i) ∧ m.count < caps.tries then
      (fun s => ((), { m with
        settled := update m.settled W.toFixed (update (m.settled W.toFixed) a (some H)), count := m.count + 1
        book := m.booked W.t.c (·.all (Input.name P) Input.set (.w W.toFixed a)), mus := W.μ :: m.mus }, s)) <$> c.settle m W a s
    else pure ((), m, s)
  | .bare j string, (m, s) => match (do let y ← m.slot j string; let h ← handle none y.no; pure (y, h)) with
    | some (y, h) => if m.falling = some (y.t.c, j) ∧ ¬ m.opened h then (fun r => ((), { m with
        opener := update m.opener h (some r.1), opened := update m.opened h true }, r.2)) <$> c.bare h (y.t.c, j) string (P.tid y.t) s
      else pure ((), m, s)
    | none => pure ((), m, s)
  | .unseal j B a, (m, s) => match m.at' j B a with
    | some (u, h, _) => let H := (m.settled B a).getD ∅
      if ¬ m.opened h ∧ (j ∈ H ∨ m.falling = some (B.t.c, j)) then do
        let r ← (m.opener h).elim (c.unseal h u s) fun o => pure (o, s)
        let s ← (m.tries j B a).asked.elim (pure r.2) fun w => c.free (w.1.view P) j a r.1 r.2
        pure ((), { m with
          opener := update m.opener h (some r.1), opened := update m.opened h true
          book := if j ∈ H then m.book else m.booked B.t.c ((B.t.signers.erase j).sort.foldl
            fun b k => b.edge (Input.name P) Input.set (.w, ⟨B.rid P, a, 0⟩) (min j k) (max j k)) }, s)
      else pure ((), m, s)
    | none => pure ((), m, s)
  | .emit j W, (m, s) => match m.bound j W.toFixed with
    | some string => if m.Free W.t.c j ∧ W.I.Nonempty ∧
          ∀ a ∈ W.I, (m.tries j W.toFixed a).asked.map (·.1) = some W ∧ ¬ (m.tries j W.toFixed a).sent then
        (fun r => (some r.1, { m with tries := update m.tries j (update (m.tries j) W.toFixed fun a => if a ∈ W.I then
          { m.tries j W.toFixed a with sent := true } else m.tries j W.toFixed a) }, r.2)) <$> c.emit j string W s
      else pure (none, m, s)
    | none => pure (none, m, s)
  -- W2. If the party's own commitment is not opened, its opener is fetched only if the given one passes the test.
  | .steer j B a o, (m, s) => match m.at' j B a, (m.tries j B a).asked with
    | some (u, h, own), some (W, _) => if m.Free B.t.c j ∧ (m.tries j B a).sent ∧ (m.tries j B a).steered = none then do
        let t ← c.tests (.w (B.rid P) a) (W.x a).2 (o a) B.t.signers.sort s
        if ∀ k ∈ B.t.signers, (t.1 k).isSome then do
          let r ← (m.opener h).elim (c.unseal h u t.2) fun r => pure (r, t.2)
          let m := { m with opener := update m.opener h (some r.1) }
          if o a j = some r.1 ∧ (W.x a).2 j = some own then
            (fun p => (some p, m.put j B a { m.tries j B a with steered := some (o, p) }, r.2)) <$>
              Up.steer c.up P.T.A W.μ ((W.x a).1 - ∑ k ∈ B.t.signers, ((t.1 k).getD 0).2)
          else pure (none, m, r.2)
        else pure (none, m, t.2)
      else pure (none, m, s)
    | _, _ => pure (none, m, s)
  | .tell j B a, (m, s) => match m.live j B a with
    | some y => if m.Free B.t.c j ∧ ¬ (m.tries j B a).told then (fun r => (some r.1, { m.put j B a { m.tries j B a with told := true } with
        book := m.booked B.t.c (·.send (Input.name P) Input.set (y.onValue P) j) }, r.2)) <$> c.tell m y s else pure (none, m, s)
    | none => pure (none, m, s)
  -- W3. The input on z comes before that on the lock.
  | .close j B a v', (m, s) => match m.live j B a, v' a with
    | some y, some l' => if m.Free B.t.c j ∧ (m.tries j B a).told ∧ (m.tries j B a).closed = none then
        let x := y.onLock P v' l'
        let b := ((m.book B.t.c).send (Input.name P) Input.set (y.onResponse P v') j).send (Input.name P) Input.set x j
        let m' := { m.put j B a { m.tries j B a with closed := some (v', l') } with book := update m.book B.t.c b }
        (fun r => (some r.1, if b.Last Input.set x j then c.note m' B a (b.honest Input.set x) y.W.μ l' else m', r.2)) <$>
          c.close m y v' l' s
      else pure (none, m, s)
    | _, _ => pure (none, m, s)
  -- A corruption.
  | .mark i, (m, s) => if m.Free i.1 i.2 ∧ #(m.book i.1).marked + 1 < L.t i.1 then
      (fun r => (some r.1, { m with book := m.booked i.1 (·.mark i.2), falling := some i }, r.2)) <$> c.mark i s else pure (none, m, s)
  | .sync j B a k, (m, s) => match m.falling, m.input P j B a k with
    | some (r, i), some x => let b := m.book r; let H := b.honest Input.set x
      if r = B.t.c ∧ x ∈ b.seen ∧ i ∈ H ∧ (H.erase i).Nonempty ∧ (k = .lock → ∀ z ∈ m.input P j B a .response, i ∉ b.honest Input.set z) then
        let m' := { m with book := m.booked r (·.drop Input.set x i) }
        (fun s => ((), match x with
          | .lock W _ v' .. => if i ∉ b.sent x ∧ b.Last Input.set x i then c.note m' B a (H.erase i) W.μ ((v' a).getD 0) else m'
          | _ => m', s)) <$> c.sync m x i s
      else pure ((), m, s)
    | _, _ => pure ((), m, s)
  | .finish, (m, s) => pure ((), if ∀ i ∈ m.falling, m.Bare i ∧ ∀ x ∈ (m.book i.1).seen, i.2 ∉ (m.book i.1).honest Input.set x then
      { m with falling := none } else m, s)
end Graupel.Reshare.Moves.Wide
