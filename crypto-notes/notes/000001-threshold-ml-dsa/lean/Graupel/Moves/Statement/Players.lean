import Graupel.Moves.Statement.Stores
/-! # Graupel under adaptive corruption across resharing: the parties' code over the key stores, and the reduction to the hash

The layer players is the game with the key stores taken out. The reduction to the hash runs it over real stores, and each
reduction to ML-KEM over stores with hidden keys. It tests all pairs of hashed inputs before each call of a store; a sorted
table makes the same test. -/
noncomputable section
namespace Graupel.Reshare.Moves
open Classical Finset Function Common Common.Threshold
open Common (Layer Nothing)
open Graupel.Reshare.AfterKeygen (dealing machines title)
open Graupel.Tamper.Release (Test)
variable {E : Evaluator} {L : Line} {kem : Kem} {Q α β : Type} {R : Q → Type} (F : Prims E L kem.CT) (S : Source)

/-- The program in which each draw of a string of 48 bytes gives this string. A step draws at most one. -/
def fed (string : Seed) : Prog Q R α → Prog Q R α
  | .ret a => .ret a
  | .draw (β := β) p k => if h : Seed = β then fed string (k (h ▸ string)) else .draw p fun b => fed string (k b)
  | .ask x k => .ask x fun r => fed string (k r)
/-- The inputs of a machine's steps, each with its run, its string and the list of keys that it read, newest first. -/
abbrev Past (L : Line) (kem : Kem) := List (ℕ × Input' L kem × Seed × (Seat L → kem.EK))
/-- The present state and all earlier ones, from the first state m and the inputs. -/
def history (m : Machine E L kem) : Past L kem → Prog (Query kem.CT) Query.Ans (Machine E L kem × List (Machine E L kem))
  | [] => pure (m, [])
  | y :: l => history m l >>= fun s => (fun r => ((r.1.2, r.2), s.1 :: s.2)) <$>
      (fed y.2.2.1 ((knowing F y.2.2.2 s.1.1).step y.1 y.2.1)).serve (answers F y.2.2.2 m.1.seat.2) s.1.2
/-- The game's tests on the log for a step and for a call of the list of keys. -/
def Steps (w : Log (scheme F)) (i : Seat L) (run : ℕ) (x : Input' L kem) : Prop :=
  ¬ w.Corrupt i ∧ (model F).allows w i run x ∧ (x.isLeft → ∀ t, ¬ w.Started i run t)
def enrol (w : Log (scheme F)) (c : Option (Seat L)) (x : Entry L kem) (z : Roll L kem) : Option (Seat L → kem.EK) × Roll L kem :=
  if ∀ i ∈ c, w.Corrupt i then (some (z.after w.Corrupt x).1, z.after w.Corrupt x) else (none, z)
/-- The mark of each run in which a stream was read, and the machines that hold a share of a sharing of the key. -/
structure Marks (L : Line) where (runs : Digest → Option Bool) (holds : Seat L → Bool)
def Marks.start : Marks L := ⟨fun _ => none, fun s => s.1 = 0⟩
/-- The mark of the run rid when the machine s reads a stream in it under the number me. The first reader sets it: a run
moves a sharing of the key if this reader is an old signer that holds a share of one. -/
def Marks.of (f : Marks L) (s : Seat L) (me : Number) (rid : Digest) : Bool := (f.runs rid).getD (f.holds s ∧ me.val < 128)
/-- The marks after a step of c in its run r with the output y. -/
def Marks.after (f : Marks L) (c : Core E L) (r : ℕ) (y : Output ⊕ Reply kem.CT) : Marks L :=
  match y, c.runs r with
  | .inr (.points ..), .joined o rid | .inr (.bytes _), .joined o rid => { f with runs := update f.runs rid (some (f.of c.seat o.me rid)) }
  | .inr (.stored _), .listed o rid .. => { f with holds := update f.holds c.seat (f.of c.seat o.me rid) }
  | _, _ => f
/-- The inputs of the hash and the strings of batches and runs. -/
structure Trace (E : Evaluator) (L : Line) where (hashed : List (Hashed E L)) (strings : List Seed)
/-- No two inputs have one hash, no string repeats, and no new handle is the picked one. -/
def Trace.Alive (l : Trace E L) (handle : Option Digest) : Prop := (∀ x ∈ l.hashed, ∀ y ∈ l.hashed, F.hash x = F.hash y → x = y) ∧
  l.strings.Nodup ∧ ∀ h ∈ handle, ∀ view lists, .inr (.handle view lists) ∈ l.hashed → F.hash (.inr (.handle view lists)) ≠ h
variable (L kem) in
/-- Programs that call the stores and the random oracles. -/
abbrev Over := Prog (Door L kem ⊕ Oracles) (Two Door.Reply Oracles.Ans)
def door (x : Door L kem) : Over L kem x.Reply := call (Sum.inl x)
/-- The oracles of the game, where the stores answer for the PRF. -/
def oracles : (z : Query kem.CT) → Over L kem z.Ans | .inl z => call (Sum.inr z) | .inr z => door (.ask z.1 z.2)
instance (x : KeyCall L kem.CT) [Nonempty kem.CT] : Nonempty x.Ans := by
  cases x <;> first | infer_instance | exact ⟨(PrfInput.dist _).support_nonempty.some⟩ | (rename_i d _; cases d <;> infer_instance)
instance : Nonempty kem.CT := ⟨(kem.encaps kem.keygen.support_nonempty.some.1 0).1⟩
/-- The answers to the calls of machine s. They list the inputs of the hash and the strings, and they name the mark of a run
before a stream is read. Once the trace is not alive,
the stores are no longer called. -/
def serving (handle : Option Digest) (s : Seat L) (ek : Seat L → kem.EK) (holds : Bool) :
    (x : Ask E L kem.CT) → Trace E L → Over L kem (x.Ans × Trace E L)
  | .oracle z, l => (·, l) <$> call (Sum.inr z)
  | .hash x, l => pure (F.hash x, { l with hashed := x :: l.hashed })
  | .key x, l => let l : Trace E L := match x with
      | .sign _ (.coins _ string .coinOpener _) | .draw _ string .nonce _ => { l with strings := string :: l.strings } | _ => l
    (·, l) <$> if l.Alive F handle then
      (match x with | .point _ me _ rid _ => door (.join rid (holds ∧ me.val < 128)) | _ => pure ()) >>= fun _ => door (.key s ek x) else pure (Classical.arbitrary _)
/-- Before the change: the keys, the dealer's shares, the log and the list of keys. -/
structure Waiting where (κ : Keys) (x : Party → RQ) (log : Log (scheme F)) (roll : Roll L kem)
/-- After it: the keys, the picked handle, the log, the list of keys, the cores at the change and now, the inputs, the
marks, the record and the trace. -/
structure Players where
  (κ : Keys) (handle : Option Digest) (log : Log (scheme F)) (roll : Roll L kem) (start core : Seat L → Core E L)
  (past : Seat L → Past L kem) (marks : Marks L) (record : List (Release.Entry L)) (trace : Trace E L)
/-- The share of a machine, or 0. -/
def shareOf (c : Core E L) : RQ := c.held.elim 0 (·.secrets.share)
/-- The answers before the change. -/
def waiting : (x : Move (scheme F)) → Waiting F → Over L kem (x.Reply × Waiting F)
  | .oracle z, g => (·, g) <$> oracles z
  | .step .., g => pure (none, g)
  | .corrupt i, g => if ¬ g.log.Corrupt i then (fun (ring : Ring kem) => (some (bare ((machines F g.log.pub.2 g.κ.table 0 g.x i, ring), [])),
      { g with log := g.log.add (.corrupt i) })) <$> door (.fall i 0) else pure (none, g)
  | .ideal c x, g => let r := enrol F g.log c x g.roll; pure (r.1, { g with roll := r.2 })
/-- The answers after it. A step runs the party's code on a fresh string. A corruption gets the machine's first store, and
runs its earlier steps again to form its history. -/
def playing (test : Test E) : (x : Move (scheme F)) → Players F → Over L kem (x.Reply × Players F)
  | .oracle z, g => (·, g) <$> oracles z
  | .step i run x, g => if Steps F g.log i run x then do
      let roll := g.roll.after g.log.Corrupt (.inr (told x)); let string ← sample (unif Seed)
      let y ← (fed string ((knowing F roll.1 (g.core i)).step run x)).serve 
        (serving F g.handle i roll.1 (g.marks.holds i))
        { g.trace with hashed := (told x).toList.map (fun r => .inr (roster roll.1 r)) ++ g.trace.hashed }
      let r := (y.1.1, notes g.log.pub.1.pk y.1.1)
      pure (some r, { g with
        log := g.log.add (.step i run x r.1 r.2), roll := roll, core := update g.core i y.1.2
        past := update g.past i ((run, x, string, roll.1) :: g.past i), marks := g.marks.after (g.core i) run r.1
        record := entries F test g.κ g.core (.step i run x) (some r) ++ g.record, trace := y.2 })
    else pure (none, g)
  | .corrupt i, g => if ¬ g.log.Corrupt i then door (.fall i (shareOf (g.core i))) >>= fun (ring : Ring kem) =>
      (fun h => (some h, { g with log := g.log.add (.corrupt i) })) <$> (history F (g.start i, ring) (g.past i)).via oracles
    else pure (none, g)
  | .ideal c x, g => let r := enrol F g.log c x g.roll; pure (r.1, { g with roll := r.2 })
/-- **The game over the stores.** The layer runs the dealer and the parties' steps, the evaluator among them, and keeps
all oracles but the PRF as its own. pass says whether the change passes, and fin gives the output. -/
def players (test : Test E) (pass : Keys → Bool) (fin : Bytes × Sig → Players F → Prog Oracles Oracles.Ans β) (lost : β) :
    Layer (Table × (Seat L → kem.EK)) (Replies F S) (Bytes × Sig) (Seat L → kem.EK) (Door.Reply (L := L) (kem := kem)) β :=
  Adaptive.After.staged Oracles.dist (playing F test) (fun f g => (fin f g).via fun z => call (Sum.inr z)) lost
    (fun ek => (fun d => ((fill 0 d.1.table, ek), (⟨d.1, d.2, ⟨(d.1.table, ek), []⟩, ek, ∅⟩ : Waiting F))) <$>
      (dealing L).via fun z => call (Sum.inr (Sum.inl z)))
    (waiting F) (fun c g => (fun y => (y.1, { g with κ := withParts g.κ y })) <$> sample (S.draw c g.κ))
    fun d g => let t := d.table g.κ.table; let c := machines F g.log.pub.2 t (F.hash (title d.handle t)) (g.x + d.shares)
      (fun _ => (pass (d.moved g.κ), ⟨d.moved g.κ, d.handle, { g.log with pub := (t, g.log.pub.2) }, g.roll, c, c, fun _ => [], .start, [],
        ⟨[title d.handle t], []⟩⟩)) <$> door (.pick d.keys)
/-- The stores with real keys, over the PRF as a private oracle. fin reads the caller's output and their last state. -/
def real (fin : α → Vault L kem → β) : Layer (Seat L → kem.EK) (Door.Reply (L := L) (kem := kem)) α Unit R β where
  σ := Vault L kem
  Z := Key × PrfIn kem.CT
  V z := z.2.Ans
  ν z := z.2.dist
  first _ := (fun k => (k.1, .first k.1 k.2)) <$> closed (rings L kem)
  host := stores F (means (fun k x => call (Sum.inr (k, x))) fun _ _ k x => call (Sum.inr (k, x)))
  last a v := pure (fin a v)
/-- Two inputs of the list with one hash, and the records that the stores hashed. -/
def twins (l : List (Hashed E L)) : Option (Hashed E L × Hashed E L) := (l ×ˢ l).find? fun x => x.1 ≠ x.2 ∧ F.hash x.1 = F.hash x.2
def records (l : List (Event L kem.CT)) : List (Hashed E L) := l.filterMap fun | .recorded y => some (.inr y) | _ => none
/-- **The reduction to the hash** runs the players over these stores, and searches the trace and the records for a collision. -/
def toCollision : Layer (Table × (Seat L → kem.EK)) (Replies F S) (Bytes × Sig) Unit Nothing (Option (Hashed E L × Hashed E L)) :=
  (players F S (fun _ _ _ _ _ => True) (fun _ => true) (fun _ g => pure (twins F g.trace.hashed)) none).comp
    (real F fun o v => o.or (twins F (records v.log)))
/-- The caller of the stores that the reductions to ML-KEM run. Its output is not read. -/
def caller (A : Adversary F S) := (players F S (fun _ _ _ _ _ => True) (fun _ => true) (fun _ _ => pure ()) ()).run A
end Graupel.Reshare.Moves
