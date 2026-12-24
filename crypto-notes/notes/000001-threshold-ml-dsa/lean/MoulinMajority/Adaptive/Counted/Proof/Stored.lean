import MoulinMajority.Adaptive.Counted.Calls
import MoulinMajority.Adaptive.Further
/-! # The simulator with stored tables

The simulator for falls, behind the front, as two layers. The book keeps the draws of each session under its identifier and the
records of the sessions that have passed their commit point. The steps play the parties, name each session by its identifier, and at a fall
visit the committed sessions of one committee. -/
open Common Moulin Moulin.Proof.Box MoulinMajority.IdealSigner
noncomputable section
namespace MoulinMajority.Adaptive.Stored
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {α : Type}

/-- The calls of the steps: a call of the ideal signer, the draws for a new session, a read and a change of them, and a new record,
a read of a record and a move added to it. -/
inductive Note (G : Setup)
  | box (x : IdealSigner.Call) | fresh (I : SessionId G) | coins (I : SessionId G)
  | recoin (I : SessionId G) (dith : Party G → Fin 64 → Pair) (wide : Party G → Fin 1301 → ℤ)
  | mark (no : ℕ) (y : Moved G) | marked (no : ℕ) | bump (no : ℕ) (v : OutputShares)
abbrev Note.Reply : Note G → Type
  | box x => x.Reply | fresh _ => Table G | coins _ => Option (Coins G) | marked _ => Option (Moved G) | _ => Unit
def Note.isOra : Note G → Bool | box x => x.isOra | _ => false
/-- The draws by session, without the streams, and the records by their number in the order of commits. -/
structure Book (G : Setup) where (coins : List (SessionId G × Coins G)) (marks : ℕ → Option (Moved G))
def Book.answer : (x : Note G) → Book G → OverIdeal (x.Reply × Book G)
  | .box x, b => (·, b) <$> call x
  | .fresh I, b => (fun ω => (ω.T, { b with coins := (I, { ω with T := 0 }) :: b.coins })) <$> sample (coinLaw G)
  | .coins I, b => pure (b.coins.lookup I, b)
  | .recoin I e v, b => pure ((), { b with coins := b.coins.map fun y => if y.1 = I then (I, { y.2 with dith := e, wide := v }) else y })
  | .mark no y, b => pure ((), { b with marks := update b.marks no (some y) })
  | .marked no, b => pure (b.marks no, b)
  | .bump no v, b => pure ((), { b with marks := update b.marks no ((b.marks no).map fun y => { y with total := y.total + v, secret := y.secret + v }) })
def book (G : Setup) : Layer Unit (Note.Reply (G := G)) Box.Output Unit IdealSigner.Call.Reply Box.Output :=
  ⟨Book G, Empty, Nothing, fun _ => pure (), fun _ => pure ((), ⟨[], fun _ => none⟩), fun x b => lowered (b.answer x), fun o _ => pure o⟩

/-- Programs that call the book. -/
abbrev Over (G : Setup) := Prog (Note G) Note.Reply
def up (p : OverIdeal α) : Over G α := p.via fun x => call (Note.box x)
section
variable [Bad]
def ahead (a : OnlineRun G) (x : Step) (s : State G) : Over G (State G) := do
  let .batch _ key _ := a.transcript.task | pure s
  let some y ← call (Note.marked a.own.1) | pure s
  let M ← if x matches .accept _ then up (viaIdeal (call (Ora.a key.rho))) else pure 0
  let v ← up (Sim.step key a y.secret x M)
  call (Note.bump a.own.1 v)
  pure { s with runs := s.runs.map fun b => if b.own.1 = a.own.1 then { b with own := (b.own.1, b.own.2 + vanishing key.committee b.party • v) } else b }
def hooks : Hooks G (Over G) := ⟨fun p => up (viaIdeal p), fun _ => pure 0, ahead⟩
/-- The dithers of party j in the session I. -/
def dithers (I : SessionId G) (j : Party G) : Over G (ℕ → Pair) := (·.elim 0 fun ω => nth (ω.dith j)) <$> call (Note.coins I)
/-- The first commit in the session I. -/
def opening (I : SessionId G) (w : World G) (a : PrepRun G) (κ : PrepResult G) : Over G (Party G → OutputShares) := do
  let some ω ← call (Note.coins I) | pure 0
  call (Note.mark w.committed.length (← up (Sim.opening w a κ 0 ω)))
  pure 0
/-- The entry with what the party adds as it passes the commit point of the session I. -/
def adding (I : SessionId G) (e : Entry G) : Over G (Entry G) := do
  let some y ← call (Note.marked e.runNo) | pure e
  let some ω ← call (Note.coins I) | pure e
  pure { e with out := e.out + Moved.added { y with crew := I.1.parties } ω e.transcript.task e.party }
/-- The surroundings of a move in the session I. -/
def around (I : SessionId G) : Mode G (StateT (State G) (Over G)) where
  table _ s := (·, s) <$> call (Note.fresh I)
  dither _ a s := (·, s) <$> dithers I a.party
  takes t j s := pure ((s.share t j).isSome, s)
  firstCommit w a κ s := (·, s) <$> opening I w a κ
  enter e s := do State.enter hooks (← adding I e) s
  online := State.answer hooks
end
/-- The session in which a move takes place. Only a reply reads it. -/
def session (w : World G) : Move G → SessionId G := fun x => (match x with
  | .reply c r _ => w.runs[c]?.bind fun a => Transcript.sid ⟨a.transcript.task, r :: a.transcript.past⟩
  | _ => none).getD (.keygen 0, fun _ => none, 0)

section
variable (D : Finset (Party G)) (j : Party G) (S : SessionView G) (d : Transcript G)
open Patch
/-- The streams after the move of the deals. -/
def shifted (total : OutputShares) (T : Table G) : Table G := T + shift D j d (delta d total)
/-- The pads of the openings move so that each padded sum stays, where h is the least party outside D and j. -/
def repadded (h : Party G) (e : Party G → Fin 64 → Pair) (T T' : Table G) : Table G := letI := Bad.of D; let t := d.task
  T' + ∑ n : Fin 32, movePads (if t.slots = 0 ∨ n.val = 7 then t.dealers.toFinset else t.parties) (.opening n) h
    fun i => (speech D S d T e i n).sum - (speech D S d T' e i n).sum
/-- The dithers after the roles have passed. -/
def passed (e : Party G → Fin 64 → Pair) (i : Party G) (c : Fin 64) : Pair := if Live d c then e (source D j d i) c else e i c
/-- The pads of the rounding move so that each rounded pair goes with its role and each rounding message stays. -/
def rerounded (h : Party G) (e : Party G → Fin 64 → Pair) (T T₃ : Table G) : Table G := letI := Bad.of D; let t := d.task
  let X (T : Table G) (i : Party G) := t.plan.additiveShare t i (holds D S d T e i)
  let T₄ := T₃ + movePads t.rounders .rounding h fun i => cut (2816 * t.candidates, 0)
    (ofP fun n => X T (if Live d (n / 2816) then source D j d i else i) n - X T₃ i n)
  T₄ + movePads t.rounders .rounding h fun i =>
    t.plan.roundingMessage t i (holds D S d T e i) - t.plan.roundingMessage t i (holds D S d T₄ (passed D j d e) i)
/-- The role of the wide masks passes from j. -/
def Role (t : Task G) : Prop := letI := Bad.of D; t.attempts = 0 ∧ t.IsLeader j
/-- The streams with j take up the further pads and the move of the wide masks. -/
def relate (h : Party G) (y : Moved G) (ω : Coins G) (T₅ : Table G) : Table G := letI := Bad.of D; let t := d.task
  T₅ + (fun a b => if a ∈ t.parties \ D ∧ b ∈ t.parties \ D ∧ (a = j ∨ b = j) then lateOf ω.π a b else 0) +
    if Role D j t then movePads t.parties .online h (Pi.single j (((1, -1) : Twin) • (wideOf (ω.wide h) - y.own))) else 0
/-- The draws of the session after the fall of j, from its streams T. No cover moves. -/
def mended (y : Moved G) (ω : Coins G) (T : Table G) : Coins G := (d.task.parties \ insert j D).min.elim { ω with T := T } fun h =>
  { ω with T := relate D j d h y ω (rerounded D j S d h ω.dith T (repadded D S d h ω.dith T (shifted D j d y.total T)))
           dith := passed D j d ω.dith, wide := if Role D j d.task then ω.wide ∘ Equiv.swap j h else ω.wide }
end
/-- The state in which the session I has the streams T and the dithers e. -/
def replace (w : World G) (I : SessionId G) (T : Table G) (e : Party G → Fin 64 → Pair) : World G := { w with
  tables := w.tables.map fun y => if y.1 = I then (I, T) else y
  runs := w.runs.map fun a => if a.party ∈ a.transcript.task.rounders ∧ a.transcript.sid = some I ∧ 2 ≤ a.transcript.past.length ∧
    a.transcript.task.attempts ≠ 0 then { a with own := (a.own.1, nth (e a.party)) } else a }
/-- The patch of the session I, which is number no in the order of commits. -/
def patch (j : Party G) (z : Stand G) (x : ℕ × SessionId G) : Over G (Stand G) := do
  let D := z.fallen; let no := x.1; let I := x.2
  let some a := z.w.runs.find? fun a : PrepRun G => a.transcript.sid = some I ∧ a.result.isSome | pure z
  let some y ← call (Note.marked no) | pure z
  let some ω ← call (Note.coins I) | pure z
  let ω' := mended D j (z.w.sessionView Task.plan a.transcript) a.transcript y ω ((z.w.tables.lookup I).getD 0)
  call (Note.recoin I ω'.dith ω'.wide)
  pure { z with
    w := replace z.w I ω'.T fun i => if i ∈ D then ω.dith i else ω'.dith i
    s := { z.s with runs := z.s.runs.map fun b : OnlineRun G =>
      if b.own.1 = no then { b with own := (no, Patch.handOver D j I.1 y ω b.party b.own.2) } else b } }
/-- The key generations and batches of committee ρ that have passed their commit point, with their numbers, oldest first. -/
def due (l : List (SessionId G × (Party G → OutputShares))) (ρ : ℕ) : List (ℕ × SessionId G) :=
  (l.zipIdx.filter fun y => y.1.1.1.committee = ρ ∧ y.1.1.1.receivers = ∅).map fun y => (y.2, y.1.1)
def answer : (x : Act G) → Stand G → Over G (x.Reply × Stand G)
  | .move x, z => letI := Bad.of z.fallen; z.move hooks (around (session z.w x)) x
  | .fall j, z => if z.May j then (fun z => (some (z.history j), z.without j)) <$> (due z.w.committed (G.committee j)).foldlM (patch j) z
      else pure (none, z)
/-- The runs that have begun, each with its party and task. -/
def begun (z : Stand G) : List (Party G × Task G) := z.w.runs.map fun a => (a.party, a.transcript.task)
def ending (o : Win) (z : Stand G) : Over G Box.Output :=
  up (if z.Counts o then (letI := Bad.of z.fallen; Sim.last o z.s) else pure ⟨none, []⟩)
def low (p : Over G α) : Prog (Note G ⊕ Empty) (Two Note.Reply Nothing) α := p.via fun y => call (Sum.inl y)
/-- The steps, with the front and the trimming of the output. -/
def steps (G : Setup) (all : Bool) : Layer Unit (Counted.Call.Reply (G := G)) Win Unit (Note.Reply (G := G)) Box.Output :=
  ⟨Stand G, Empty, Nothing, fun _ => pure (), fun _ => pure ((), .init),
    fun x z => low ((fun r => (x.shown (begun z) r.1, r.2)) <$> answer x.act z), fun o z => low (ending (trim all o) z)⟩
/-- The two layers have the distribution of the simulator behind the front. -/
def SameLaw : Prop := ∀ (G : Setup) all (A : Counted.Adversary G Win), G.Fit →
  Quantum.Same ((trimmedFalls G all).run ((Counted.front G Win).run A) ()) (((steps G all).comp (book G)).run A ())
end MoulinMajority.Adaptive.Stored
