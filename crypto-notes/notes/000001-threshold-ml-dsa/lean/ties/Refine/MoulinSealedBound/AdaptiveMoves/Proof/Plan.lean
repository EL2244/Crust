import Refine.MoulinSealedBound.AdaptiveMoves.Statement
import Refine.MoulinSealedBound.Moves.Proof.Plan
/-! # The plan of the proof

At fixed tables each step of the game on bytes is a function of the machine. The static proof ties the code to the static machine, whose names hold 62 bytes of the hash of a task. Here each process has its own static
machine and its own list of first bytes, read off the parts of its task. Stored shares stand under whole names, which the static machine reads from its spare table. So no two tasks meet in one list. -/
noncomputable section
namespace Refine.MoulinSealedBound.AdaptiveMoves
open Classical Finset Function Common Common.Threshold Shared.Games Moulin.Proof
open MoulinMajority.Adaptive.Sealed.OnBytes.Moves MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making
open MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Same (upBidden downTable upHandle upRing upRecord upPurse upState Fills SameStep)
open MoulinMajority (Fun Vals fixedPoint collision)
open MoulinMajority.Adaptive (Setup Party KeyInfo lossFalls forgerFallsLate)
open MoulinMajority.Adaptive.Sessions (types)
open MoulinMajority.Adaptive.Sealed (oldTypes upRequest)
open Refine.Moulin (Tables Rest upper part)
open Moulin.Proof.Box (Ora)
open Aeneas.Std moulin_majority
open scoped ENNReal
variable {G : Setup} {α : Type}

/-- The word of a step on bytes at the table o, and the state after it. -/
def stepAt (T : Site) (K : MoulinMajority.Kem) (o : (z : Octet G) → Octet.Ans G z) (i : Party G) (x : Command (types G Unit) ⊕ Bid) (m : Store G × Desk G) : Said G × Store G × Desk G :=
  let r := Hop.eval o (((onBytes T K G).step i 0 x () m).serve ((onBytes T K G).link (fun _ => False) i) m.1.2.pk); (r.1.1.1, r.1.2)
/-- No ciphertext has two secrets. -/
def Once (b : Purse G) : Prop := ∀ x ∈ b.made, ∀ y ∈ b.made, x.1 = y.1 → x.2 = y.2
/-- What stays fixed for one machine: the descriptions, the tables, the spare tables, the seeds of all KEM keys, the machine, its spare keys and its hedge. -/
structure Frame (G : Setup) where
  (T : Site) (X : Tables) (e : (x : Spot G ⊕ More G) → Two Spot.Ans More.Ans x) (seeds : Party G → Dig) (i : Party G) (spare : Party G → Dig) (hedge : Dig)
namespace Frame
variable (F : Frame G)
def o : (z : Octet G) → Octet.Ans G z := spared F.X F.e
def pk : Party G → Bytes := publicKeys (gear F.X.K G) F.seeds
def first : Store G := ((F.spare, F.hedge), { seed := F.seeds F.i, pk := F.pk })
abbrev next (x : Given G) (m : Store G × Desk G) : Said G × Store G × Desk G := stepAt F.T F.X.K F.o F.i (upBidden x) m
/-- The key toward j under a name, from the purse b. -/
def keyAt (b : Purse G) (j : Party G) (h : Option (Handle G)) : Dig :=
  (Hop.eval F.o (((keyOf F.i F.spare j h).serve (Purse.use (gear F.X.K G) F.i) b).via (F.T.oracle (fun _ => []) fun _ => []))).1
end Frame
/-- A step on bytes draws nothing, reads neither its number nor the directory beside the machine, and only adds to the purse. -/
def StillPart : Prop := ∀ (G : Setup) (T : Site) K o (i : Party G) x (m : Store G × Desk G), let z := stepAt T K o i x m
  (∀ n bad u, fixed o (((onBytes T K G).step i n x () m).serve ((onBytes T K G).link bad i) u) = .pure (((z.1, []), z.2), u)) ∧
  z.2.1.1 = m.1.1 ∧ z.2.1.2.seed = m.1.2.seed ∧ z.2.1.2.pk = m.1.2.pk ∧ m.1.2.made <+: z.2.1.2.made
/-- Some relation holds between the empty machines, gives what the memory holds of the code, and is kept by each step that leaves no ciphertext with two secrets. -/
def StepPart : Prop := ∀ (G : Setup) (F : Frame G), Suits F.T G F.X.K → ∃ Stands : Bench G → Store G × Desk G → Prop, Stands {} (F.first, {}) ∧
  (∀ d m, Stands d m → Holds F.T F.X F.e F.i d m) ∧
  ∀ d m x, Stands d m → Short x → Once (F.next x m).2.1.2 → ∃ d', coded F.T F.X F.i F.first d x = some ((F.next x m).1, d') ∧ Stands d' (F.next x m).2

/-! ## One process at a time -/
/-- The process that a command or a bid touches, but for a copy. -/
def place : Given G → Option ℕ
  | .inl _ => some 0 | .inr (.open p ..) | .inr (.feed p _) | .inr (.file p ..) => some p | .inr (.copy ..) => none
/-- The machine with process p alone, and the machine u with the other processes of d. -/
def alone (d : Bench G) (p : ℕ) : Bench G := { d with procs := fun q => if q = p then d.procs p else none }
def graft (d : Bench G) (p : ℕ) (u : Bench G) : Bench G := { u with procs := update d.procs p (u.procs p) }
def apart (d : Desk G) (p : ℕ) : Desk G := { d with procs := fun q => if q = p then d.procs p else none }
def joined' (d : Desk G) (p : ℕ) (u : Desk G) : Desk G := { u with procs := update d.procs p (u.procs p) }
/-- A step reads and writes one process. -/
def AlonePart : Prop := ∀ (G : Setup) (x : Given G) p, place x = some p →
  (∀ T X pk (i : Party G) seed hedge (d : Bench G), Moves.step T X pk i seed hedge d x = (Moves.step T X pk i seed hedge (alone d p) x).map fun w => (w.1, graft d p w.2)) ∧
  ∀ T K o i s (d : Desk G), stepAt T K o i (upBidden x) (s, d) = let z := stepAt T K o i (upBidden x) (s, apart d p); (z.1, z.2.1, joined' d p z.2.2)
/-- The parts of the task that a bid names. -/
def partsOf : Given G → List Bytes | .inr (.open _ task ..) => (MoulinMajority.decodeParts task).getD [] | _ => []
/-- A process that a step starts has the parts of the bid, and a key generation holds the hash of its committee. -/
def StartPart : Prop := ∀ (G : Setup) (M : Moves.Machine (G.static ∅)) (b : Moves.Wallet (G.static ∅)) (d : MoulinMajority.Sealed.OnBytes.Moves.Desk (G.static ∅)) (x : Given G) p, Moves.Suits M.T (G.static ∅) M.X.K → place x = some p → d.procs p = none →
  ∀ a ∈ (M.runs b (d.step M.i (MoulinMajority.Sealed.OnBytes.Moves.Making.wire _) (x.map id (M.order d)))).1.2.procs p, a.proc.parts = partsOf x ∧ ∀ ρ, a.proc.t = .keygen ρ → a.proc.parts.getD 3 [] = M.cx ρ
end Refine.MoulinSealedBound.AdaptiveMoves
