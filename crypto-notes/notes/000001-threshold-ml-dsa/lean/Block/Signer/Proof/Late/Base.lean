import Block.Signer.Proof.Lattices
import Block.Signer.Proof.Cheap
/-! # The games between the signer and the solvers, for late approval -/
noncomputable section
set_option linter.unusedSectionVars false
namespace BlockSigner.Late
open Moulin Moulin.IdealSigner
open Common Classical Function
variable [S : Setting]

/-! ## The first simulator, with the book of releases -/
def bookStart : Code (Unit × Held × Book) := (fun y => (y.1, y.2, Book.empty)) <$> simStart real
def bookHost (x : Call) (u : Held × Book) : Code (x.Reply × Held × Book) :=
  (fun y => (y.1, y.2, u.2.note y.2.2.1.log.head? x y.1)) <$> simHost x u.1
def bookLast (o : Output) (u : Held × Book) : Code Bool := wins u.1.2.2.read .mu o { u.1.2.1 with log := u.2.released }
def booked : Game Unit Call.Reply Output := Game.on simLaw bookStart (bookHost) bookLast

/-! ## The second simulator -/
abbrev Kept := (Instance × LateSeed) × (State × Table) × Verdicts
def spareHost (x : Call) (u : Kept) : Code (x.Reply × Kept) := (fun y => (y.1, u.1, y.2)) <$> simulateLate S.D S.R S.C u.1.1 u.1.2 x u.2
def spareStart (k : Mat → PMF (Vec 6 Fq)) : Code (Unit × Kept) :=
  (fun y => (y.1, y.2.1, y.2.2, fun _ => (0, false))) <$> simStart k
/-- The game against the second simulator, with t drawn from k A and the last step l. -/
def spare (k : Mat → PMF (Vec 6 Fq)) (l : Output → Kept → Code Bool) : Game Unit Call.Reply Output :=
  Game.on simLaw (spareStart k) (spareHost) l
def unwritten (o : Output) (u : Kept) : Code Bool := (fun b : Prop => decide b) <$> lastUnwritten o u.1.1 u.2.1

end BlockSigner.Late
