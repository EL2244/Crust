import Graupel.Turns.Keys.Statement.Graupel
import Graupel.Turns.Whole.Statement.Pass.Clear
/-! # After key generation: Graupel with tokens and by turns, the game

The scheme, the model, the record and the goals are those of Graupel/Turns/Whole/Statement/Pass, for forms 1 and 3. The
change is Graupel's at threshold f + 1, and it also adds any vectors to the shares of s1, which form 3 alone reads. After the
change the shares need not define the opening key, so the record reads the two ciphertexts under that key, as in
Graupel/Statement/Tamper/Release/Game. In form 3 the shares of s1 come from a dealer, for both origins of the other values. A test of the range of such a share
at loading is not modelled, and each sum modulo q meets it. -/
noncomputable section
namespace Graupel.Turns.Keys.WithTokens
open Classical Finset Function Common Common.Threshold
open Graupel.Tamper (Change)
open Graupel.Tamper.Release (Test Opens)
variable {E : Evaluator} (F : Whole.Primitives E) (Z : Whole.Sizes) (o : Origin) (C : Finset Party) {α : Type}

/-- Graupel's change, and the vectors for the shares of s1. -/
structure Shift extends Change where (s1 : Party → Vec 5 Fq)
/-- The state of party i after the change, for the key X. The handle is the picked one, or else the hash of the changed table. -/
def Shift.state (d : Shift) (X : RQ) (i : Party) (s : Whole.State E) : Whole.State E := let p := s.secrets; let t := d.table p.table
  { s with
    secrets := { p with table := t, share := d.share C X i p.share
                        handle := d.handle.getD (F.hash (.inr (.key t.toPublished Z)))
                        keys := fun j => if i ∈ C ∨ j ∈ C then d.keys (min i j, max i j) else p.keys j }
    s1 := s.s1 + d.s1 i }
def dealt : Dealt (Whole.scheme F Z) Shift where
  dist := Crew.Oracle.dist
  deal := do
    let κ ← Whole.Pass.keys; let a ← sample (unif (Fin Z.f → RQ)); let K ← sample (unif (Party × Party → Key))
    let b ← sample (unif (Fin Z.f → Vec 5 Fq))
    pure (κ, Whole.Pass.dealt F Z κ a K b, ())
  secrets f s := { s with secrets := f s.secrets }
  base := Shift.toChange
  change d κ i := d.state F Z C (ringElement κ.ok) i
/-- The record of the locks that meet the test. -/
def noting (test : Test E) : Noting (Whole.scheme F Z) Whole.Pass.Entry := fun κ => Whole.Pass.meeting F Z fun _ => test κ
abbrev Caller (α : Type) := Player o (Whole.scheme F Z) Shift α
abbrev Forger := Caller F Z o (Forgery Crew.types)
abbrev Attacker := Quantum.Attacker (Whole.Given E) _ (Reply o (Whole.Moves F Z) Shift) (Forgery Crew.types)
/-- The chance that A reaches the goal win, with the record of this test. -/
def chance (test : Test E) (win : Whole.Pass.Aim F Z α) : Caller F Z o α → ℝ :=
  (dealt F Z C).chance o C (Whole.model F Z) (noting F Z test) win
/-- The chance of a forgery on a message for which no request was approved and met the test on one attempt. -/
def forge (test : Test E) : Forger F Z o → ℝ := chance F Z o C test (Whole.Pass.goal F Z)
/-- The goal barred of Whole/Statement/Game, which does not read the record: a member went on without the approval of an
honest approver. -/
def barred : Whole.Pass.Aim F Z α := fun _ => Whole.barred F Z
end Graupel.Turns.Keys.WithTokens
