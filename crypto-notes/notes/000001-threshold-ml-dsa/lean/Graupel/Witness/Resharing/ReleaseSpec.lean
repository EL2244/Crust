import Graupel.Statement.Resharing.Release
import Graupel.Witness.LastMessage.Spec
import Graupel.Witness.Resharing.MoveSpec
/-! # Graupel across resharing: controls for the count at a true release

The adversary below moves the key to committee r, unless r is the dealer's committee 0. Then members of r sign up to the
last round, and the forger with unbounded time signs the same message. The adversary runs the corrupt members of r itself,
by the honest code, in the move and in the signing run. In each committee the signature counts after a rejecting bit or a
false value, and a true release excuses it, also if a signer is corrupt and the game does not hold its share.

The evaluators of RejectedCounts give a fixed ciphertext for the bit, so once their blocks pass they meet Correct at ε ≥ 1
alone. The figure 0.19 rests on the bounds 0.035 on the share of good challenges and 0.453 on the chance to accept, and it
asks for at most four signers. One move from committee 0 by honest old signers and one request are covered, and no corrupt
signer leaves the honest code. Two messages, each test alone under the premise and pad inputs that differ are tested in the
game of signing alone (Witness/Release). -/
noncomputable section
namespace Graupel.Reshare.Control
open Classical Finset Function Common Common.Threshold
variable {E : Evaluator} {L : Line} {kem : Kem} (F : Prims E L kem.CT) (C : Finset (Seat L))

/-- What the adversary keeps of the corrupt machines: their states, and the runs in which they got a command. -/
abbrev Own := (Seat L → (scheme F).State) × List (Party × ℕ)
/-- A move of the coordinator at committee c. The adversary steps a corrupt member itself, and a run takes one command. -/
def playing (c : L.Place) : (x : Move (Graupel.scheme F.base (L.t c) (L.n c))) → Own F → Player F (x.Reply × Own F)
  | .step j run x, own => if (c, j) ∉ C then (·, own) <$> carried F c (call (Move.step j run x))
    else if x.isLeft ∧ (j, run) ∈ own.2 then pure (none, own) else
      let m := own.1 (c, j)
      (fun y => let o := y.1.1.elim id fun _ => Output.refused
        (some (o, Graupel.notes o), update own.1 (c, j) (y.1.2, y.2, m.2.2), if x.isLeft then (j, run) :: own.2 else own.2)) <$>
        ((m.1.step (run + 1) (raised c x)).serve (answer F m.2.2 m.1.seat.2) m.2.1).via fun z => call (Move.oracle (S := scheme F) z)
  | x, own => (·, own) <$> carried F c (call x)
/-- The move from S to committee r, a signing run there with the reports lie v, and the forger's signature. -/
def signedAt (S : Finset Party) (r : L.Place) (t : Task) (I : Finset Attempt) (msg : Bytes) (lie : Fin P4 → Fin P4) : Adversary F :=
  fun y => do
    let given (s : Seat L) := (y.2 s).getD (dflt F y.1.1)
    let own ← (if r = 0 then pure given else movingL F C y.1.1 S r 0 given)
    let _ ← (Graupel.Control.stopped F.base (L.t r) (L.n r) lie y.1.1.pk t I msg t.signers).serve (playing F C r) (own, [])
    breaker F y.1.1.pk msg
/-- One statement for each committee r with fewer corrupt members than its threshold. -/
def Everywhere (p : ∀ (E : Evaluator) (L : Line) (kem : Kem) (_ : Prims E L kem.CT), Finset (Seat L) → Finset Party → L.Place →
    Task → Finset Attempt → Bytes → Prop) : Prop :=
  ∀ E L kem F C S (r : L.Place) t I msg, Fits C → Tolerated C r → p E L kem F C S r t I msg
/-- If each ciphertext for 1 - b holds a bit that rejects, the forger's signature counts, whatever the coordinator reports.
MetRelease has such an evaluator, which passes each block that it forms. -/
def RejectedCounts : Prop := Everywhere fun E _ _ F C S r t I msg => ∀ y lie, (∀ i table b k g, E.rejectAt i table b k g = (y, 0)) →
  Graupel.Release.nearest P (coefficients y 0) ≠ 0 → Release.forge F C (signedAt F C S r t I msg lie) = 1
/-- There is a value such that the forger's signature nearly always counts after the coordinator reports it on each attempt.
This holds for each evaluator, if some signer is honest. LateExcuses shows that the report is answered. -/
def FalseCounts : Prop := Everywhere fun _ _ _ F C S r t I msg => (∃ j ∈ t.signers, (r, j) ∉ C) →
  ∃ v' : Fin P4, 1 - 56 / P4 ≤ Release.forge F C (signedAt F C S r t I msg fun _ => v')
/-- At most four members of r sign, t r or more. If r is not 0, the move has t 0 to 121 old signers, all honest. -/
def Signing (S : Finset Party) (r : L.Place) (t : Task) (I : Finset Attempt) : Prop :=
  (r ≠ 0 → L.t 0 ≤ #S ∧ #S ≤ 121 ∧ ∀ j ∈ S, j.val < L.n 0 ∧ (0, j) ∉ C) ∧ L.t r ≤ #t.signers ∧ #t.signers ≤ 4 ∧
    (∀ i ∈ t.signers, i.val < L.n r) ∧ I.Nonempty ∧ ∀ a ∈ I, t.Has a
/-- Let all blocks pass and the builds be alike. After true reports the forger's signature fails to count with chance 0.19
or more under each hash and PRF, unless the evaluator is wrong for the key or the dealer's errors are long. -/
def TrueExcuses : Prop := Everywhere fun E _ kem F C S r t I msg => ∀ ε, Signing C S r t I → Opened kem → 0 ≤ ε → E.Correct ε →
  E.Alike → (∀ b, E.passes b) →
  Release.forge F C (signedAt F C S r t I msg id) ≤ 1 - (0.19 - (ε + 2 ^ (-193 : ℝ) + 2 ^ (-1248 : ℝ)))
/-- At the last message the same holds after any reports, for each evaluator that passes all blocks. So under Signing the runs of
RejectedCounts and FalseCounts are answered in their last round with chance 0.19 or more. -/
def LateExcuses : Prop := Everywhere fun E _ kem F C S r t I msg => Signing C S r t I → Opened kem → (∀ b, E.passes b) →
  ∀ lie, forge F .answered C (signedAt F C S r t I msg lie) ≤ 1 - (0.19 - 2 ^ (-1248 : ℝ))
/-- The premises can be met together after a move, with a corrupt signer in the new committee. The evaluator is no program,
and the proof takes a toy KEM. -/
def MetSigning : Prop := ∃ (E : Evaluator) (L : Line) (kem : Kem) (C : Finset (Seat L)) (S : Finset Party) (r : L.Place) (t : Task)
  (I : Finset Attempt), E.Correct (2 ^ (-990 : ℝ)) ∧ E.Alike ∧ (∀ b, E.passes b) ∧ Opened kem ∧ Nonempty (Prims E L kem.CT) ∧
    r ≠ 0 ∧ Fits C ∧ Tolerated C r ∧ Signing C S r t I ∧ ∃ j ∈ t.signers, (r, j) ∈ C
def ReleaseControls : Prop := RejectedCounts ∧ FalseCounts ∧ TrueExcuses ∧ LateExcuses ∧ MetSigning
end Graupel.Reshare.Control
