import Rime.Estimates.Repair.Statement.Numbers
/-! # Keys from seeds and repair: the calls of each reduction

Each reduction in the bound with numbers, but repairLister, has a row of solvers, so around a quantum adversary it is
a quantum program. A row here names the program and hides its layer, its data and the laws of its private functions,
and it counts no call of a signer, of decapsulation or of F. So it ties the names to the rows of the proof, and is no
measure of cost by itself. The clause Solvers of Rime/Estimates/Statement.lean joins it to the rows that name layers
and data and to the counts of these calls, but for the signatures of identityForgerHeads. Gates, time and memory are
not counted. -/
open Rime.Estimates.Repair.Reductions
noncomputable section
namespace Rime.Estimates.Repair.Closed
open Classical Finset Shared.Games Shared.GamesRime Common
open Rime.Estimates.Repair.Reductions
open Rime.Estimates.Bound (Fit Solver)
variable [M : Caps] {ρ : Row} {W : World ρ.n}
/-- The reduction F is, as a program, the run of one layer around the adversary. Around a quantum adversary the same layer
gives a quantum program on that adversary's registers and acts, with the same queries and layers. A query makes at
most max(2, |C| + 1) calls of private random functions and of the oracles that o marks, and the program makes at most
2^(e + 9) classical calls of its own for each move, with e as in the bound. The rows of the proof name the layer and
the exact counts. -/
def Counted {I Q α : Type} {R : Q → Type} (o : Q → Bool) (F : Reductions.Inner ρ W → I → Prog Q R α) : Prop :=
  ∃ (L : Layer _ _ _ I R α) (D : Type) (data : L.σ → D) (fits : D → Prop) (k w : ℕ) (ok : Bound.Clause),
    k ≤ max 2 (#W.C + 1) ∧ w ≤ 2 ^ (honestCalls ρ + 9) ∧ Solver L Wide.mark o F data fits k w False ok
/-- The rows, for each win, key, run and index. The solvers of SelfTargetMSIS, key-only forgery and MSIS call their
problem's hash. -/
def Rows : Prop := ∀ ρ ∈ rows, ∀ (W : World ρ.n) (U : PieceSet (setting ρ W)) dl, Fit U dl → ∀ c,
  (∀ i, Counted (W := W) (fun _ => false) (Reductions.identityForger i) ∧ Counted (W := W) (fun _ => false) (Reductions.identityForgerHeads i)) ∧
  (∀ i j, Counted (W := W) (fun _ => false) (repairDistinguisher c i j)) ∧ ∀ r,
    (∀ j i, Counted (fun _ => false) (Reductions.kemDistinguisher c U dl r j i)) ∧
    (∀ i, Counted (fun _ => false) fun B (_ : Unit) => Reductions.prfDistinguisher c U dl r i B) ∧
    Counted (fun _ => false) (Reductions.mlweDistinguisher 512 c U dl r) ∧ Counted (fun _ => true) (Reductions.selfTargetSolver 512 U dl r) ∧
    Counted (fun _ => true) (Reductions.keyOnlyForger 512 U dl r) ∧ Counted (fun _ => true) (msisSolver U dl r)
end Rime.Estimates.Repair.Closed
