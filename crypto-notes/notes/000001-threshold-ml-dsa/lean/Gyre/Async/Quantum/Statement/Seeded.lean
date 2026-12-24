import Gyre.Async.Quantum.Statement
import Gyre.Async.Quantum.Statement.StandsApart
import Gyre.Async.Statement.Undrawn
/-! # Quantum adversaries that call the hash on ω in superposition

The claims of `Quantum/Statement` give the adversary the hash on `ω` whole, as a classical input. Here it is one more
oracle, which the adversary calls in superposition within its counts. Digests are ideal. The bound is the same, on the
program that stands for the adversary. Its solvers are those of `Solvers.Lazily`, which hold that hash among their own
random oracles, and `StandsApart` carries them to the quantum adversary within η, and their counts to an adversary like it. -/
open Common
noncomputable section
namespace Gyre.Async.Quantum.Seeded
open Gyre.Async.Arith Gyre.Async.Base Gyre.Async.Game Gyre.Async.Claim Gyre.Async.Digests Gyre.Async.Approval
variable (L : Type) [Field L] [Algebra Fq L] [Fintype L]
/-- A quantum adversary that gets the commitment matrix and ExpandA, and calls the game and the hash on `ω`. -/
abbrev Foe (L : Type) [Field L] :=
  _root_.Quantum.Attacker (Com × (Game.Rho → Arith.Mat)) (Call₂ (V L) ⊕ Omega) Reply Forgery
variable {L} in
/-- At most `q` slots in `d` layers, `h` classical calls of hashes and `a` actions. -/
def Counts (A : Foe L) (j q d h a : ℕ) : Prop :=
  A.Counts Solvers.calls (_root_.Quantum.Stream Solvers.calls (Sum.map Rule.stem id) j) q d h a
/-- Each of the three games gives the adversary a chance. -/
def Enters : Prop := ∀ (p : Game.Setup L) H Ex S (A : Foe L), ∀ F ∈ [(Digests.real p H Ex S · forged),
  (fails p H Ex S · (Backed p)), Strong.real p H Ex S],
    ∃ x, A.ChanceIn Solvers.calls (fun _ => Common.unif Common.Out) (fun 𝒜 => ofCoins (F (seeded 𝒜))) x
/-- For each adversary within its counts and each η, some program stands for it within η and meets the bound. -/
def Whole : Prop := Enters L ∧ Solvers.Lazily L ∧ Solvers.DrawsNothing L ∧ _root_.Quantum.StandsApart ∧
  ∀ (p : Game.Setup L) H Ex (A : Foe L) j q d h a passes, p.Ok → Blind p → 6 ≤ passes → Counts A j q d h a →
    A.Joined Solvers.calls j q d h a fun 𝒜 => Ideal.Holds p H Ex q d h a passes (seeded 𝒜)
end Gyre.Async.Quantum.Seeded
