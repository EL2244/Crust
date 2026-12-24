import MoulinMajority.LateNames.More.Statement
import MoulinMajority.Model.LightSimulator
/-! # Majority Moulin with late names: the solvers over the light simulator

The light simulator of `Model/LightSimulator` draws streams for the pairs of a session's parties, and at an abort for the parties outside the
session. Here it takes the late names as the game does. It has the distribution of the simulator of `LateNames/Statement` for each adversary, and
so have the forger and the finder of keys over it. So each bound with these solvers holds with the light ones in their place, and these are algorithms in
the sense of `LateNames/More`, whose limits on algorithms hold here. The clause with one call for each call of the adversary asks for one group that
codes the answers of all oracles, so it does not cover an adversary whose register holds an answer of H alone.

The limits of `Model/LightSimulator` hold here too. A session draws about 2^32.3 bits for each ordered pair of its at most 256 parties, up to twice, an
abort draws about 2^33.3 bits for each party outside the session, and no cap bounds the number of parties. No claim measures these draws.
The heavy solvers meet the words of the claims too, so that the light ones draw less is read off their code alone. -/
noncomputable section
namespace MoulinMajority.LightSimulator
open Classical Common Shared.Games Moulin.Proof MoulinMajority.IdealSigner MoulinMajority.Reduction MoulinMajority.Clean MoulinMajority.KeyOnly
open Quantum (Same)
open Moulin.Proof.Box (Finds)
open Moulin.Proof.Chain (Written)

/-- The light simulator with late names. -/
def withLate (G : Setup) := { simulator G with host := fun x z => (simulator G).host x (z.1.late Task.plan x, z.2) }
/-- The same on the outputs that the reductions keep. -/
def keptLate (G : Setup) (all : Bool) := { withLate G with last := fun o z => (simulator G).last (trim all o) z }
/-- The forger and the finder of keys over it, each as one layer. -/
def forgingLate (G : Setup) (all : Bool) (κ : ℕ) := let C := G.caps
  (keptLate G all).comp ((oneKey C κ).comp ((coreFor C).comp (solverFor C fun o _ => o.1.getD ([], ⟨[], 0, fun _ => false⟩))))
def findingLate (G : Setup) (all : Bool) (κ : ℕ) := let C := G.caps
  (keptLate G all).comp ((oneKey C κ).comp ((keyFree C).comp (solver C fun o s => (o.2.find? (Finds s.A s.T ·)).getD 0)))
/-- The two simulators have one distribution for each adversary. So have the solvers over them, which have the shape of `Model/Solvers`. -/
def ServesLate : Prop := ∀ G : Setup, G.Ok → (∀ A, Same ((withLate G).run A ()) ((simulatorLate G).run A ())) ∧ ∀ κ all, let C := G.caps
  Serves (forgingLate G all κ) (fun _ => true) (fun A => KeyOnly.forger C (innerLate G all κ A))
    (fun s => ((), (), (s.2.2.1.1, s.2.2.1.2.1), s.2.2.2.set)) (Written C ·.2.2.2) ∧
  Serves (findingLate G all κ) (fun _ => true) (fun A => finder C (innerLate G all κ A))
    (fun s => ((), (), (s.2.2.1.1, s.2.2.1.2.1), s.2.2.2.set)) (Written C ·.2.2.2)
/-- Both solvers are algorithms in the sense of `LateNames.SolversAreAlgorithms`. -/
def AlgorithmsLate : Prop := ∀ (G : Setup) κ all, G.Ok → let C := G.caps
  (∃ ans, Hop.Reduction (forgingLate G all κ) Move.isOra (fun _ => true) (forgingLate G all κ).run
    (fun s => ((), (), (s.2.2.1.1, s.2.2.1.2.1), s.2.2.2.set)) (Written C ·.2.2.2) ans kinds 1 4522 1) ∧
  ∃ ans, Hop.Reduction (findingLate G all κ) Move.isOra (fun _ => true) (findingLate G all κ).run
    (fun s => ((), (), (s.2.2.1.1, s.2.2.1.2.1), s.2.2.2.set)) (Written C ·.2.2.2) ans kinds 1 4522 1
/-- The forger over the light simulator has the advantage of the forger in the bounds. -/
def SameAdvantage : Prop := ∀ (G : Setup) κ A, G.Ok → World.rom.nma65 true ((forgingLate G false κ).run A) = World.rom.nma65 true (forgerLate G κ A)
end MoulinMajority.LightSimulator
