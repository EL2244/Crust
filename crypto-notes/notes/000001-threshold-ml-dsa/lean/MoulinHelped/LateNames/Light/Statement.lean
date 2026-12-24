import MoulinHelped.LateNames.More.Statement
import MoulinHelped.Probed.Light
/-! # Helped Moulin with tests of a verdict and late names: the solvers over the light simulator

The light simulator of `Probed/Light` draws streams for the pairs of a session's parties, and at an abort for the parties outside the
session. Here it takes the late names as the game does. It has the distribution of the simulator of `LateNames/Statement` for each adversary, and
so have the forger and the finder of keys over it. So each bound with these solvers holds with the light ones in their place, and these are
algorithms in the sense of `LateNames/More`, whose limits on algorithms hold here.

The limits of `Model/LightSimulator` and `Probed/Light` hold here too. A session draws about 2^32.3 bits for each ordered pair of its at most 256
parties, up to twice, a message of four rounds 2^27 bits, and an abort about 2^33.3 bits for each party outside the session. No cap bounds the
number of parties. Each run may open a new table, so by hand the draws reach 2^117 bits at 2^71 runs of 128 parties and pass 2^135 bits at 2^90
moves. No claim measures these draws. The heavy solvers meet the words of the claims too, so that the light ones draw less is read off their
code alone. -/
noncomputable section
namespace MoulinHelped.LightSimulator
open MoulinMajority
open Classical Common Shared.Games Moulin.Proof MoulinMajority.IdealSigner MoulinMajority.Reduction MoulinHelped.Clean MoulinHelped.KeyOnly
open Quantum (Same)
open Moulin.Proof.Box (Finds)
open Moulin.Proof.Chain (Written)

/-- The light simulator with late names. -/
def withLate (G : Setup) := { simulatorProbed G with host := fun x z => lowered (Probed.lightHost x (z.1.late Task.plan x, z.2)) }
/-- The same on the outputs that the reductions keep. -/
def keptLate (G : Setup) (all : Bool) := { withLate G with last := fun o z => (withLate G).last (trim all o) z }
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
/-- The solvers that draw for all pairs of parties meet the same words. -/
def HeavyServes : Prop := ∀ (G : Setup) κ all, let C := G.caps
  Serves (KeyOnly.forgingAll G all κ) (fun _ => true) (fun A => KeyOnly.forger C (innerLate G all κ A))
    (fun s => ((), (), (s.2.2.1.1, s.2.2.1.2.1), s.2.2.2.set)) (Written C ·.2.2.2) ∧
  Serves (KeyOnly.findingAll G all κ) (fun _ => true) (fun A => finder C (innerLate G all κ A))
    (fun s => ((), (), (s.2.2.1.1, s.2.2.1.2.1), s.2.2.2.set)) (Written C ·.2.2.2)
/-- The forger and the finder over the light simulator have the advantages of those in the bounds, and so has the step that signs with a found key. -/
def SameAdvantage : Prop := ∀ (G : Setup) κ all A pre, G.Ok → let F := finder G.caps (innerLate G all κ A); let F' := (findingLate G all κ).run A
  World.rom.nma65 true ((forgingLate G all κ).run A) = World.rom.nma65 true (KeyOnly.forger G.caps (innerLate G all κ A)) ∧ recover F' = recover F ∧
  World.rom.nma65 true (Common.KeyOnly.signWith .rom pre (2 ^ 17) fun k => F' (k.1.2, k.2)) =
    World.rom.nma65 true (Common.KeyOnly.signWith .rom pre (2 ^ 17) fun k => F (k.1.2, k.2))
end MoulinHelped.LightSimulator
