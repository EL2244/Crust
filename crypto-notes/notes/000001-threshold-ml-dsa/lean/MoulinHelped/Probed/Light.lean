import MoulinHelped.Probed.Statement
/-! # The game with tests of a verdict: solvers over the light simulator

The simulator of `Probed/Model/Game` draws streams for all pairs of parties of the game, in each session. The light simulator of
`Model/LightSimulator` draws them for the pairs of the session's at most 256 parties, and at an abort for each party outside the
session. Here it also answers tests, as the first simulator does. The forger and the finder of keys over it have the same
distributions and are algorithms with the same calls, so the bounds of `Probed/Statement` hold with them. The limits of both headers hold
here. No claim measures the draws, so that these solvers draw less is read off their code. -/
open MoulinMajority MoulinMajority.IdealSigner MoulinMajority.Reduction MoulinHelped.Clean
noncomputable section
namespace MoulinHelped.Probed
open Classical Common Shared.Games Moulin.Proof MoulinHelped.KeyOnly
open Moulin.Proof.Chain (Written)
variable {G : Setup}

/-- The light simulator's answer to a move. It answers a test from the message that it formed. -/
def lightHost : (x : Move G) → GameState G → OverIdeal (x.Reply × GameState G)
  | .online (.peek c r), z => host (modeProbed Sim.hooks Sim.firstCommit) (.online (.peek c r)) z
  | x, z => LightSimulator.host x z
/-- The light simulator on the outputs that the key-only reductions keep. -/
def lightTrimmed (G : Setup) (all : Bool) := { trimmedProbed G all with host := fun x z => lowered (lightHost x z) }
/-- The key-only forger over it. -/
def lightForging (G : Setup) (all : Bool) (κ : ℕ) := let C := G.caps
  (lightTrimmed G all).comp ((oneKey C κ).comp ((coreFor C).comp (solverFor C fun o _ => o.1.getD ([], ⟨[], 0, fun _ => false⟩))))
/-- The finder of keys over it. -/
def lightFinding (G : Setup) (all : Bool) (κ : ℕ) := let C := G.caps
  (lightTrimmed G all).comp ((oneKey C κ).comp ((keyFree C).comp (solver C fun o s => (o.2.find? (Box.Finds s.A s.T ·)).getD 0)))
/-- Beside each host both have the distributions of the solvers in `Probed/Statement`. Each answers a call of an oracle by a value or by one
call, and makes at most 4,522 calls of its own for each move. -/
def Light : Prop := ∀ (G : Setup) all κ, G.Ok →
  LightSimulator.Serves (lightForging G all κ) (fun _ => true) (fun A => KeyOnly.forger G.caps (innerProbed G all κ A))
    (fun s => ((), (), (s.2.2.1.1, s.2.2.1.2.1), s.2.2.2.set)) (Written G.caps ·.2.2.2) ∧
  LightSimulator.Serves (lightFinding G all κ) (fun _ => true) (fun A => KeyOnly.finder G.caps (innerProbed G all κ A))
    (fun s => ((), (), (s.2.2.1.1, s.2.2.1.2.1), s.2.2.2.set)) (Written G.caps ·.2.2.2)
/-- Both are algorithms, with the calls of the solvers in `Probed/Statement`. -/
def LightAlgorithms : Prop := ∀ (G : Setup) all κ, G.Ok →
  (∃ ans, Hop.Reduction (lightForging G all κ) Move.isOra (fun _ => true) (lightForging G all κ).run
    (fun s => ((), (), (s.2.2.1.1, s.2.2.1.2.1), s.2.2.2.set)) (Written G.caps ·.2.2.2) ans kinds 1 4522 1) ∧
  ∃ ans, Hop.Reduction (lightFinding G all κ) Move.isOra (fun _ => true) (lightFinding G all κ).run
    (fun s => ((), (), (s.2.2.1.1, s.2.2.1.2.1), s.2.2.2.set)) (Written G.caps ·.2.2.2) ans kinds 1 4522 1
end MoulinHelped.Probed
