import MoulinMajority.Counted.Proof.Programs.GameBroken
import MoulinMajority.Counted.Proof.Programs.GameCore
open Cost
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option exponentiation.threshold 400
set_option maxRecDepth 5150
namespace MoulinMajority.Counted.Programs
open Classical Finset Function Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common
open Cost.Data (code)
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} (k : Kit G)

abbrev coreAll : Prices4 :=
  ⟨⟨bareSteps + 2 ^ 41 + 2 ^ 10 + 4 * (202 * 2 ^ 38) + 2 ^ 32 * 1, bareBoxes + 2 ^ 15 + 4 * 515 + 2 ^ 6 * 1, 2 ^ 11 + 4 * 1, 0, 0, 0⟩,
    ⟨2 ^ 40, 2 ^ 6, 0, 1, 0, 0⟩, ⟨2 ^ 30, 2 ^ 6, 0, 0, 1, 0⟩, ⟨2 ^ 30, 2 ^ 6, 1, 0, 0, 1⟩⟩
abbrev coreLast : Price := ⟨2 ^ 10 + 2 ^ 40 + 2 ^ 30 * 2 ^ 4, 2 ^ 20 + 2 ^ 4 * 2 ^ 4, 2 ^ 4, 0, 0, 0⟩
theorem core_verdict (b : Bool) : CoreCut k (adversaryWins b) (fun β => sized β) (2 ^ 31 + 2 ^ 10 + 2 ^ 22) coreAll coreLast :=
  core_any k _ _ _ ⟨2 ^ 40, 2 ^ 20, 2 ^ 4, 0, 0, 0⟩ ⟨202 * 2 ^ 38, 515, 1, 0, 0, 0⟩ ⟨_, fun E β π _ δ f n x y wx wy e h h' =>
    Safe.exLe ((verdict_made k b).spec E β π δ f n x y wx wy e h h') (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by dsimp only; omega)) _),
    Sized.out.trans (by norm_num)⟩
theorem core_whole : CoreCut k broken' (fun _ => any) (2 ^ 31 + 2 ^ 10 + 2 ^ 22) coreAll coreLast :=
  core_any k _ _ _ ⟨2 ^ 40, 2 ^ 20, 2 ^ 4, 0, 0, 0⟩ ⟨202 * 2 ^ 38, 515, 1, 0, 0, 0⟩ ⟨_, fun E β π _ δ f n x y wx wy e _ h' =>
    Safe.exLe ((broken_made k).spec E β π δ f n y wx wy e h') (Nat.add_le_add (by dsimp only; omega) (Nat.mul_le_mul_left _ (by dsimp only; omega))),
    Sized.out⟩
end MoulinMajority.Counted.Programs
