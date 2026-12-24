import PinsWork
import Pins.Calls
import Pins.Once
import Pins.Solvers
import Pins.PermRare
/-! The proofs of PinsWork. -/
namespace MlDsa.Proved
open Signer
theorem tableCalls : Claim.tableCalls := ⟨fun _ _ => ⟨Quant.Calls.const, Pins.Calls.exact, fun _ => Pins.Calls.path,
  Pins.Calls.permutes, fun _ _ u c _ _ => c.wise u⟩, _, _, Pins.Calls.parity⟩
theorem agreement : Claim.agreement := ⟨Pins.Calls.wise_iff, Pins.Calls.one_point, Pins.Calls.two_points⟩
theorem namedPoints : Claim.namedPoints := ⟨fun _ => Pins.Calls.asks_iff, fun _ _ _ => ⟨Pins.Calls.cov_of, Pins.Calls.born_in⟩,
  fun _ _ => ⟨Pins.Calls.reach_of, Pins.Calls.reach_in, Pins.Calls.instances⟩⟩
theorem singleRun : Claim.singleRun := Pins.Run.singleRun
theorem tableReads : Claim.tableReads := Pins.Run.tableReads
theorem polynomialTables : Claim.polynomialTables := Pins.Run.polynomialTables
theorem drawnTables : Claim.drawnTables := Pins.Run.drawnTables
theorem erasedCounts : Claim.erasedCounts := ⟨fun _ _ _ _ _ _ => by simp [Lang.Sim.Asks], fun _ _ =>
  ⟨fun h O a b c d w f => have z := h O [a, b, c, d] rfl fun x m => ⟨(f x m).2, (f x m).1⟩; Nat.max_le.2 ⟨z.1, z.2 w⟩,
    fun h O l e f => match l, e with
      | [a, b, c, d], _ => have z w := Nat.max_le.1 (h O a b c d w fun x m => ⟨(f x m).2, (f x m).1⟩); ⟨(z []).1, fun w => (z w).2⟩⟩,
  fun h => absurd ((h (fun _ _ => 0) [[], [], [], []] rfl (by simp)).2 [[255]]) (by decide +kernel)⟩
theorem answerRegister : Claim.answerRegister := fun G => ⟨Pins.split_iff G, Pins.held_unsplit G,
  fun S => ⟨Pins.split_moves S, fun _ _ _ => ⟨Pins.wide_split S, Pins.wide_split S.moved, rfl, rfl⟩⟩⟩
theorem standardPaths : Claim.standardPaths := ⟨Pins.standard_iff, Pins.standard_cases⟩
theorem alonePaths : Claim.alonePaths := ⟨fun B B' => ⟨Pins.alone_iff B B', Pins.alone_spare B B'⟩, Pins.alone_cases⟩
theorem permutationRare : Claim.permutationRare := ⟨Pins.answersP_iff, by decide +kernel, by decide +kernel, by decide +kernel,
  by decide +kernel, by decide +kernel, Pins.keyless⟩
end MlDsa.Proved
