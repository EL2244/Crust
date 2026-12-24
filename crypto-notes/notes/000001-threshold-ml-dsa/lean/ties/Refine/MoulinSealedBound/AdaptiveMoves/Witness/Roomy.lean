import Refine.MoulinSealedBound.AdaptiveMoves.Witness
import MoulinMajority.Sealed.Adaptive.Moves.Witness.Met
import MoulinMajority.Sealed.Adaptive.Moves.Quantum.Witness.Main
/-! # The premises at 256 machines -/
noncomputable section
namespace Refine.MoulinSealedBound.AdaptiveMoves
open Classical Finset Function Common Common.Threshold Shared.Games Moulin.Proof
open MoulinMajority.Adaptive.Sealed.OnBytes.Moves MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making
open MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Witness (Net Ready twin born handed bornParts handedParts hashAt Apart Chosen Unfailing making moving keysOf trueKey spoiling outright)
open MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Same (upBidden)
open MoulinMajority (Fun Vals)
open MoulinMajority.Adaptive (Setup Party KeyInfo Table)
open MoulinMajority.Adaptive.Sessions (types pairOf)
open Refine.Moulin (Tables Rest upper)
open Moulin.Proof.Box (Ora Finds)
open MoulinMajority.ByteMove.Wit (plainKem plain_fail plain_clash)
open MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Witness (twin_fit plain_even plain_length plain_fits plain_keys calls_less)

theorem twin_dense (ρ) : (twin.members ρ).image twin.point = Icc 1 #(twin.members ρ) := by
  by_cases h : ρ ≤ 1
  · interval_cases ρ <;> decide +kernel
  · have : twin.members ρ = ∅ := eq_empty_of_forall_notMem fun j m => h (by
      have a : j.val / 128 = ρ := (mem_filter.1 m).2
      have : j.val < 256 := j.2
      omega)
    rw [this]; simp
theorem suits_twin (wide : System.Platform.numBits = 64) : Suits ⟨fun _ => List.replicate 96 0⟩ twin plainKem :=
  ⟨twin_fit, twin_dense, plain_even.1, ⟨plain_even.2, fun y m _ => plain_length y m, fun _ => Iff.rfl⟩, plain_even.2, wide⟩
theorem roomy_holds : Roomy := fun wide => by
  refine ⟨⟨_, plainKem, suits_twin wide, plain_fits _ (by norm_num [twin]) _ (by norm_num [twin]), plain_fits _ (by norm_num [twin]) _ (by norm_num [twin]), plain_fail, plain_clash, _, plain_keys⟩,
    fun _ _ => by simp only [MoulinMajority.Adaptive.Setup.f, twin]; norm_num, fun G α A M h => ⟨h, fun i => calls_less (fun x u => ?_) (h ())⟩⟩
  cases x <;> first | rfl | cases u
set_option exponentiation.threshold 2000 in
theorem metAll_holds : MetAll := fun wide => ⟨⟨fun _ => List.replicate 96 0⟩, plainKem, fun α fin r A u v => by
  refine ⟨suits_twin wide, plain_fits _ (by norm_num [twin]) _ (by norm_num [twin]), u, v, MoulinMajority.Adaptive.OnBytes.Superposed.Witness.plain_spread,
    (Superposed.Witness.walks_hold twin α _ plainKem fin (kit (gear plainKem twin) (pairs twin) r) _ _ _ 7 1 one_pos).1, ?_⟩
  have e : Superposed.reads twin (2 ^ 128) (2 ^ 59 - 256) = 2 ^ 128 + (4 * (2 ^ 59 - 256) + 256 + (2 ^ 14 * 256 + 2 ^ 23) * (2 ^ 59 - 256 + 256 + 2)) := rfl
  rw [e]; norm_num⟩
end Refine.MoulinSealedBound.AdaptiveMoves
