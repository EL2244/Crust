import Refine.MoulinHelpedSealed.Refused.Statement
import Refine.MoulinHelpedSealed.Main
import MoulinHelped.Sealed.OnBytes.Refused.Main
import Common.Threshold.Refused.Proof.Gains
/-! # The stricter win on the code is a win on bytes behind the swap -/
noncomputable section
namespace Refine.MoulinHelpedSealed.Refused.Proof
open Rust hiding le
open Classical Finset Function Common Common.Threshold MoulinMajority MoulinHelped MoulinHelped.Sealed.OnBytes Shared.Games Moulin.Proof Aeneas.Std moulin_majority
open MoulinHelped.Sessions (types holding Shares Room)
open Refine.Helped (Tables Rest upper slice storedBytes Laid Formed part)
open Moulin.Proof.Box (Ora)
open scoped ENNReal
open Common.Threshold.Refused
variable {G : Setup} {V : Type} {N : Setting G V}
theorem asRead_voided (g : Config (onBytes N)) :
    asRead { g with log := g.log.voided } = { asRead g with log := (asRead g).log.voided } := by
  simp only [asRead, Log.voided, List.map_map]
  congr 2
  refine List.map_congr_left fun e _ => ?_
  rcases e with ⟨_, _, (_ | _ | _ | _ | _) | _, _, _⟩ | _ <;> rfl
theorem budget_voided (w : Log (layered N.form)) : Budget w.voided ↔ Budget w := by
  have a (j rid) : ages w.voided j rid = ages w j rid := by
    simp only [ages, Log.voided, List.filterMap_map]
    refine List.filterMap_congr fun e _ => ?_
    rcases e with ⟨_, _, _, ⟨_, _ | _⟩, _⟩ | _ <;> rfl
  simp only [Budget, MoulinHelped.Sealed.OnBytes.Good, a, Refused.Proof.corrupt_voided, Refused.Proof.mem_voided]
  exact ⟨fun h i run x y t rid n notes m => h i run _ y t rid n notes ⟨x, rfl, m⟩,
    fun h i run _ y t rid n notes ⟨x, _, m⟩ => h i run x y t rid n notes m⟩
theorem reads_voided {α : Type} {win : Goal (layered N.form) α} (h : Reads win) : Reads win.voided :=
  fun g g' a c c' e₁ e₂ e₃ => h g g' a { c with log := c.log.voided } { c' with log := c'.log.voided } e₁ (congrArg Log.voided e₂) e₃
theorem reach_voided {α : Type} (win : Goal (layered N.form) α) (B) :
    MoulinHelped.Sealed.OnBytes.reach N win.voided B = MoulinHelped.Sealed.OnBytes.reach N win ((onBytes N).swap.run B) := by
  unfold MoulinHelped.Sealed.OnBytes.reach
  rw [← swap_exact _ _ _ _ _ _ (MoulinHelped.Sealed.OnBytes.Refused.Main.meets G V N).1]
  refine congrArg (fun w => Model.adv _ _ _ w B) (funext fun a => funext fun g => ?_)
  simp only [Goal.voided, asRead_voided, budget_voided]
theorem transfer (K r) (hN : Suits N) (hK : Refine.Helped.Sized K) (level A) :
    chance N K r ((model N.form).unapproved level).voided A ≤ forgeryOnBytes N level ((onBytes N).swap.run (lifted N A)) := by
  rw [forgeryOnBytes, ← reach_voided]
  exact upper_le K r _ _ fun _ e => play_le onlinePart batch_holds hN hK (reads_voided (reads_forged level)) Budget A e
theorem unforgeable : Unforgeable := fun G V N K r n₀ M₀ S₀ n M level A hN hK f a m =>
  (transfer K r hN hK level A).trans
    (bytes_unforgeable G V N n₀ M₀ S₀ n M level _ f hN.apart (swap_oracles (lifted_calls a)) (swap_sends (lifted_sends m)))
theorem quantum : UnforgeableQuantum := fun G V N K r n₀ M₀ S₀ n d h M level A hN hK f a m =>
  near_down (bytes_unforgeable_by G V N n₀ M₀ S₀ n d h M level _ f hN.apart
    (swap_gains (lifted_sends m) (lifted_gains m ((Hop.meets _ _ _ _ Call.isOra).2 A n d h a))) (swap_sends (lifted_sends m)))
    (transfer K r hN hK level _)
end Refine.MoulinHelpedSealed.Refused.Proof
