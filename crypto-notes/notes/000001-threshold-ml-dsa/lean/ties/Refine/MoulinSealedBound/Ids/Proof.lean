import Refine.MoulinSealedBound.Ids.Statement
import Refine.MoulinSealedBound.Main
import Refine.MoulinSealedBound.Witness.Falls
import MoulinMajority.Sealed.OnBytes.Ids.Main
/-! # The bounds on the code, from the bounds on bytes -/
noncomputable section
namespace Refine.MoulinSealedBound.Ids
open Rust hiding le
open Classical Finset Function Common Common.Threshold MoulinMajority MoulinMajority.Sealed.OnBytes Shared.Games Moulin.Proof Aeneas.Std moulin_majority
open MoulinMajority.Sessions (types)
open MoulinMajority.Sealed.OnBytes.Ids (fewIds)
set_option exponentiation.threshold 300
variable {G : Setup} {V α : Type} {N : Setting G V}

theorem reads_under {win : Goal (layered N.form) α} (h : Reads win) (S) : Reads (fewIds S win) := fun g g' a c c' e₁ e₂ e₃ => by
  simp only [fewIds, Hop.via_bind, Hop.fixed_bind, h g g' a c c' e₁ e₂ e₃, e₂]
  rfl
theorem carried {K r} (hN : Suits N) (hK : Refine.Moulin.Sized K) {win : Goal (layered N.form) α} (h : Reads win) (S A) :
    chance N K r (fewIds S win) A ≤ reach N (fewIds S win) (lifted N A) :=
  upper_le K r _ _ fun _ e => play_le onlinePart batch_holds hN hK (reads_under h S) Budget A e
theorem unforgeable_holds : Unforgeable := fun G V N _ _ n₀ M₀ S₀ S n M level A hN hK f a m =>
  (carried hN hK (reads_forged level) S A).trans (Sealed.OnBytes.Ids.unforgeable G V N n₀ M₀ S₀ S n M level _ f hN.apart (lifted_calls a) (lifted_sends m))
theorem secret_holds : Secret := fun G V N _ _ n₀ M₀ S₀ S n M pre A hN hK f a m =>
  (carried hN hK reads_found S A).trans (Sealed.OnBytes.Ids.secret G V N n₀ M₀ S₀ S n M pre _ f hN.apart (lifted_calls a) (lifted_sends m))
theorem unforgeableQuantum_holds : UnforgeableQuantum := fun G V N _ _ n₀ M₀ S₀ S n d h M level A hN hK f a m =>
  near_down (Sealed.OnBytes.Ids.unforgeable_by G V N n₀ M₀ S₀ S n d h M level _ f hN.apart (lifted_gains m ((Hop.meets _ _ _ _ Call.isOra).2 A n d h a)) (lifted_sends m))
    (carried hN hK (reads_forged level) S _)
theorem secretQuantum_holds : SecretQuantum := fun G V N _ _ n₀ M₀ S₀ S n d h M pre A hN hK f a m =>
  near_down (Sealed.OnBytes.Ids.secret_by G V N n₀ M₀ S₀ S n d h M pre _ f hN.apart (lifted_gains m ((Hop.meets _ _ _ _ Call.isOra).2 A n d h a)) (lifted_sends m))
    (carried hN hK reads_found S _)
theorem roomy_holds : Roomy := fun wide =>
  let N : Setting big Unit := ⟨.ret ((), fun _ => false), fun _ _ => 3, 0, Refine.Moulin.Witness.committeeBytes 4 0, fun _ => List.ofFn (0 : Dig)⟩
  have h := big_fits wide N rfl rfl (fun _ => List.length_ofFn) trivial fun _ => trivial
  ⟨big, N, 108, 108, 108, h.1, ⟨_, mem_singleton_self _⟩, h.2.1, ⟨trivial, trivial, trivial, trivial, by norm_num [big], by norm_num [big], by norm_num [big]⟩,
    ⟨by norm_num [big], by norm_num [big], by norm_num [big], by norm_num [Sealed.OnBytes.moves]⟩, by norm_num [own, big]⟩
end Refine.MoulinSealedBound.Ids
