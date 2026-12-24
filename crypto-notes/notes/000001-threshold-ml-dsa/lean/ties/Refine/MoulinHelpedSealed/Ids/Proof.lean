import Refine.MoulinHelpedSealed.Ids.Statement
import Refine.MoulinHelpedSealed.Main
import Refine.MoulinHelpedSealed.Unhit.Proof
import Refine.MoulinHelpedSealed.Witness.Zero
import MoulinHelped.Sealed.OnBytes.Ids.Main
/-! # The bounds on the code, from the bounds on bytes -/
noncomputable section
namespace Refine.MoulinHelpedSealed.Ids
open Rust hiding le
open Classical Finset Function Common Common.Threshold MoulinMajority MoulinHelped MoulinHelped.Sealed.OnBytes Shared.Games Moulin.Proof Aeneas.Std moulin_majority
open MoulinHelped.Sessions (types)
open MoulinHelped.Sealed.OnBytes.Ids (fewIds)
set_option exponentiation.threshold 300
variable {G : Setup} {V α : Type} {N : Setting G V}

theorem reads_under {win : Goal (layered N.form) α} (h : Reads win) (S) : Reads (fewIds S win) := fun g g' a c c' e₁ e₂ e₃ => by
  simp only [fewIds, Hop.via_bind, Hop.fixed_bind, h g g' a c c' e₁ e₂ e₃, e₂]
  rfl
theorem carried {K r} (hN : Suits N) (hK : Refine.Helped.Sized K) {win : Goal (layered N.form) α} (h : Reads win) (S A) :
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
theorem carriedVoided {K r} (hN : Suits N) (hK : Refine.Helped.Sized K) (level S A) :
    chance N K r (fewIds S ((model N.form).unapproved level)).voided A ≤
      reach N (fewIds S ((model N.form).unapproved level)) ((onBytes N).swap.run (lifted N A)) :=
  (upper_le K r _ _ fun _ e => play_le onlinePart batch_holds hN hK (Refused.Proof.reads_voided (reads_under (reads_forged level) S)) Budget A e).trans_eq
    (Refused.Proof.reach_voided ..)
theorem voided_holds : Voided := fun G V N _ _ n₀ M₀ S₀ S n M level A hN hK f a m =>
  (carriedVoided hN hK level S A).trans (Sealed.OnBytes.Ids.unforgeable G V N n₀ M₀ S₀ S n M level _ f hN.apart
    (Common.Threshold.Refused.swap_oracles (lifted_calls a)) (Common.Threshold.Refused.swap_sends (lifted_sends m)))
theorem voidedQuantum_holds : VoidedQuantum := fun G V N _ _ n₀ M₀ S₀ S n d h M level A hN hK f a m =>
  near_down (Sealed.OnBytes.Ids.unforgeable_by G V N n₀ M₀ S₀ S n d h M level _ f hN.apart
    (Common.Threshold.Refused.swap_gains (lifted_sends m) (lifted_gains m ((Hop.meets _ _ _ _ Call.isOra).2 A n d h a)))
    (Common.Threshold.Refused.swap_sends (lifted_sends m))) (carriedVoided hN hK level S _)
theorem plain_holds : Plain := fun G V N K r n₀ M₀ S₀ S n M level A hN hK f h a m =>
  (Unhit.all_le K r hN hK (Refused.Proof.reads_voided (reads_under (reads_forged level) S)) h).trans ((bytes_unhit_borne G V _ N _ _ _ M hN.laid.ok hN.apart
    (lifted_gains m ((Hop.meets _ _ _ _ Call.isOra).1 A n a)) (lifted_sends m)).trans (add_le_add ((Refused.Proof.reach_voided ..).trans_le
      (Sealed.OnBytes.Ids.unforgeable G V N n₀ M₀ S₀ S n M level _ f hN.apart (Common.Threshold.Refused.swap_oracles (lifted_calls a))
        (Common.Threshold.Refused.swap_sends (lifted_sends m)))) le_rfl))
theorem plainSecret_holds : PlainSecret := fun G V N K r n₀ M₀ S₀ S n M pre A hN hK f h a m =>
  (Unhit.all_le K r hN hK (reads_under reads_found S) h).trans ((bytes_unhit_borne G V _ N _ _ _ M hN.laid.ok hN.apart
    (lifted_gains m ((Hop.meets _ _ _ _ Call.isOra).1 A n a)) (lifted_sends m)).trans
      (add_le_add (Sealed.OnBytes.Ids.secret G V N n₀ M₀ S₀ S n M pre _ f hN.apart (lifted_calls a) (lifted_sends m)) le_rfl))
theorem roomy_holds : Roomy := fun wide => by
  obtain ⟨N, key, kept, suits, ⟨ok, ⟨c₁, c₂, c₃, c₄, -⟩, -⟩, -, -, -, -, drawn, -, held, -⟩ := zero wide
  obtain ⟨v, u⟩ := held ⟨1, by decide⟩ (by decide)
  exact ⟨big, N, 1024, 1024, 3, suits, ⟨_, mem_singleton_self _⟩, ⟨ok, ⟨c₁, c₂, c₃, c₄, by norm_num [big], by norm_num [big], by norm_num [big]⟩,
    ⟨by norm_num [big], by norm_num [big], by norm_num [big], by norm_num [Sealed.OnBytes.moves]⟩, by norm_num [own, big]⟩,
    zeroTable big, _, drawn _ fun _ => rfl, List.ne_nil_of_mem (List.mem_map.2 ⟨_, u, rfl⟩)⟩
end Refine.MoulinHelpedSealed.Ids
