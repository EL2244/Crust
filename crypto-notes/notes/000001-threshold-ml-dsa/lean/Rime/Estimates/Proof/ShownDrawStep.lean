import Rime.Estimates.Model.Entries
import Rime.Estimates.Proof.ShownDrawBase
import Rime.Estimates.Proof.ShownPlan
noncomputable section
namespace Rime.Estimates.Shown.Late
open Classical Finset Function Shared.Games Shared.GamesRime Common
variable {ρ : Row} {W : World ρ.n}
def off (o : Option Dig) : Ask (Gs ρ W) (Masked.Point ρ W) → Bool
  | .own (.dither l) | .pair _ (.dither l) => o ≠ some l | _ => false
section Signer
variable {τ : Asks ρ W} {o : Option Dig} (g : Group (Gs ρ W)) (a : Share (Gs ρ W))
theorem quiet_parts : Quiet τ (off o) Masked.offer ∧ (∀ u salt, Quiet τ (off o) (Masked.values g a u salt)) ∧
    (∀ c pad, Quiet τ (off o) (Masked.picks g Masked.fips c pad)) ∧ (∀ k msg, Quiet τ (off o) (digest Masked.fips k msg)) ∧
    (∀ R v X k c, Quiet τ (off o) (Masked.flag R v X k c)) ∧ ∀ S v X k c, Quiet τ (off o) (Masked.share a S v X k c) := by
  refine ⟨?_, fun _ _ => ?_, fun _ _ => ?_, fun _ _ => ?_, fun _ _ _ _ _ => ?_, fun _ _ _ _ _ => ?_⟩
  all_goals simp only [Masked.offer, Masked.values, Masked.picks, steer, digest, Masked.flag, Masked.share, Masked.masks,
    Masked.H, Masked.own, Masked.fips]
  all_goals repeat' first
    | with_reducible_and_instances first
      | exact quiet_pure _ | exact quiet_sample _ | refine quiet_each fun _ => ?_ | refine quiet_map ?_
      | refine quiet_bind ?_ fun _ => ?_ | refine quiet_ite ?_ ?_ | refine quiet_elim ?_ fun _ => ?_
    | exact quiet_call rfl
theorem quiet_noise {gid : Dig} (h : o = some (τ (.h (.estimate gid)))) (i) : Quiet τ (off o) (noise (.estimate gid) id i) := by
  refine ⟨rfl, quiet_each fun j => quiet_ite (quiet_call ?_) (quiet_ite (quiet_call ?_) trivial)⟩ <;> simp [off, h]
end Signer

end Rime.Estimates.Shown.Late
