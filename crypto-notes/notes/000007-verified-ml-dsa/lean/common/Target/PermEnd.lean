import Target.PermStmt
import Target.SignerEnd
import Runs.Perm
import Params
/-! The step to one oracle, after the step to the permutation. -/
namespace MlDsa.Signer.Std
open Skel Sponge Target Processor
open OnProgram (entry fine)
theorem secureP_of {T F run off a₀} (h : Tight F T)
    (o : Signer.SecureP run off a₀ (reduceP OnBinary.binSponge OnBinary.idle entry (binShows entry))) :
    SecureP T F run off a₀ (reduceP OnBinary.binSponge OnBinary.idle entry (binShows entry)) := fun s A q k n ℓ m z a b c d e =>
  have w := o s A q k n ℓ m z a b c d e
  ⟨Rat.le_trans w.1 (Rat.add_le_add_right.2 (lsum_le fun g _ =>
      Rat.add_le_add_right.2 (Rat.add_le_add_right.2 (adv_le (h.term (w.2 g)).1 s)))),
    fun g => ⟨(h.term (w.2 g)).2, usesP fine still _ A (budget_le (fun c => by cases c <;> simp [onCmd] <;> omega) z) a b c m g⟩⟩
end MlDsa.Signer.Std
