import Common.Tools.Prog
import Graupel.Proof.Figures.SampBase
import Shared.Gauss.Lemmas.GadgetFreshGraupel
noncomputable section
namespace Graupel.Proof.Hops.Core.Anew
open Classical Function Common
variable {S I Q α β σ : Type}

variable (g : Bytes → Out)
theorem fixed_sample {Z : Type} {V : Z → Type} (g : (z : Z) → V z) (p : PMF α) : fixed g (sample p) = p := PMF.bind_pure p

theorem unif_fin {a b : ℕ} {Y : Type} [Fintype Y] [Nonempty Y] {e : Fin a → Fin b} (he : Injective e) :
    (unif (Fin b → Y)).map (· ∘ e) = unif (Fin a → Y) := by convert Figures.unif_restrict (β := Y) he
end Graupel.Proof.Hops.Core.Anew
