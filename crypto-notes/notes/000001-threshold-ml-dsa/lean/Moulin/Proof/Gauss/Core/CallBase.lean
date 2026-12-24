import Common.Tools.Prog
import Moulin.Proof.Gauss.Core.Ideal
import Moulin.Proof.Gauss.Numbers.SampBase
noncomputable section
namespace Shared.Gauss.Core.Anew
open Classical Function Common
variable {S I Q α β σ : Type}
def peek (T : Cover) (y : Bytes) : P Out := (T y).elim (call y) pure

variable (g : Bytes → Out)
def look (T : Cover) (y : Bytes) : Out := (T y).getD (g y)
theorem fixed_peek (T : Cover) (y : Bytes) : fixed g (peek T y) = .pure (look g T y) := by
  unfold peek look; cases T y <;> rfl
theorem fixed_sample {Z : Type} {V : Z → Type} (g : (z : Z) → V z) (p : PMF α) : fixed g (sample p) = p := PMF.bind_pure p

theorem unif_fin {a b : ℕ} {Y : Type} [Fintype Y] [Nonempty Y] {e : Fin a → Fin b} (he : Injective e) :
    (unif (Fin b → Y)).map (· ∘ e) = unif (Fin a → Y) := by convert Numbers.unif_restrict (β := Y) he
end Shared.Gauss.Core.Anew
