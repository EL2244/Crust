import Rime.Mldsa87.Proof.HashBytes.Plan
import Rime.Mldsa87.Witness.GameControlsStatement
import Rime.Witness.Live.Base
import Shared.Oracle.Lifted.OneHLivePath
open Rime.Mldsa87.MaskedForm.Model Rime.Mldsa87.MaskedForm.Witness.Controls Shared.Games.Lifted.OneH.Live
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Witness
open Classical Finset Function Shared.Games Shared.GamesRime Common
open Shared.Games.Lifted.OneH.Live (Path)
variable {ρ : Row} {W : World ρ.n}
abbrev Table (ρ : Row) (W : World ρ.n) := (z : Ora (signer ρ W)) → z.Ans
structure Follows (Φ : Face (signer ρ W)) (τ : Table ρ W) (g : (z : Φ.Z) → Φ.V z) : Prop where
  support : ∀ z, g z ∈ (Φ.ν z).support
  call : ∃ o a, Lifted.OneH.Live.Path g (Φ.shown o) a
  first : ∀ y, Lifted.OneH.Live.Path τ setup y → Lifted.OneH.Live.Path g (setup.via Φ.text) y
  moves : ∀ y r x l s, Lifted.OneH.Live.Path τ setup y → Live.Goes τ (Controls.answer r x) y.2 l s → (∀ a ∈ s.processes, ¬ Whole.Half a.1.rho) →
    Live.Goes g (fun m s => (Controls.answer r x m s).via Φ.text) y.2 l s ∧
    ∀ k least E f b, ¬ Whole.Half f.1.recoveryData.publicValues.rho → Lifted.OneH.Live.Path τ (tested k least E f s) b → Lifted.OneH.Live.Path g ((tested k least E f s).via Φ.text) b
  challenge : ∀ y c, ¬ Whole.Headed y → Lifted.OneH.Live.Path τ (Controls.challenge y) c → Lifted.OneH.Live.Path g ((Controls.challenge y).via Φ.text) c
def Carries : Prop := ∀ ρ ∈ allowed, ∀ (W : World ρ.n) (τ : Table ρ W), (∀ z, τ z ∈ z.law.support) → (∀ rho, τ (.a rho) = 0) →
  (∀ z, ¬ Whole.Rare z (τ z)) → Faces fun Φ : Face (signer ρ W) => ∃ g, Follows Φ τ g
end Rime.Mldsa87.MaskedForm.Witness
