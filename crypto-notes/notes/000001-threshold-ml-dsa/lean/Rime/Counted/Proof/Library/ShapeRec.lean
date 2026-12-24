import Common.Regularity.Proof.Ring
import Common.Tools.GaussMeasure
import Common.Tools.Prog
import Common.Tools.RingSlots
import Cost.Proof.LogicParts
import Rime.Proof.Oracle.Lifted.Base
import Shared.Circuit.Base1
import Shared.Shell.Base
import Shared.Shell.Base.Via
open Common
noncomputable section
set_option synthInstance.checkSynthOrder false
namespace Cost
open Classical Shared.Games Shared.GamesRime Cost.Val
open Cost.Data (code)
variable {α σ τ : Type}

def via (e : σ → τ) (ρ : Rep τ) : Rep σ := fun s => ρ (e s)
instance {e : σ → τ} {ρ ρ' : Rep τ} [h : Sub ρ ρ'] : Sub (via e ρ) (via e ρ') := ⟨fun _ _ => h.out _ _⟩
instance {e : σ → τ} {ρ ρ' ρ'' : Rep τ} [h : Join ρ ρ' ρ''] : Join (via e ρ) (via e ρ') (via e ρ'') :=
  ⟨fun _ _ => h.left _ _, fun _ _ => h.right _ _⟩

namespace Core

def _root_.Rime.Counted.Library.Core.pkParts (x : PK) := (x.rho, x.A, x.t1)

end Core
end Cost
