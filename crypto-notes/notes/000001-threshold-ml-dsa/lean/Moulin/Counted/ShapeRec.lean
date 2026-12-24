import Common.Regularity.Proof.Ring
import Common.Tools.GaussMeasure
import Common.Tools.Prog
import Common.Tools.RingSlots
import Cost.Proof.LogicParts
import Moulin.Proof.Circuit.Base1
import Moulin.Proof.Oracle.Lifted.Base
import Moulin.Proof.Shell.Base
import Moulin.Proof.Shell.Base.Via
open Common
noncomputable section
set_option synthInstance.checkSynthOrder false
namespace Cost
open Classical Shared.Games Shared.GamesMoulin Cost.Val
open Cost.Data (code)
variable {α σ τ : Type} {E : Library} {v : Val} {c : Code} {b k m t : ℕ}

def via' (e : σ → τ) (ρ : Rep τ) : Rep σ := fun s => ρ (e s)
instance {e : σ → τ} {ρ ρ' : Rep τ} [h : Sub ρ ρ'] : Sub (via' e ρ) (via' e ρ') := ⟨fun _ _ => h.out _ _⟩
instance {e : σ → τ} {ρ ρ' ρ'' : Rep τ} [h : Join ρ ρ' ρ''] : Join (via' e ρ) (via' e ρ') (via' e ρ'') :=
  ⟨fun _ _ => h.left _ _, fun _ _ => h.right _ _⟩

namespace Core

def pkParts (x : PK) := (x.rho, x.A, x.t1)
section
variable {x : PK}
instance {ρ} [h : Ev E v x (via' pkParts ρ) c m] : Ev E v (pkParts x) ρ c m := h.as fun _ => id
instance {ρ x₁ x₂ x₃} [h : Ev E v (x₁, x₂, x₃) ρ c m] : Ev E v (⟨x₁, x₂, x₃⟩ : PK) (via' pkParts ρ) c m := h.as fun _ => id
instance {r} [h : Ev E v (pkParts x).1 r c m] : Ev E v x.rho r c m := h
instance {r} [h : Ev E v (pkParts x).2.1 r c m] : Ev E v x.A r c m := h
instance {r} [h : Ev E v (pkParts x).2.2 r c m] : Ev E v x.t1 r c m := h
end

end Core
end Cost
