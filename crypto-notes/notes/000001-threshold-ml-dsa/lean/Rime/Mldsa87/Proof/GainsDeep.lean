import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Shared.Circuit.Base1
open Common.SmallRange
noncomputable section
namespace Rime
open Common

theorem factor_chance_mem {X P Y : Type} {Z : P → Type} [Fintype Y] [Nonempty Y] [∀ s, Fintype (Z s)] [∀ s, Nonempty (Z s)]
    (s : X → P) (b : Bool) (D : Player s Y Z) : 0 ≤ chance s b D ∧ chance s b D ≤ 1 := by
  cases b <;> exact ⟨ENNReal.toReal_nonneg, ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using PMF.coe_le_one _ _)⟩
end Rime
