import Common.Regularity.Proof.Ring
import Common.Tools.GaussMeasure
import Common.Tools.Prog
import Common.Tools.RingSlots
import Cost.Proof.Table
import Moulin.Proof.Circuit.Base1
import Moulin.Proof.Oracle.Lifted.Base
import Moulin.Proof.Shell.Base
import Moulin.Proof.Shell.Base.Via
noncomputable section
set_option linter.unusedVariables false
namespace Cost.Chain
open Classical Function Shared.Games Shared.GamesMoulin Common Cost.Val
open Cost.Data (code)
variable {Q Z : Type} {R : Q → Type} {V : Z → Type}

instance : Data Sig := ⟨fun s => code (s.ct, s.z, s.h)⟩

def _root_.Cost.ontoPort (E : Library) (U : Port Q R) (m : ℕ) (e : Z → ℕ × Val) (n : (z : Z) → Val → V z) : Port (Q ⊕ Z) (Two R V) where
  call | .inl x, u => U.call x u | .inr z, u => u = .inr (e z)
  reply | .inl x, r, u => U.reply x r u | .inr z, a, u => a = n z u ∧ u ∈ (E.law (e z).1 (e z).2).support
  fee | .inl x => U.fee x + m + 6 | .inr z => E.toll (.inr (e z))
end Cost.Chain
