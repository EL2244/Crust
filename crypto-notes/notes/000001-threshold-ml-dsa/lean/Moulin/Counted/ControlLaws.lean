import Common.Regularity.Proof.Ring
import Common.Tools.GaussMeasure
import Common.Tools.Prog
import Common.Tools.RingSlots
import Cost.Statement.Machine
import Moulin.Proof.Circuit.Base1
import Moulin.Proof.Oracle.Lifted.Base
import Moulin.Proof.Shell.Base
import Moulin.Proof.Shell.Base.Via
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 1000
set_option exponentiation.threshold 600
namespace Cost.Shape
open Classical Shared.Games Shared.GamesMoulin Common Cost.Val
open Cost.Data (code)
variable {α : Type} {n k k' g ρ z : ℕ}

theorem code_rows [Data α] (f : Fin n → α) : code f = (List.ofFn fun i => code (f i)).foldr pair (num 0) := by
  show List.foldr _ _ _ = List.foldr _ _ (List.ofFn (code ∘ f)); rw [← List.map_ofFn, List.foldr_map]
end Cost.Shape
