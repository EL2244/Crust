import Ogive.Proof.Integers.Program
import Ogive.Proof.Integers.Noise
import Ogive.Proof.Integers.Count
import Ogive.Proof.Integers.Scored
import Ogive.Proof.Integers.Mixture
import Ogive.Proof.Integers.Kit
import Ogive.Proof.Integers.Weights
import Ogive.Proof.Integers.Drawn
import Ogive.Proof.Integers.Pads
import Ogive.Proof.Rows.Grids
import Ogive.Proof.Rows.Height
import Ogive.Proof.Rows.Pairs
/-! # The claims on the integer programs -/
namespace Ogive.Ints

theorem program : Program := toProgram padSize
theorem grids : Grids := (toGrids weights heights).1
theorem drawn : Drawn := (toDrawn grids (toGrids weights heights).2 often).1
theorem scored : Scored := toScored program (toDrawn grids (toGrids weights heights).2 often).2 noiseLe (toCount mixture) excess
theorem inside : Ogive.Inside := (toDrawn grids (toGrids weights heights).2 often).2
theorem vectors : Vectors := ⟨vectors_score, vectors_kit.1, vectors_kit.2, Kit.table_four⟩
theorem three_stock : Three.Stock := fun _ _ h => by rw [Three.keyTerm, h]; rfl
theorem pairs_stock : Pairs.Stock := fun _ _ _ h => by rw [Pairs.keyTerm, h]; rfl
theorem sampled : Three.Sampled := toSampled scored drawn
theorem pairs_inNumbers : Pairs.Unforgeable → Pairs.InNumbers := toPairs losses drawn
end Ogive.Ints
