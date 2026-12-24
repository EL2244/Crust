import Graupel.Proof.WeightsSpec
import Graupel.Statement.Reductions.Engine
noncomputable section
namespace Graupel.Proof.Rows.Wit
open Classical Finset Function

def rowZero : Fin 5 → Fin 11 → ℤ := ![![-90327, -376977, 12624, 218196, 60480, -206774, -396948, 281503, -63485, -2892, 135627],
  ![82968, -72734, 111682, 149489, 17954, 359505, -97569, -146559, 22630, -133026, -32358],
  ![7005, -156480, -254486, -354834, 55554, -125598, -61379, 258786, -62829, 70767, 96276],
  ![429671, 24300, -128154, 117680, 157081, 212818, 26773, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, -74317, -115636, 212818, 26773]]
def Lifts : Prop := pairRoot 385 = 1 ∧ (((pairRoot 1).re.val : ZP), ((pairRoot 1).im.val : ZP)) = FieldP2.toSlot (fieldW ^ 512) ∧
  pairDelta.val % 769 = 707 ∧ ∑ k ∈ range 6, (-1) ^ k * fieldOmega 7 ^ (3 ^ k % 7) = ⟨0, 707⟩
end Graupel.Proof.Rows.Wit
