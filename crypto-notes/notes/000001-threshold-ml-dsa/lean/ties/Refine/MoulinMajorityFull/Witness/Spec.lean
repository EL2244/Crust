import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Refine.MoulinMajorityFull.Proof.StreamKept
import Moulin.Proof.Gauss.Core.OneJoinBase
import Moulin.Proof.Gauss.Numbers.Bridge
import Moulin.Proof.Oracle.Lifted.Base
import MoulinMajority.Proof.Packed.Base
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull.Witness
open Classical Finset Function Shared.Games Moulin.Proof Common
open Common (Sends)

def three : Setup := ⟨3, 2 ^ 20, 2 ^ 20, 2 ^ 20, 2 ^ 20, 2 ^ 20, {0}, fun _ => 0, fun j => j.val + 1, fun _ => 3, fun _ => .c32⟩
def kem : Kem := ⟨fun d => (List.ofFn d ++ List.replicate 1504 0, []), fun _ m => (List.replicate 1568 0, m), fun _ _ => 0,
  fun _ => True, fun _ => True⟩
def kit : Kit three := ⟨kem, id, 2 ^ 20⟩

end Refine.MoulinMajorityFull.Witness
