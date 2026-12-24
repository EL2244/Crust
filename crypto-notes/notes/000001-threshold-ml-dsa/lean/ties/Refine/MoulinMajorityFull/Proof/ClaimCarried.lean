import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Refine.MoulinMajorityFull.Proof.StreamKept
import Moulin.Proof.Gauss.Core.OneJoinBase
import Moulin.Proof.Gauss.Numbers.Bridge
import Moulin.Proof.Oracle.Lifted.Base
import MoulinMajority.Proof.Packed.Base
/-! # The lengths of ML-KEM-1024, as a premise on the kit

The game on bytes takes any KEM. The code tests a ciphertext by its length alone and reads host keys of a fixed
length, so the claims on code ask the same of the kit. -/
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Function Shared.Games Moulin.Proof Common
open Common (Layer Gains Sends)
open Moulin.Proof.Box (X)
variable {G : Setup}

/-- A ciphertext passes the kit's test exactly when it has 1,568 bytes, and each host key has 1,568 bytes. -/
def _root_.MoulinMajority.Kit.Takes (k : Kit G) : Prop :=
  (∀ ct : Bytes, k.K.ct ct ↔ ct.length = 1568) ∧ ∀ s, (k.K.gen s).1.length = 1568

end Refine.MoulinMajorityFull
