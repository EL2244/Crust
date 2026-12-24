import MoulinMajority.Live.Proof.NoFinding.Alike
import MoulinMajority.Live.Proof.NoFinding.BeforeCommit
import MoulinMajority.Live.Proof.NoFinding.Commit
import MoulinMajority.Live.Proof.NoFinding.Join
/-! # Liveness of majority Moulin: no finding beside corrupt parties that follow the protocol -/
namespace MoulinMajority.Live
/-- Beside corrupt parties that follow the protocol apart from the wide mask in key generation, a key generation that ends well is reported, and no finding blames
anyone unless an honest party refused, but for the error of the check. -/
theorem no_finding : NoFinding := quiet_of earlyRule loadDoor keyDoor loadAlike signAlike keyAlike
end MoulinMajority.Live
