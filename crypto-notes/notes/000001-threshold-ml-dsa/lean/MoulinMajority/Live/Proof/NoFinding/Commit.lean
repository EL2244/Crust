import MoulinMajority.Live.Proof.NoFinding.Clean
import MoulinMajority.Live.Proof.NoFinding.CommitKey
import MoulinMajority.Live.Proof.NoFinding.CommitPacked
namespace MoulinMajority.Live
theorem loadDoor : LoadDoor := loadDoor_of cleanRule
theorem keyDoor : KeyDoor := keyDoor_of cleanRule
end MoulinMajority.Live
