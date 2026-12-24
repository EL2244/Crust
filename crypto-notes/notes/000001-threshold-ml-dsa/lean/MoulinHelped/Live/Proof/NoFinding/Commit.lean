import MoulinHelped.Live.Proof.NoFinding.Clean
import MoulinHelped.Live.Proof.NoFinding.CommitKey
import MoulinHelped.Live.Proof.NoFinding.CommitPacked
open MoulinMajority
namespace MoulinHelped.Live
theorem loadDoor : LoadDoor := loadDoor_of cleanRule
theorem keyDoor : KeyDoor := keyDoor_of cleanRule
end MoulinHelped.Live
