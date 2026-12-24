import Refine.ChainLocked.Proof.Forms
import Refine.ChainLocked.Proof.Trips
import Refine.ChainLocked.Proof.Judge
import Refine.ChainLocked.Proof.Session
import Refine.ChainLocked.Proof.Boards
import Refine.ChainLocked.Proof.Keeps
import Refine.ChainLocked.Proof.Chains
import Refine.ChainLocked.Proof.Duties
import Refine.ChainLocked.Proof.Real
import Refine.ChainLocked.Proof.Notes
import Refine.ChainLocked.Proof.Held
import Refine.ChainLocked.Proof.Sound
import Refine.ChainLocked.Proof.Pieces
import Refine.ChainLocked.Proof.Pipe
import Refine.ChainLocked.Proof.Routes
import Refine.ChainLocked.Proof.Files
import Refine.ChainLocked.Proof.Counts
import Refine.ChainLocked.Proof.OneVote
import Refine.ChainLocked.Proof.Noted
import Refine.ChainLocked.Proof.Cards
/-! # The crate chain-locked: each claim proved -/
namespace Refine.ChainLocked.Main

theorem refines : Refines := ⟨forms, reads, pieces, sends, fun S O R => ⟨cuts S O R, boards S O R, keeps S O R, walks S O R,
  routes S O R, files S O R, ⟨casts S O R, judges S O R, holds S O R⟩⟩⟩
theorem gives : Gives := ⟨joins, paced, tries, fun S O => ⟨roundTrips O, lockedBlocks S O, noted S O, cards S O, built S O, durable,
  ⟨oneVote O, shareRead O, sized O, ownPasses S, sound S O, counts S O, duties S O⟩⟩⟩
theorem real : Real := realCalls
theorem keysExist : KeysExist := Refine.ChainLocked.keysExist

end Refine.ChainLocked.Main
