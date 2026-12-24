import Refine.ChainBoard.Proof.Boards
import Refine.ChainBoard.Proof.FormWrite
import Refine.ChainBoard.Proof.FormRead
import Refine.ChainBoard.Proof.FormStored
import Refine.ChainBoard.Proof.Posts
import Refine.ChainBoard.Proof.Keys
import Refine.ChainBoard.Proof.Service
import Refine.ChainBoard.Proof.Real
import Refine.ChainBoard.Proof.Named
import Refine.ChainBoard.Proof.Founds
import Refine.ChainBoard.Proof.Resumes

/-! # The top theorems -/

namespace Refine.ChainBoard

theorem refines : Claim :=
  ⟨Proof.binding, Proof.sizes,
    fun hw => ⟨Proof.entry_length, Proof.entry_to_bytes hw, Proof.entry_from_bytes hw, Proof.record_to_bytes hw,
      Proof.record_from_head hw, fun H => ⟨Proof.board_to_bytes hw H, Proof.board_from_bytes hw H⟩⟩,
    Proof.rooms, Proof.journals, fun {_} => ⟨Proof.entries_claim, Proof.sessions_claim, Proof.boards_claim,
    Proof.carried, Proof.posts_claim, Proof.covers_claim, Proof.keys_claim, Proof.service_claim, Proof.founds⟩⟩

theorem carried [chain_prepared.Ext] : Carried := Proof.carried

theorem resumes [chain_prepared.Ext] : Resumes := Proof.resumes

theorem onRuns : OnRuns :=
  ⟨Proof.simulates, Proof.holders, Proof.counts, Proof.supplied, Proof.windows, Proof.tableWindows, Proof.rooted,
    Proof.signers, Proof.rounds, Proof.builds, Proof.kept⟩

theorem real : Real := Proof.real

end Refine.ChainBoard
