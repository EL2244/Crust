import Block.Requests.Joined.Statement
import Block.Joined.Proof.Game.Steps
/-! # A party with lists names no session and asks for no coin -/
noncomputable section
namespace Block.Listed
open Common Common.Threshold Common.Channels Moulin Classical Function
open Block.Joined
open Block.Requests (τ' rounds' State lists model' protocol' forgery' unlist)
variable [p : Params]

abbrev Call := (IdealSigner.Oracle ⊕ Ask) ⊕ Act rounds' rounds'.V rounds'.D
def isName : Call → Bool | .inl (.inr (.name ..)) | .inl (.inr (.coin _)) => true | _ => false
theorem noName (i n x) (s : State) : (Requests.step i n s x).Calls isName 0 := by
  have as (y) : (Requests.aside i n s y).Calls isName 0 := by
    refine .map (Prog.Calls.via (k := 1) (fun c => ?_) (Joined.noName i _ y s.1))
    rcases c with (_ | _ | _ | _ | _) | _ | _ | _ | _ | _ <;> exact ⟨le_rfl, fun _ => trivial⟩
  have ro (o y l) : (Requests.round i n s o y l).Calls isName 0 := by
    refine Prog.Calls.bind (a := 0 * 0) (b := 0) (Prog.Calls.via (o := fun _ => false) (fun _ => by exact ⟨le_rfl, fun _ => trivial⟩) (.none _ 0)) fun r => ?_
    dsimp only
    split
    · trivial
    · cases Requests.follows r.1
      exacts [⟨le_rfl, fun _ => trivial⟩, ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩]
  unfold Requests.step
  split
  · split_ifs; exacts [ro .., trivial]
  · rename_i c _; cases Requests.plain c; exacts [trivial, as _]
  · exact as _
  · cases s.2 n; exacts [trivial, ro ..]
end Block.Listed
