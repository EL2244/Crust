import Gyre.Async.Witness.Model.Run
import Gyre.Async.Witness.Model.Stage

namespace Gyre.Async

namespace Wit

variable {F : Faults} {t t' : St → Bool}

def KeygenJoined (σ : St) : Prop := σ.Joined keygenSid

def keygenCheck (F : Faults) (t : St → Bool) : Bool :=
  playK ctx F (keygenDeal ++ keygenKing ++ keygenRest) State.init fun σ =>
    noLuckIn ctx σ && (endsWith 3 (showsOf blankOut 0) σ && (joinedB σ keygenSid && t σ))

theorem keygenStage (h : keygenCheck F t = true) : ∃ σ, Stage ctx F 3 (showsOf blankOut 0) KeygenJoined σ :=
  stage_first preFree h fun _ h => joinedB_sound (Bool.and_eq_true_iff.1 h).1

noncomputable def afterKeygen (F : Faults) (ps : List (St → List Ac)) (t : St → Bool) : Bool :=
  playOn ctx F 3 (showsOf blankOut 0) KeygenJoined ps t

noncomputable def reshareCheck (F : Faults) (t : St → Bool) : Bool :=
  afterKeygen F resharePhases fun τ => endsWith 6 (showsOf keyedOut 3) τ && t τ

theorem reshareStage (h : keygenCheck F t = true) (h' : reshareCheck F t' = true) :
    ∃ σ, Stage ctx F 6 (showsOf keyedOut 3) KeygenJoined σ :=
  stage_next (ps := resharePhases) (t := t') preFree (keygenStage h) h' fun _ τ ⟨j, sh, h⟩ _ _ => ⟨j, sh, had_graft_left τ h⟩

noncomputable def afterReshare (F : Faults) (ps : List (St → List Ac)) (t : St → Bool) : Bool :=
  playOn ctx F 6 (showsOf keyedOut 3) KeygenJoined ps t

end Wit

end Gyre.Async
