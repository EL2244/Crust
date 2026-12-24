import Rime.Mldsa87.Proof.Stamped.BoxBind
import Rime.Mldsa87.Proof.Stamped.BoxJoin
import Rime.Mldsa87.Proof.Stamped.BoxLast
namespace Rime.Mldsa87.Share
theorem boxes (T : Tools) : Boxes := Over.boxes_of T (fun _ _ _ _ _ x => match x with
  | .s _ => Over.step_s _ | .f _ => Over.step_f _ | .tries => Over.step_tries | .deal _ => Over.step_deal _
  | .load .. => Over.step_load _ _ _ | .name .. => Over.step_name _ _
  | .request _ _ _ .offer => Over.step_request (Over.asked_offer _ _ _)
  | .request _ _ _ (.commit ..) => Over.step_request (Over.asked_commit _ _ _ _ _ _)
  | .request _ _ _ (.bind ..) => Over.step_request (Over.asked_bind _ _ _ _ _ _)
  | .request _ _ _ (.sign ..) => Over.step_request (Over.asked_sign _ _ _ _ _ _ _ _)) fun _ _ _ _ _ => Over.last
end Rime.Mldsa87.Share
