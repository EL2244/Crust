import Rime.Proof.Sessions.BoxJoin
import Rime.Proof.Sessions.BoxLast
import Rime.Proof.Sessions.BoxReveal
import Rime.Proof.Sessions.BoxSign
namespace Rime.Share
open Rime.Share.Box
theorem boxes (T : Tools) : Boxes := boxes_of T (fun _ _ _ _ _ => fun
  | .s x => step_s x | .f y => step_f y | .tries => step_tries | .deal im => step_deal im | .load i E k => step_load i E k
  | .name gid vs => step_name gid vs
  | .request i l free .offer => step_request (asked_offer i l free)
  | .request i l free (.commit u salt) => step_request (asked_commit i l free u salt)
  | .request i l free (.reveal u S cms sealed ctx M) => step_request (asked_reveal i l free u S cms sealed ctx M)
  | .request i l free (.sign u sd) => step_sign i l free u sd) fun _ _ _ => last
end Rime.Share
