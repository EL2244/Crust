import Model.TR.PhI
import Model.TR.PhL
import Model.TR.PhM
import Model.TR.PhN
import Model.TR.PhR
import Model.TR.PhS
namespace E2E.TR
set_option linter.unusedSectionVars false
open Lean.Grind MM Fields Classical Skel E2E E2E.RO
variable {K : Kem1} [Tb K]

theorem keeps_phase (c : Cx) (h t : Nat) (a : RReply) (sum : Bytes) (lk : Nat) : Keeps (K := K) c (.phase h t a sum lk) :=
  fun _ _ _ _ H => phase_tri H fun _ _ _ _ φ A => by
    by_cases r : φ.r = 1
    · rw [if_pos r]; exact one_tri H A r a sum lk
    by_cases q : φ.r = 2
    · rw [if_neg r, if_pos q]; exact two_tri H A q a sum lk
    · unfold ronline; dsimp only; rw [if_neg r, if_neg q, if_neg r, if_neg q]; exact Tri.ret ⟨rfl, H⟩

end E2E.TR
