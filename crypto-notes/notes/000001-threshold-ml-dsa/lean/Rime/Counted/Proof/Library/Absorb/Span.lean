import Rime.Counted.Proof.Library.Absorb.Base
noncomputable section
set_option linter.unusedVariables false
set_option synthInstance.checkSynthOrder false
namespace Cost.Circuit
open Shared.Games Shared.GamesRime Common Cost.Val Cost.Circuit.Ab
variable {L : Lent} {a g : ℕ} {A B B' X Y : Ab} {i l n p q s' : ℕ} {t : Shape} {o : Op}

theorem lay_live [h : Live X] (p : (node X Y).Has t) : lay L a g (.op o) t = wired a o t.left t.right := by
  have e := h.out _ p.2.1
  rcases t with (_ | _) | _ | _ | _
  · exact p.1.elim
  · cases e
  · simp only [lay, e]
  · exact p.1.elim
  · exact p.1.elim
end Cost.Circuit
