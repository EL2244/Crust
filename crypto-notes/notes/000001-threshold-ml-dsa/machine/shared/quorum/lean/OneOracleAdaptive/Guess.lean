import OneOracle.CountA
import Adaptive.GuessTop
/-! The counts for the reductions of the sum over families. -/
namespace Threshold.Moulin.OneOracle
open Skel Skel.Q Classical Guess
open E2E (Y)
variable {code : Entry → Lang.Proc} {room : E2E.Setup → E2E.Head → Nat → Nat → Prop} {Rep} (hR : Refines code room Rep)
  {W : Num → Com} {P : Pick} {γ : Rat} {q n k r g : Nat} {C : Clock} {G : Reg XQ Y}
include hR
theorem guess0_few {A : Guess.Adv (Cmd XQ)} (h : Given some (fun f _ => A.Budget f) W P γ q n k r g) (β) :
    Few (q + 2 ^ 31 * n) n (Guess.reduce code room W β A n k r g).solve := by
  obtain ⟨-, -, -, -, hn, -, b0, b1, -⟩ := h
  have b := fun {f x y a} (hf : Flat f x y) h => held_bud (t := ()) (a := a) (laws_plain _ (Guess.fixed W β)) (exec_bud hR) hf h b1
  exact reduce_few hR _ k r g hn ((b flat_xof b0).mono (by omega)) ((b flat_call b1).mono (by omega))
theorem guessT_few {A : Guess.Adv (Timed XQ)} (h : Given Timed.cmd (fun f _ => A.Budget f) W P γ q n k r g) (β) :
    Few (q + 2 ^ 31 * n) n (Guess.reduceT code room W C β A n k r g).solve := by
  obtain ⟨-, -, -, -, hn, -, b0, b1, -⟩ := h
  have b := fun {f x y a} (hf : Flat f x y) h =>
    cost_timed C f ▸ held_bud (t := {}) (a := a) (laws_timed C _ (Guess.fixed W β)) (exec_bud hR) hf h b1
  exact reduceT_few hR _ k r g C hn ((b flat_xof b0).mono (by omega)) ((b flat_call b1).mono (by omega))
theorem guessQ_few {A : Guess.QAdv G (Cmd XQ)} (h : Given some (A.Budget · · ·) W P γ q n k r g) (β t t') :
    FewQ (q + 2 ^ 31 * n) n ((Guess.reduceQ code room G W β A n k r g).solve t t') := by
  obtain ⟨-, -, -, -, -, -, b0, b1, -⟩ := h
  have b := fun {f x y a c} (hf : Flat f x y) h => heldQ_bud (t := ()) (a := a) (cq := c) (laws_plain _ (Guess.fixed W β)) (exec_bud hR) hf h b1
  exact reduceQ_few hR _ k r g ((b flat_xof b0).mono (by omega)) ((b flat_call b1).mono (by omega)) t t'
theorem guessTQ_few {A : Guess.QAdv G (Timed XQ)} (h : Given Timed.cmd (A.Budget · · ·) W P γ q n k r g) (β t t') :
    FewQ (q + 2 ^ 31 * n) n ((Guess.reduceTQ code room G W C β A n k r g).solve t t') := by
  obtain ⟨-, -, -, -, -, -, b0, b1, -⟩ := h
  have b := fun {f x y a c} (hf : Flat f x y) h =>
    cost_timed C f ▸ heldQ_bud (t := {}) (a := a) (cq := c) (laws_timed C _ (Guess.fixed W β)) (exec_bud hR) hf h b1
  exact reduceTQ_few hR _ k r g C ((b flat_xof b0).mono (by omega)) ((b flat_call b1).mono (by omega)) t t'
end Threshold.Moulin.OneOracle
