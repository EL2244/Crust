import Target.Counted
import Runs.CarryFacts
import Processor.JoinThrough
import Processor.JoinRun
import Quant.Hide
import Quant.Seeds
import Quant.Born
import Quant.Up
/-! Two games whose steps have one law while an invariant holds are won with the same chance. -/
namespace MlDsa.Processor.Ends
open Skel Skel.Dist Classical Lang Orc

/-- Two games whose steps have one law while I holds. -/
theorem wins_same {C R W F : Type} {st st' : W → C → Orc (R × W)} (I : Oracle → W → Prop) (c : C → Nat) {w : W} (h0 : ∀ O, I O w)
    (h1 : ∀ O w q, c q = 0 → I O w → ∀ g, (under O (st w q)).E g = (under O (st' w q)).E g)
    (h2 : ∀ O w q, c q = 0 → I O w → ∀ g g', (∀ a t, I O t → g (a, t) ≤ g' (a, t)) → (under O (st' w q)).E g ≤ (under O (st' w q)).E g')
    (won : F → W → Orc Bool) (A : Prog C R F) (hA : A.Budget c 0) : wins st w won A = wins st' w won A := by
  rw [wins_eq, wins_eq]
  letI : DecidableEq XQ := fun a b => propDecidable (a = b)
  refine lazy_eq_of_under Problems.PF.univ_ne _ _ [] ind ind fun O _ => ?_
  have hw := h0 O
  clear h0
  induction A generalizing w with
  | ret o => rfl
  | coin d k ih =>
    simp only [Prog.via, Prog.bind, under_coin]
    exact E_congr_supp fun b hb => ih b (hA b hb) hw
  | ask q k ih =>
    have z := Nat.le_zero.1 hA.1
    have go := fun a t (i : I O t) => ih a ((hA.2 a).mono (Nat.sub_le ..)) i
    rw [Prog.via, Prog.via, bind_assoc', bind_assoc', under_bind, under_bind, h1 O w q z hw]
    exact Rat.le_antisymm (h2 O w q z hw _ _ fun a t i => le_of_eq' (go a t i)) (h2 O w q z hw _ _ fun a t i => le_of_eq' (go a t i).symm)
end MlDsa.Processor.Ends
