import Runs.PermFacts
import Runs.One
import Lang.ShipKit
import Sponge.SignerEnd
/-! Two games over the permutation whose steps have one law while an invariant holds. -/
namespace MlDsa.Processor.Ends
open Skel Skel.Dist Classical Lang Orc Sponge
theorem winsP_same {C R W F : Type} {st st' : (Sponge.St → Sponge.St) → W → C → Orc (R × W)} (I : (Sponge.St → Sponge.St) → W → Prop) (c : C → Nat)
    {w : W} (h0 : ∀ π, I π w) (h1 : ∀ π w q, c q = 0 → I π w → ∀ g, (under (sponge π) (st π w q)).E g = (under (sponge π) (st' π w q)).E g)
    (h2 : ∀ π w q, c q = 0 → I π w → ∀ g g', (∀ a t, I π t → g (a, t) ≤ g' (a, t)) →
      (under (sponge π) (st' π w q)).E g ≤ (under (sponge π) (st' π w q)).E g')
    (won : F → W → Orc Bool) (A) (hA : A.Budget (onCmd c) 0) : Sponge.wins st w won A = Sponge.wins st' w won A := by
  refine E_congr _ fun π => ?_
  refine (E_under _ _ ind).symm.trans (Eq.trans ?_ (E_under _ _ ind))
  have hw := h0 π
  clear h0
  induction A generalizing w with
  | ret o => rfl
  | coin d k ih =>
    simp only [Prog.via, Prog.bind, under_coin]
    exact E_congr_supp fun b hb => ih b (hA b hb) hw
  | ask q k ih =>
    have go := fun a t (i : I π t) => ih a ((hA.2 a).mono (Nat.sub_le ..)) i
    cases q with
    | inr p => exact go _ _ hw
    | inl q =>
      have z : c q = 0 := Nat.le_zero.1 hA.1
      rw [Prog.via, Prog.via, bind_assoc', bind_assoc', under_bind, under_bind]
      dsimp only
      rw [under_map, under_map, h1 π w q z hw]
      exact Rat.le_antisymm (h2 π w q z hw _ _ fun a t i => le_of_eq' (go _ t i))
        (h2 π w q z hw _ _ fun a t i => le_of_eq' (go _ t i).symm)
end MlDsa.Processor.Ends
