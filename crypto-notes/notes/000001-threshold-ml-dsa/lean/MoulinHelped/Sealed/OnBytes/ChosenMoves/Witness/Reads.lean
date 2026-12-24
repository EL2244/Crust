import MoulinHelped.Sealed.OnBytes.ChosenMoves.Witness.ReadsStatement
import Common.Hops.Proof.Eval
/-! # The key that a pad reads -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.ChosenMoves
open Classical Finset Common Common.Threshold Common.Hop MoulinMajority Shared.Games Moulin.Proof
open MoulinHelped.Sessions (pairOf)
open Moulin.Engine (nth)
theorem reads_key : ReadsKey := fun G i j spare hedge κ r v k o ne hk => by
  have e : others ({i, j} : Finset (Party G)) i = [j] := by
    have : ({i, j} : Finset (Party G)).erase i = {j} := Finset.erase_insert (by simpa using ne)
    simp [others, this]
  have keys : fixed o ((others ({i, j} : Finset (Party G)) i).mapM fun j => (j, ·) <$> keyOf i spare j (κ j)) = .pure [(j, k)] := by
    rw [e, List.mapM_cons, fixed_bind, fixed_map, hk]
    erw [PMF.pure_map, PMF.pure_bind]; rfl
  have pr : peer i (.pad v (pairOf i j)) = j := by
    rcases lt_or_gt_of_ne ne with l | l
    · simp [peer, pairOf, l.le]
    · simp [peer, pairOf, l.le, ne.symm]
  obtain ⟨f, hf, ef⟩ : ∃ f : Party G → Dig, f j = k ∧ (fun j' => (List.lookup j' [(j, k)]).getD 0) = f := ⟨_, by simp, rfl⟩
  refine ⟨?_, fun n own m => ?_, fun n m z => ?_, fun out => ?_⟩
  all_goals unfold Wish.real
  rotate_right
  · rw [fixed_bind, hk, PMF.pure_bind]
    exact (PMF.pure_map _ _).trans (congrArg PMF.pure (Function.update_self ..))
  all_goals
    rw [fixed_bind, show peers i _ = others {i, j} i from rfl, keys, PMF.pure_bind, ef]
    clear ef keys; subst hf
    simp only [Want.real, padOf, e, List.mapM_cons, List.mapM_nil]
    show PMF.pure _ = _
    simp [spot, keying, unspot]
    generalize peer i (.pad v (pairOf i j)) = j' at pr ⊢
    subst pr; rfl
end MoulinHelped.Sealed.OnBytes.ChosenMoves
