import Ml87.Nilas.Proof.LateTop
import Ml87.Nilas.Witness.Vouches
-- A copy of `Nilas.Witness.Late` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # Witnesses for approval at Answer -/
noncomputable section
namespace Nilas.Late.Witness
open Common ShortLived ShortLived.Witness Nilas.Witness Classical Function

/-- The win can be met: with an identity scheme that binds nothing, the forger of `vouchesAreNeeded` wins for sure. -/
theorem canBeWon (P : Params) (h2 : 2 ≤ P.T) (h128 : P.T ≤ 128) : verified P lax 1 (Leak.quiet P lax (forger P)) = 1 := by
  rw [← (LateSteps.coversL P lax 1).2]
  refine sure _ fun g => ?_
  have e : ∀ x, fixed g (hashH x : Code Unit P.b Out) = .pure (g (.h x)) := fun _ => rfl
  have win : ∀ a : Rho × Mat, fixed g (verifiedWins P lax a (claim P.T a (zeroAt (fun x => g (.h x)) a (formatted [] [])))
      (⟨[((), ())], [], fun _ => none, 0, []⟩, [])) = .pure True := fun a => by
    have pk : ∀ σ, (claim P.T a σ).c.pk a = PK.of a 0 := fun _ => by simp [claim, Certificate.pk, PK.of]
    have key : ∀ σ j, 1 ≤ j → j ≤ P.T → (claim P.T a σ).L.key j = some () := fun _ j _ _ => by
      simp only [claim, Committee.key]; rw [if_neg (by omega), List.getElem?_replicate, if_pos (by omega)]
    simp only [verifiedWins, verifier, pk]
    rw [if_neg (by simp [claim])]
    simp only [fixed_bind, G, fixed_call, PMF.pure_bind, fixed_pure]
    rw [fixed_all g (fun x hx => by
      have := List.mem_range'_1.1 (List.of_mem_zip hx).1
      rw [key _ x.1 this.1 (by omega)]; rfl), PMF.pure_bind,
      fixed_all g (fun x hx => by rw [List.mem_singleton.1 hx]; exact accepts_zero e a _), PMF.pure_bind, PMF.pure_bind,
      Hop.fixed_eval g (Plan.noDraw_digest _ _), PMF.pure_bind]
    congr 1
    refine eq_true ⟨⟨⟨⟨h2, le_rfl, h128, by simp [claim], by simp [claim]⟩, rfl, by simp [claim], List.pairwise_lt_range' .., fun j hj => ?_,
      by simp [claim], by simp⟩, by simp [claim], by simp [claim], by simp⟩, by simp [claim], by simp [claim], 1, ?_, 0, ((), ()), rfl,
      by simp, key _ 1 le_rfl (by omega), fun ⟨_, _, h, _⟩ => nomatch h⟩
    · have := List.mem_range'_1.1 hj; exact ⟨this.1, by simp only [claim]; omega⟩
    · exact List.mem_range'_1.2 ⟨le_rfl, by omega⟩
  exact (congrArg (PMF.bind (unif (Rho × Mat))) (funext win)).trans (PMF.bind_const ..)

end Nilas.Late.Witness
