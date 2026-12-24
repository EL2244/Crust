import LargeTables.Proof.Wire.Ends.Defs
import Common.Tools.Mean
import Common.KeyOnly.Proof.Swap
import Common.Ladder.Proof.Each

/-! # The steps on messages, joined under each fixed function in place of the hash -/
noncomputable section
namespace LargeTables.Wire.Ends
open Common Common.KeyOnly Finset Function Classical
open scoped ENNReal

theorem translates_of (two : ∀ (p : Profile) (R : Rings p), R.Ok → p.f + 2 ≤ p.T) (pads : StepPads) (proper : StepProper) (swap : Swap) (moves : Moves)
    (rare : Rare) (lean : StepLean) (fair : PartFair) (real : PartReal) (counts : PartCounts) (relay : PartRelay) : Translates :=
  fun p R C C' Q W ν start A h h' m ok rings sub card calls => by
  have F : Fine (R := R) C C' := ⟨ok, rings, two p R rings, sub, card⟩
  have pos : 0 ≤ p.luck := by unfold Profile.luck; positivity
  have e : ENNReal.ofReal (2 * (h' + m) * p.luck) = (h' + m : ℕ) * .ofReal p.luck + (h' + m : ℕ) * .ofReal p.luck := by
    rw [← two_mul, ← mul_assoc, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity), ← Nat.cast_add, ENNReal.ofReal_natCast,
      ENNReal.ofReal_ofNat]
  have k := Whole.lift (fun _ : Bytes => unif Out) (game C Q C' ν start A) (gameShown ν C Q start fun w => translate C Q C' (A w))
    (pure False) (pure False) 1 (.ofReal (2 * (h' + m) * p.luck)) fun g => by
    set D := outer g C C' Q ν start A
    have fr := fair p R C C' Q W ν start A g F
    have r := rare p R C C' D _ F fr (counts p R C C' Q W ν start A g h h' m calls)
    obtain ⟨w, l⟩ := moves p R C C' D F fr
    have s₁ := (swap p R C C' _ (proper p R C C' D).1).1
    have s₂ := (swap p R C C' _ (proper p R C C' D).2).2
    rw [one_mul, e, ← add_assoc]
    refine (real p R C C' Q W ν start A g F).trans ((pads p R C C' D F).trans (s₁.trans (add_le_add (w.trans (s₂.trans (add_le_add ?_ r))) (l.trans r))))
    exact (lean p R C C' D F fr).trans ((relay p R C C' Q W ν start A g F).trans (le_self_add.trans le_self_add))
  rw [show lazy _ (pure False) _ True = 0 from (pure_true False).trans (ind_neg not_false), add_zero, add_zero, one_mul] at k
  simp only [← law_eq_lazy] at k
  exact toReal_le_add_ofReal (PMF.apply_ne_top _ _) (by positivity) k

end LargeTables.Wire.Ends
