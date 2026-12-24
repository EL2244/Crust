import MoulinCores.Proof.Wire.FirstBoard.Defs

/-! # The steps on the board of the first kind, joined -/
namespace MoulinCores.Wire.First.Mid
open Common Finset
open scoped ENNReal
variable {p : Profile} {R : Rings p} {panel : p.Crew → Finset p.Party} {C C' : Finset p.Party} {ε : ℝ}

theorem join (F : Fine (R := R) panel C C' ε) (h₁ : Pads (R := R) panel C C') (h₂ : Hands (R := R) panel C C') (h₃ : Tags (R := R) panel C C' ε)
    (h₄ : Screens (R := R) panel C C' ε) (h₅ : Locks (R := R) panel C C' ε) (h₆ : Last (R := R) panel C C' ε) (D : Caller R Prop) {h' m : ℕ}
    (hD : D.Calls h' m) : Pr (run (realBoard panel C C') D) ≤ Pr (run (lockBoard panel C C') D) + (h' + 4 * m) * ε := by
  have hε : 0 ≤ ε := le_trans (by positivity) (F.rings.large .top)
  have a : Law.Calls (isHash R) D h' := by
    convert hD.1 using 2 with x; rcases x with _ | _ | _ | _ | _ | _ <;> rfl
  have b : Law.Calls (isGuess R) D m := by
    convert hD.2 using 2 with x; rcases x with _ | _ | _ | ⟨_, _ | _ | _ | _, _⟩ | _ | _ <;> rfl
  have all : win (padSide panel C C') D ≤ win (mid panel C C' 3 5) D + (h' + 4 * m) * .ofReal ε := by
    have e : ((h' : ℝ≥0∞) + 4 * m) * .ofReal ε = m * .ofReal ε + h' * .ofReal ε + m * .ofReal ε + m * .ofReal ε + m * .ofReal ε := by ring
    rw [e]
    simp only [← add_assoc]
    refine (h₂ D).trans ((h₃.1 D m b).trans (add_le_add_left ?_ _))
    refine (h₃.2.1 D).trans ((h₃.2.2 D m b).trans (add_le_add_left ?_ _))
    refine (h₄.1 D).trans ((h₄.2 D m b).trans (add_le_add_left ?_ _))
    refine (h₅.1 D h' a).trans (add_le_add_left ?_ _)
    exact (h₅.2 D).trans (h₆.1 D m b)
  have fin : win (mid panel C C' 3 5) D ≠ ⊤ := mean_ind_ne_top _ _
  have two : ((h' : ℝ≥0∞) + 4 * m) * .ofReal ε ≠ ⊤ := by finiteness
  refine (h₁ D).trans ((ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨fin, two⟩) all).trans ?_)
  rw [ENNReal.toReal_add fin two, ENNReal.toReal_mul, ENNReal.toReal_ofReal hε, ENNReal.toReal_add (by finiteness) (by finiteness)]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofNat]
  exact add_le_add_left (h₆.2 D) _

end MoulinCores.Wire.First.Mid
