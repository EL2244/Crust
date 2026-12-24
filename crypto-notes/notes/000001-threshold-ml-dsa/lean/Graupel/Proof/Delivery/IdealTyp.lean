import Common.Regularity.Proof.Ring
import Graupel.Proof.Delivery.IdealJoin
/-! # Graupel: a union bound, and the two draws behind the typical set

The typical set of the bound on the hint has a condition on spans and a condition on the length of the second part.
`spansLaw` and `shortLaw` are the draws over which `Hint.SpansOften` and `Hint.ShortOften` bound their failure. -/
noncomputable section
namespace Graupel.Luck.Ideal
open Classical Finset Function Common Graupel.Live
open scoped ENNReal

theorem chance_or_le {α : Type} (p : PMF α) (E A B : α → Prop) (h : ∀ a, E a → A a ∨ B a) :
    chance p E ≤ chance p A + chance p B := by
  unfold chance
  have m : p.toOuterMeasure {a | E a} ≤ p.toOuterMeasure {a | A a} + p.toOuterMeasure {a | B a} :=
    (MeasureTheory.measure_mono fun a ha => h a ha).trans (MeasureTheory.measure_union_le _ _)
  have t := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨outer_ne_top _ _, outer_ne_top _ _⟩) m
  rwa [ENNReal.toReal_add (outer_ne_top _ _) (outer_ne_top _ _)] at t
def spansLaw : PMF (Pair × (Party → Use.Coins .wideNoise)) :=
  testedKey.bind fun s => (unif (Party → Use.Coins .wideNoise)).bind fun u => PMF.pure (s, u)
def shortLaw : PMF (Residues × (Party → Use.Coins .narrowNoise)) :=
  (unif Residues).bind fun φ => (unif (Party → Use.Coins .narrowNoise)).bind fun u' => PMF.pure (φ, u')

end Graupel.Luck.Ideal
