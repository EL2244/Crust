import Graupel.Statement.Plain
import Shared.Gauss.Lemmas.GadgetFreshGraupel
namespace Graupel.Proof.Figures
open Classical Finset Real
open scoped ENNReal
variable {α β ι : Type}
theorem chance_mono {p : PMF α} {E E' : α → Prop} (h : ∀ x, E x → E' x) : chance p E ≤ chance p E' :=
  p.toOuterMeasure.mono h
theorem chance_or (p : PMF α) (E E' : α → Prop) : chance p (fun x => E x ∨ E' x) ≤ chance p E + chance p E' :=
  MeasureTheory.measure_union_le (μ := p.toOuterMeasure) {x | E x} {x | E' x}
end Graupel.Proof.Figures
