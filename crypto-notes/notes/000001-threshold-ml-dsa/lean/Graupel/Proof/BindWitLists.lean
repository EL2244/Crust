import Graupel.Proof.BindSlot
import Graupel.Proof.RangeWitBase
noncomputable section
namespace Graupel.Proof.Bind
open Classical Finset Polynomial Graupel.Reshare.Range
open scoped ENNReal

theorem shares_line {K : Type} [CommRing K] (H : Finset ℕ) (a b : K) : Shares 2 H (fun i => a + i * b) a :=
  ⟨C b * Polynomial.X + C a, lt_of_le_of_lt natDegree_linear_le (by norm_num), by simp, fun i _ => by simp; ring⟩

end Graupel.Proof.Bind
