import Sylvanite.Spec.Oracle
/-! A random function on a set of queries that may be infinite. -/
open MeasureTheory
namespace Sylvanite
variable {Q : Type} (R : Q → Type) [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)]

/-- The law of a function whose values are independent and uniform, on the product of the discrete
σ-algebras. -/
noncomputable def randomFn : @Measure (∀ q, R q) (@MeasurableSpace.pi Q R fun _ => ⊤) :=
  letI : ∀ q, MeasurableSpace (R q) := fun _ => ⊤
  Measure.infinitePi fun q => (unif R q).toMeasure

end Sylvanite
