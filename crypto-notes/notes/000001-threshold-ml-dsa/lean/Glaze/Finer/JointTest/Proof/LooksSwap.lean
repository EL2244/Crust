import Glaze.Finer.JointTest.Proof.Looks
-- A copy of `JointTest.Proof.LooksSwap` for cells of 11 bits and more signers, cut to what is used here.
/-! # Kernels with measurable masses -/
noncomputable section
namespace JointTest.Proof
open MeasureTheory Common
open scoped ENNReal
variable {X Y β γ : Type} [MeasurableSpace X] [MeasurableSpace Y] [Inhabited β] [Countable β] [Inhabited γ] [Countable γ]

/-- The masses of a kernel are measurable. -/
abbrev Reads {β : Type} (k : X → PMF β) : Prop := ∀ b, Measurable fun x => k x b

omit [Inhabited β] [Countable β] in
theorem Reads.comp {k : Y → PMF β} (hk : Reads k) {f : X → Y} (hf : Measurable f) : Reads fun x => k (f x) :=
  fun b => (hk b).comp hf

end JointTest.Proof
