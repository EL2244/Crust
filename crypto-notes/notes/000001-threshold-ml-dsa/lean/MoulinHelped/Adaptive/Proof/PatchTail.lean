import MoulinHelped.Adaptive.Proof.PatchLaw
import MoulinHelped.Adaptive.Proof.PatchStages
/-! # The later stages of the patch -/
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.Patch
open Classical Finset Function Shared.Games Moulin.Proof Common
variable {G : Setup} {D : Finset (Party G)} {j h : Party G} {X : Scene G} {δ : Bool → Vals}

/-- The patch is a bijection that keeps mass, and the later stages do their part. -/
theorem tail (H : Due D j X) (hh : (X.d.task.holders \ insert j D).min = h) (B : Base D j h δ X) (y : Moved G) :
    let f := patched D j X.crew X.d X.κ h δ y
    Bijective f ∧ ∀ ω, coinLaw G (f ω) = coinLaw G ω ∧ Tail D j h δ y ω (f ω) X :=
  ⟨patched_bij H hh B y, fun ω => ⟨patched_law H y ω, patched_tail H hh B y ω⟩⟩
end MoulinHelped.Adaptive.Patch
