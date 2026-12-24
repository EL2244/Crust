import Freshet.Proof.Views.Top
import Freshet.Proof.Views.HideMain
/-! # Freshet: the forgery bound of the views game, proved

`reduces_holds` and `reducesNotarize_holds` prove the two reductions of `Statement.Claims` from the views game to the
core, key by key, with the loss of the locks (`badBound`). `unforgeable_of_core` and `unforgeableNotarize_of_core` give
the forgery bounds from the core's bounds at the answer and at binding. -/
noncomputable section
namespace Freshet.Views

/-- **The reduction from the views game to the core, with consent at the answer.** -/
theorem reduces_holds : Reduces := reduces_fin badBound

/-- **The reduction from the views game to the core, with consent at binding.** -/
theorem reducesNotarize_holds : ReducesNotarize := reduces_notarize_fin badBound

/-- **The forgery bound of the views game**, from the core's bound at the answer. -/
theorem unforgeable_of_core (hB : Core.BoundAnswer) : Unforgeable := unforgeable_fin badBound hB

/-- **The weaker forgery bound**, from the core's bound at binding. -/
theorem unforgeableNotarize_of_core (hB : Core.BoundBind) : UnforgeableNotarize := unforgeable_notarize_fin badBound hB
end Freshet.Views
