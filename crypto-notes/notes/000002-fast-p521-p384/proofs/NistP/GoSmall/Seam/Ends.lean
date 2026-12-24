import NistP.GoSmall.Seam.Spec
import NistP.GoSmall.Trace.Run
/-! # Runs on memory, without a depth -/
namespace NistP.GoSmall.Seam
open Trace Trace.Link
variable {F : Forms} {C : Curve} (h : Pair C F) (lanes : Bool) (T : Target)

def Ends (files : Ssa.Source) : Reading := fun D main keep out inputs ι Q =>
  ∃ (L : List Call) (E : Call → (ℕ → Data) → Entry), files.Makes F main L ∧ (∃ Φ : Call → St (impl h lanes) → Option (St (impl h lanes)), ∀ c ∈ L, Really T Φ c D E) ∧
    ∀ Φ : Call → St (impl h lanes) → Option (St (impl h lanes)), (∀ c ∈ L, Really T Φ c D E) → files.Ends F Φ L main keep out inputs ι Q

/-- STATUS: what is read of a tree holds of the run of the code whose calls are runs on memory. -/
theorem ends {files D main keep out inputs ι Q} (k : Runs h lanes T files D main keep out inputs ι Q) : Ends h lanes T files D main keep out inputs ι Q := by
  obtain ⟨t, E, f, w, k⟩ := k
  refine ⟨t.calls, E, f.makes, w, fun Φ m σ a i => ?_⟩
  obtain ⟨vs, τ, r, e, a⟩ := k Φ m σ a i
  obtain ⟨l, x, y⟩ := f.1.run e
  exact ⟨l, vs, τ, r, x, y, a⟩

end NistP.GoSmall.Seam
