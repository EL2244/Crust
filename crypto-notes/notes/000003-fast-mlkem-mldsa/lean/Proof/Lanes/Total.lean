import Proof.Lanes.Use
import Proof.Routine.Sound
/-! # Routines that may be called on any input -/
namespace PQ
open Isa PQ.Lanes

/-- The routine is safe on all inputs, and gives its result on those that meet the precondition. -/
def Meaning.total (μ : Meaning) : Meaning := { μ with pre := fun _ => True, post := fun i o => μ.pre i → μ.post i o }

theorem Meaning.total_of {μ : Meaning} {f : Fn} {F : Calls} (plain : ∀ x, f.Pre F x)
    (h : ∀ x, μ.pre (cut μ.sig.inSizes (μ.sig.words x)) →
      f.Pre F x ∧ μ.post (cut μ.sig.inSizes (μ.sig.words x)) (cut μ.sig.outSizes (f.eval F x))) (x : List W)
    (_ : μ.total.pre (cut μ.total.sig.inSizes (μ.total.sig.words x))) :
    f.Pre F x ∧ μ.total.post (cut μ.total.sig.inSizes (μ.total.sig.words x)) (cut μ.total.sig.outSizes (f.eval F x)) :=
  ⟨plain x, fun p => (h x p).2⟩

end PQ
