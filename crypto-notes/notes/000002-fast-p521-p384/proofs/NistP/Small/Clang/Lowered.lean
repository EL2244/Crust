import NistP.Small.Check.Clang
import NistP.Small.Prep.Fit
/-! # c/ as lower.py gives it -/
namespace NistP.Small.Clang
open Isa NistP.Word Isa.Word NistP.Edge NistP.Edge.Sym NistP.Small.Text

def x86 : String := include_str "x86.ll"
def a64 : String := include_str "a64.ll"

theorem refuses {P D i} (c : refusesOk P D i = true) : SmallBase.Words.Acts P (Prep.entry D i) fun x y => y = (unmade D i).eval ⟨fun _ _ => [], fun _ _ => True⟩ x := by
  simp only [refusesOk, Option.any_eq_true] at c
  obtain ⟨g, e, c⟩ := c
  intro Y m args x ld I pw _
  refine (pathFn_sound (F := ⟨fun _ _ => [], fun _ _ => True⟩) (fun _ _ => trivial) rules_ok (by simp) e ld I pw (by simp)).mono fun v m' ⟨a, b, y, ey, q⟩ => ⟨a, b, y, ?_, q⟩
  exact ey.symm.trans (sameFn_sound (fun _ _ h => by simp at h) c x)

end NistP.Small.Clang
