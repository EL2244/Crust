import Refine.GlazeLasting.Proof.Check.Test
import Refine.GlazeLasting.Proof.Check.Meaning
import Refine.Glaze.Proof.Base
/-! # Check computes its text -/
namespace Refine.GlazeLasting.Check
theorem computes : Computes := fun w _ _ _ _ _ _ _ _ _ =>
  have big : 2 ^ 61 ≤ Aeneas.Std.Usize.max := by rw [w.max]; norm_num
  ⟨⟨size_of⟩, ⟨fun g x _ vw => run_spec big g x vw, fun m => test_spec big m, accept_of, ended_of⟩⟩
end Refine.GlazeLasting.Check
