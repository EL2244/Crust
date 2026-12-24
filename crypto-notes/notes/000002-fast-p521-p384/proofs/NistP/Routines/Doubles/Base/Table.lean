import Isa.Kernel.Eval
import NistP.Kernel.Ours
import NistP.Routines.Doubles.Base.Points
import NistP.Spec.CombThm
import NistP.Spec.P384
/-! # `[k]G` in doubles: the points of the table are the multiples that the schedule names -/
namespace NistP.Routines.Doubles.Base
open NistP.Sched

def tableX (m i : ℕ) : P384.F := (((points.getD m []).getD i (0, 0)).1 : ℕ)
def tableY (m i : ℕ) : P384.F := (((points.getD m []).getD i (0, 0)).2 : ℕ)

theorem points_check : params384.isTables p384_avx2_base.tables (-2) minusHalf points = true := by kernel_decide

theorem points_ok : ∃ H : P384.Point, (-2 : ℤ) • H = P384.G ∧ ∀ m < 8, ∀ i < 32, IsAff ((p384_avx2_base.tables.getD m default).entry i • H) (tableX m i) (tableY m i) := by
  have h := points_check
  unfold tableX tableY
  generalize minusHalf = A at h
  generalize points = L at h ⊢
  simp only [Params.isTables, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨H, hH⟩ := (Curve.onCurve_iff (C := P384)).1 h.1.1
  have a := Curve.isAff_of_toExec hH
  refine ⟨H, Curve.toExec_injective ((Curve.mulInt_sound (C := P384) a h.1.2).trans (Curve.toExec_G (C := P384)).symm), fun m hm i hi => ?_⟩
  obtain ⟨h1, h2⟩ := (Curve.isCombs_sound (C := P384) a h.2).2 m hm
  replace hi : i < 2 ^ (p384_avx2_base.tables.getD m default).low.length := by interval_cases m <;> exact hi
  rw [← h1] at hi
  exact Curve.isAff_of_toExec (h2 i _ (by rw [List.getD_eq_getElem?_getD (l := L.getD m []), List.getElem?_eq_getElem hi]; rfl))

end NistP.Routines.Doubles.Base
