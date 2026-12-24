import Graupel.Proof.HeadPolyLists
import Graupel.Proof.HeadSpec
namespace Graupel.Proof.Head.Cells
theorem value_ok : cells plainL (-0.69) 0.005 634 (1 - 33 / 10 ^ 12) (1 + 33 / 10 ^ 12) = true := by decide +kernel
theorem slope_ok : cells (dv plainL) (-0.69) 0.005 634 (-27 / 10 ^ 12) (27 / 10 ^ 12) = true := by decide +kernel
theorem bend_ok : cells (dv (dv plainL)) (-0.69) 0.005 634 (-132 / 10 ^ 13) (132 / 10 ^ 13) = true := by decide +kernel
theorem basis_ok : cells (add (risingL 11) (smul (-1) plainL)) (-0.69) 0.317 10 (-1 / 10 ^ 18) (1 / 10 ^ 18) = true := by
  decide +kernel
end Graupel.Proof.Head.Cells

namespace Graupel.Proof.Head
open Graupel.Proof.Head.Cells
theorem curve : Curve := by
  intro x hx
  have lo : ∀ y ∈ Set.Icc (-0.69 : ℝ) 5.65, ((-0.69 : ℚ) : ℝ) ≤ y := fun y hy => by push_cast; linarith [hy.1]
  have hi : ∀ y ∈ Set.Icc (-0.69 : ℝ) 5.65, y ≤ ((-0.69 : ℚ) : ℝ) + 2 * ((633 : ℕ) + 1) * ((0.005 : ℚ) : ℝ) :=
    fun y hy => by push_cast; linarith [hy.2]
  have a := cells_spec value_ok (lo x hx) (hi x hx)
  have b := cells_spec slope_ok (lo x hx) (hi x hx)
  have c := cells_spec basis_ok (lo x hx) (by push_cast; linarith [hx.2])
  rw [ev_add, ev_smul, ← rising_eq, ← plain_eq] at c
  rw [← plain_eq] at a; rw [← slope_eq] at b
  push_cast at a b c
  refine ⟨abs_le.2 ⟨by linarith [a.1], by linarith [a.2]⟩, abs_le.2 ⟨by linarith [b.1], by linarith [b.2]⟩,
    abs_le.2 ⟨by linarith [c.1], by linarith [c.2]⟩, fun y hy => ?_⟩
  have t := taylor (cs := plainL) (L := 132 / 10 ^ 13) (fun z hz => by
    have d := cells_spec bend_ok (lo z hz) (hi z hz)
    push_cast at d
    exact abs_le.2 ⟨by linarith [d.1], by linarith [d.2]⟩) hx hy
  rw [← plain_eq, ← plain_eq, ← slope_eq] at t
  exact t.trans_eq (by ring)
theorem steady : Steady := fun x hx y hy => by
  rw [plain_eq, plain_eq]
  refine lipschitz (fun z hz => ?_) hx hy
  rw [← slope_eq]
  exact (curve z hz).2.1

end Graupel.Proof.Head
