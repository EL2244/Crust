import NistP.Cores.Common.Witness
import NistP.Cores.Common.Scaled
/-! # The specifications in `Stated` refuse a wrong function (for the other two, `Cores/Common/Witness`) -/
open Isa

namespace NistP.Small.Routine.P384
open NistP.Shell NistP.Shell.P384

/-- STATUS: a function that writes zeros meets neither `CoreMulScaled` nor `CoreBaseHom`: it fails at k = 1 and P = G with Z = 1, which meet the conditions on the inputs. -/
theorem zeros_fail : ¬ CoreMulScaled (fun _ => List.replicate 18 0) ∧ ¬ CoreBaseHom (fun _ => List.replicate 18 0) := by
  have z : fe (sub (List.replicate 18 (0 : W)) 12 6) = 0 := by
    rw [fe, show lv (sub (List.replicate 18 (0 : W)) 12 6) = 0 by decide +kernel]; simp
  have one : (1 : ℕ) < C.n := by decide +kernel
  have s (r : List W) : sc (sub (scalarOne ++ r) 0 6) ≠ 0 := by rw [sc, scalarOne_val]; simp
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have a : sub (scalarOne ++ (gx ++ gy ++ scalarOne)) 6 6 = sub (scalarOne ++ gx ++ gy) 6 6 := by decide +kernel
    have b : sub (scalarOne ++ (gx ++ gy ++ scalarOne)) 12 6 = sub (scalarOne ++ gx ++ gy) 12 6 := by decide +kernel
    have c : sub (scalarOne ++ (gx ++ gy ++ scalarOne)) 18 6 = scalarOne := by decide +kernel
    have d : fe scalarOne = 1 := by rw [fe, show lv scalarOne = 1 by decide +kernel]; simp
    obtain ⟨-, -, -, x, y, -, hz, -⟩ := h (scalarOne ++ (gx ++ gy ++ scalarOne)) C.G (by rw [scalarOne_val]; exact one) (s _) (a ▸ one_G_aff.1) (b ▸ one_G_aff.2.1) (by rw [c]; show lv scalarOne < C.p; decide +kernel)
      (by rw [a, b, c, d]; exact ⟨_, _, one_G_aff.2.2, one_ne_zero, by simp, by simp⟩)
    exact hz z
  · obtain ⟨-, -, -, x, y, -, hz, -⟩ := h (scalarOne ++ []) (by rw [scalarOne_val]; exact one) (s _)
    exact hz z

end NistP.Small.Routine.P384

namespace NistP.Small.Routine.P521
open NistP.Shell NistP.Shell.P521

/-- STATUS: a function that writes zeros meets neither `CoreMulScaled` nor `CoreBaseHom`: it fails at k = 1 and P = G with Z = 1, which meet the conditions on the inputs. -/
theorem zeros_fail : ¬ CoreMulScaled (fun _ => List.replicate 27 0) ∧ ¬ CoreBaseHom (fun _ => List.replicate 27 0) := by
  have z : fe (sub (List.replicate 27 (0 : W)) 18 9) = 0 := by
    rw [fe, show lv (sub (List.replicate 27 (0 : W)) 18 9) = 0 by decide +kernel]; simp
  have one : (1 : ℕ) < C.n := by decide +kernel
  have s (r : List W) : sc (sub (scalarOne ++ r) 0 9) ≠ 0 := by rw [sc, scalarOne_val]; simp
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have a : sub (scalarOne ++ (gx ++ gy ++ scalarOne)) 9 9 = sub (scalarOne ++ gx ++ gy) 9 9 := by decide +kernel
    have b : sub (scalarOne ++ (gx ++ gy ++ scalarOne)) 18 9 = sub (scalarOne ++ gx ++ gy) 18 9 := by decide +kernel
    have c : sub (scalarOne ++ (gx ++ gy ++ scalarOne)) 27 9 = scalarOne := by decide +kernel
    have d : fe scalarOne = 1 := by rw [fe, show lv scalarOne = 1 by decide +kernel]; simp
    obtain ⟨-, -, -, x, y, -, hz, -⟩ := h (scalarOne ++ (gx ++ gy ++ scalarOne)) C.G (by rw [scalarOne_val]; exact one) (s _) (a ▸ one_G_aff.1) (b ▸ one_G_aff.2.1) (by rw [c]; exact ⟨by simp only [Below, bound, scalarOne, List.replicate]; decide +kernel, by decide +kernel⟩)
      (by rw [a, b, c, d]; exact ⟨_, _, one_G_aff.2.2, one_ne_zero, by simp, by simp⟩)
    exact hz z
  · obtain ⟨-, -, -, x, y, -, hz, -⟩ := h (scalarOne ++ []) (by rw [scalarOne_val]; exact one) (s _)
    exact hz z

end NistP.Small.Routine.P521
