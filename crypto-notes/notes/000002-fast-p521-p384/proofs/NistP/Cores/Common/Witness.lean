import NistP.Cert.Shell.P384.Defs
import NistP.Cert.Shell.P521.Defs
/-!
# The conditions on the inputs of [k]P and [k]G can be met, and the specifications refuse a wrong function
-/
open Isa

namespace NistP.Shell.P384
/-- The scalar 1. -/
def scalarOne : List W := 1 :: List.replicate 5 0

/-- The scalar 1 and `G` meet the conditions on the inputs. -/
theorem one_G_aff : Aff (sub (scalarOne ++ gx ++ gy) 6 6) (sub (scalarOne ++ gx ++ gy) 12 6) C.G := by
  have a : sub (scalarOne ++ gx ++ gy) 6 6 = gx := by decide +kernel
  have b : sub (scalarOne ++ gx ++ gy) 12 6 = gy := by decide +kernel
  have c : lv gx = C.gx := by decide +kernel
  have d : lv gy = C.gy := by decide +kernel
  rw [a, b]
  refine ⟨?_, ?_, ?_⟩
  · show lv gx < C.p; decide +kernel
  · show lv gy < C.p; decide +kernel
  · rw [fe, fe, c, d]; exact C.G_isAff

theorem scalarOne_val (r : List W) : wv (sub (scalarOne ++ r) 0 6) = 1 := by
  simp [scalarOne, sub, seg, wv, val, List.replicate, List.range, List.range.loop]

/-- STATUS: P-384: a function that writes zeros meets neither the specification of `[k]P` nor that of `[k]G`; it
fails at `k = 1`, `P = G`. -/
theorem zeros_refused : ¬ CoreMulJac (fun _ => List.replicate 18 0) ∧ ¬ CoreBaseJac (fun _ => List.replicate 18 0) := by
  have z : fe (sub (List.replicate 18 (0 : W)) 12 6) = 0 := by
    rw [fe, show lv (sub (List.replicate 18 (0 : W)) 12 6) = 0 by decide +kernel]; simp
  have one : (1 : ℕ) < C.n := by decide +kernel
  have s (r : List W) : sc (sub (scalarOne ++ r) 0 6) ≠ 0 := by rw [sc, scalarOne_val]; simp
  constructor
  · intro h
    obtain ⟨-, -, -, x, y, -, hz, -⟩ := h (scalarOne ++ gx ++ gy) C.G (by rw [List.append_assoc, scalarOne_val]; exact one) (by rw [List.append_assoc]; exact s _) one_G_aff
    exact hz z
  · intro h
    obtain ⟨-, -, -, x, y, -, hz, -⟩ := h (scalarOne ++ []) (by rw [scalarOne_val]; exact one) (s _)
    exact hz z

end NistP.Shell.P384

namespace NistP.Shell.P521
/-- The scalar 1. -/
def scalarOne : List W := 1 :: List.replicate 8 0

/-- The scalar 1 and `G` meet the conditions on the inputs. -/
theorem one_G_aff : Aff (sub (scalarOne ++ gx ++ gy) 9 9) (sub (scalarOne ++ gx ++ gy) 18 9) C.G := by
  have a : sub (scalarOne ++ gx ++ gy) 9 9 = gx := by decide +kernel
  have b : sub (scalarOne ++ gx ++ gy) 18 9 = gy := by decide +kernel
  have c : lv gx = C.gx := by decide +kernel
  have d : lv gy = C.gy := by decide +kernel
  rw [a, b]
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨by simp only [Below, bound, gx]; decide +kernel, by decide +kernel⟩
  · refine ⟨by simp only [Below, bound, gy]; decide +kernel, by decide +kernel⟩
  · rw [fe, fe, c, d]; exact C.G_isAff

theorem scalarOne_val (r : List W) : wv (sub (scalarOne ++ r) 0 9) = 1 := by
  simp [scalarOne, sub, seg, wv, val, List.replicate, List.range, List.range.loop]

/-- STATUS: P-521: a function that writes zeros meets neither the specification of `[k]P` nor that of `[k]G`; it
fails at `k = 1`, `P = G`. -/
theorem zeros_refused : ¬ CoreMulJac (fun _ => List.replicate 27 0) ∧ ¬ CoreBaseJac (fun _ => List.replicate 27 0) := by
  have z : fe (sub (List.replicate 27 (0 : W)) 18 9) = 0 := by
    rw [fe, show lv (sub (List.replicate 27 (0 : W)) 18 9) = 0 by decide +kernel]; simp
  have one : (1 : ℕ) < C.n := by decide +kernel
  have s (r : List W) : sc (sub (scalarOne ++ r) 0 9) ≠ 0 := by rw [sc, scalarOne_val]; simp
  constructor
  · intro h
    obtain ⟨-, -, -, x, y, -, hz, -⟩ := h (scalarOne ++ gx ++ gy) C.G (by rw [List.append_assoc, scalarOne_val]; exact one) (by rw [List.append_assoc]; exact s _) one_G_aff
    exact hz z
  · intro h
    obtain ⟨-, -, -, x, y, -, hz, -⟩ := h (scalarOne ++ []) (by rw [scalarOne_val]; exact one) (s _)
    exact hz z

end NistP.Shell.P521
