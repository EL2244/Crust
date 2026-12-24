import Refine.MoulinMajorityFull.Proof.CodeMath
import Refine.MoulinMajorityFull.Proof.PointsRead
import Refine.MoulinMajorityFull.Proof.StreamKept
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Finset Classical
variable {K : Type} [_root_.Field K] [DecidableEq K]

theorem atZero_open (seats : List ℕ) (f : ℕ) (hf : f + 1 ≤ seats.length) (hnd : (numL seats : List K).Nodup)
    {rows : List K} {n : ℕ} (hr : rows.length = n * seats.length) :
    (FitL.atZero seats f : FitL K).open rows = if ∀ g < n, FitsL (numL seats) (colL rows n g) f then
      some ((List.range n).map fun g => weighL (lagrL ((numL seats).take (f + 1)) 0) ((colL rows n g).take (f + 1)))
    else none := by
  have hF : FitShape (FitL.atZero seats f : FitL K) (numL seats) f := fitShape_new seats f _ hf
  have hr' : rows.length = n * (numL seats : List K).length := by rw [numL_length]; exact hr
  rw [open_eq]
  by_cases h : ∀ g < n, FitsL (numL seats) (colL rows n g) f
  · rw [if_pos ((read_none hF hnd hr').2 h), if_pos h, read_atZero_fst seats f hf hr]
  · rw [if_neg (fun e => h ((read_none hF hnd hr').1 e)), if_neg h]

theorem coefficients_open (seats : List ℕ) (f : ℕ) (hf : f + 1 ≤ seats.length) (hnd : (numL seats : List K).Nodup)
    {rows : List K} {n : ℕ} (hr : rows.length = n * seats.length) :
    (FitL.coefficients seats f : FitL K).open rows = if ∀ g < n, FitsL (numL seats) (colL rows n g) f then
      some ((List.range n).flatMap fun g => (List.range (f + 1)).map fun r =>
        weighL ((coefL ((numL seats : List K).take (f + 1)) f).getD r []) ((colL rows n g).take (f + 1)))
    else none := by
  have hF : FitShape (FitL.coefficients seats f : FitL K) (numL seats) f := fitShape_new seats f _ hf
  have hr' : rows.length = n * (numL seats : List K).length := by rw [numL_length]; exact hr
  rw [open_eq]
  by_cases h : ∀ g < n, FitsL (numL seats) (colL rows n g) f
  · rw [if_pos ((read_none hF hnd hr').2 h), if_pos h, read_coefficients_fst seats f hf hr]
  · rw [if_neg (fun e => h ((read_none hF hnd hr').1 e)), if_neg h]
end Refine.MoulinMajorityFull.Packed
