import NistP.Models.Vartime.P521AdxTables
import NistP.Models.Link.Kernel
/-! # P-521, ADX design, variable time: the sum with one point and its table of 32 -/
namespace NistP.Models.Vartime.P521Adx
open NistP.Link NistP.Vartime

for_replay thirtyTwo_ok

theorem table_check : tableCheck.replay centres entries = true := by link_replay

variable {P₀ P₁ : P521.Point} {p : P521.F × P521.F} {steps : List PosStep} {ks : List ℤ}

/-- STATUS: P-521, ADX design, variable time, one point: with the stored tables, the model gives
`Z = 0` or Jacobian coordinates of the sum, for every list of steps that passes the check.
The values are those of one of three orders; the other orders scale them. -/
theorem sumOne_correct (h : IsAff P₀ p.1 p.2) (hs : checkSteps [32, 0, 128, 64] ks steps) :
    let r := sumOne p steps
    SumResult 260 P₀ P₁ steps r.1 r.2.1 r.2.2 := by
  refine coreSum_correct (fun _ t i hi => ?_) hs
  match t, hi with
  | 0, hi => exact (thirtyTwo_ok.replay table_check rfl rfl h).2 i hi
  | 1, hi => simp at hi
  | 2, hi => exact constant_g hi
  | 3, hi => exact constant_h hi
  | _ + 4, hi => simp at hi

end NistP.Models.Vartime.P521Adx
