import DealtWrap.LowFirst.Proof.Top
import DealtWrap.LowFirst.Proof.First
import DealtWrap.LowFirst.Proof.Fourth
import DealtWrap.LowFirst.Proof.Ready
import DealtWrap.LowFirst.Proof.DealerStore
import DealtWrap.LowFirst.Proof.LoadCheck
/-! # All calls -/
namespace DealtWrap.LowFirst
open DealtWrap.Protocol

theorem answers_all (S : Setting) (x : Call S) : Answers x := by
  cases x with
  | oracle z => exact answers_oracle reads_hold z
  | set => exact answers_set _ _ _ _ _ _
  | store => exact answers_store _ _ _
  | point => exact answers_point _ _
  | check => exact answers_check _ _ _
  | ready => exact answers_ready reads_hold _ _ _
  | first => exact answers_first reads_hold _ _
  | second => exact answers_second reads_hold _ _ _ _ _
  | third => exact answers_third reads_hold _ _ _ _
  | thirdLow => exact answers_thirdLow _ _ _
  | fourth => exact answers_fourth reads_hold _ _ _ _
theorem reduces : Reduces := reduces_of answers_all
end DealtWrap.LowFirst
