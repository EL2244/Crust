import DealtWrap.Protocol.Proof.Top
import DealtWrap.Protocol.Proof.Lock
import DealtWrap.Protocol.Proof.First
import DealtWrap.Protocol.Proof.Ready
import DealtWrap.Protocol.Proof.Read
import DealtWrap.Protocol.Proof.DealerSet
import DealtWrap.Protocol.Proof.DealerStore
import DealtWrap.Protocol.Proof.LoadCheck
/-! # All calls -/
namespace DealtWrap.Protocol

theorem answers_all (S : Setting) (x : Call S) : Answers x := by
  cases x with
  | oracle z => exact answers_oracle reads_hold z
  | set => exact answers_set _ _ _ _
  | store => exact answers_store _ _
  | point => exact answers_point _ _
  | check => exact answers_check _ _ _
  | ready => exact answers_ready reads_hold _ _ _
  | first => exact answers_first reads_hold _ _
  | second => exact answers_second reads_hold _ _ _ _ _
  | third => exact answers_third reads_hold _ _ _ _
theorem reduces : Reduces := reduces_of answers_all
end DealtWrap.Protocol
