import Sylvanite.Spec.Lemmas.Math.Oracle.Basic
import Sylvanite.Spec.Math.Protocol.Honest
import Sylvanite.Spec.Math.Live.RateDefs
/-! `retry` is `retryN` without the count. -/
open Matrix ENNReal
namespace Sylvanite.Suite
open Params Privacy
open _root_.Sylvanite.Comp hiding pure bind
open PMF (mem_support_bind_iff mem_support_map_iff support_pure)
theorem retry_eq_retryN {Q R α} (c : Comp Q R (Option α)) (m : ℕ) :
    retry c m = Prod.snd <$> retryN c m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [retry, retryN, _root_.map_bind]
    congr 1; funext o
    cases o
    · simp [ih]
    · rfl

end Sylvanite.Suite
