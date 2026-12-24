import Common.Hops.Proof.Eval
import Rime.Counted.Proof.Library.Field.Base
import Rime.Counted.Proof.Library.Stream.LazyBase
import Rime.Counted.Proof.Library.Stream.Zip
import Rime.Proof.Lemmas.Gaussian.HintRing
import Rime.Proof.Lemmas.Hints.Meas
noncomputable section
set_option linter.unusedVariables false
set_option synthInstance.checkSynthOrder false
namespace Rime.Counted.Library.Tables.Ans
open Cost.Val Cost.Circuit Cost.Circuit.Ab Cost.Circuit.Lazy
variable {b c c' : _root_.Cost.Code} {i k m n p p' r s s' w w' z : ℕ} {f f' q q' h h' e e' : ℕ → ℕ}
  {d : Need} {low : Bool}

def lev : Need → ℕ → ℕ | .none, _ => 0 | .all, w => w + 1 | .part n .., w => max 1 (min n (w + 1))
def skip (m : ℕ) : ℕ := if m ≤ 1 then 0 else m
theorem cut_lev (d : Need) (w : ℕ) : d.cut (w + 1) ≤ lev d w := by cases d <;> simp only [lev, Need.cut] <;> omega
theorem lev_mono (d : Need) (e : w ≤ w') : lev d w ≤ lev d w' := by cases d <;> simp only [lev] <;> omega
theorem lev_up (d : Need) (w : ℕ) : lev (up d) w ≤ lev d w := by cases d <;> simp only [lev, up] <;> omega
theorem lev_low (m w : ℕ) : lev (.low m) w ≤ skip m := by unfold Need.low skip; split_ifs <;> simp only [lev] <;> omega
theorem lev_lowIf (c m w : ℕ) : lev (lowIf c m) w ≤ if c ≤ 1 then 0 else skip m := by
  unfold lowIf; split_ifs; exacts [le_rfl, lev_low ..]
theorem gate_lev (e : lev d w ≤ n) (x : ℕ) : d.gate x ≤ if n = 0 then 0 else x := by
  cases d <;> simp only [lev, Need.gate] at * <;> split_ifs <;> omega

end Rime.Counted.Library.Tables.Ans
