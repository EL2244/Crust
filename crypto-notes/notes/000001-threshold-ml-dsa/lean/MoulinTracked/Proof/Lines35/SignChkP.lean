import MoulinTracked.Proof.Lines35.SignData

namespace MoulinTracked.Proof.Lines35.Sign

set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

theorem par_ok : ParOK 52 tlT muT muF q1T q0T (clT.getD · 0) (z0T.getD · 0) where
  tl0 := by decide +kernel
  step := by decide +kernel
  muT := by decide +kernel
  muF := by decide +kernel
  sq1 := by decide +kernel
  sq0 := by decide +kernel
  closed := by decide +kernel
  z0 := by decide +kernel
  zs := by decide +kernel

end MoulinTracked.Proof.Lines35.Sign
