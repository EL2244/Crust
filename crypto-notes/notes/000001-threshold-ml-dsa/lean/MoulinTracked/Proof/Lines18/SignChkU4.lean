import MoulinTracked.Proof.Lines18.SignData

namespace MoulinTracked.Proof.Lines18.Sign

set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

theorem u18_ok : chkU 18 4 tabZ o18 = true := by decide +kernel
theorem u19_ok : chkU 19 4 tabZ o19 = true := by decide +kernel
theorem u20_ok : chkU 20 4 tabZ o20 = true := by decide +kernel
theorem u21_ok : chkU 21 4 tabZ o21 = true := by decide +kernel
theorem u22_ok : chkU 22 4 tabZ o22 = true := by decide +kernel
theorem u23_ok : chkU 23 3 tabZ o23 = true := by decide +kernel
theorem u24_ok : chkU 24 3 tabZ o24 = true := by decide +kernel
theorem u25_ok : chkU 25 3 tabZ o25 = true := by decide +kernel
theorem u26_ok : chkU 26 3 tabZ o26 = true := by decide +kernel
theorem u27_ok : chkU 27 3 tabZ o27 = true := by decide +kernel
theorem u28_ok : chkU 28 3 tabZ o28 = true := by decide +kernel
theorem u29_ok : chkU 29 3 tabZ o29 = true := by decide +kernel
theorem u30_ok : chkU 30 3 tabZ o30 = true := by decide +kernel

end MoulinTracked.Proof.Lines18.Sign
