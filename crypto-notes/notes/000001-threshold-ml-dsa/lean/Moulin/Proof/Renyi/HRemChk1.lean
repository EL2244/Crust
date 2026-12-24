import Moulin.Proof.Renyi.HRemData

namespace Moulin.Proof.Renyi.H.Hrem
set_option maxRecDepth 100000

theorem okR1 : okR 10 10 = true := by decide +kernel

end Moulin.Proof.Renyi.H.Hrem
