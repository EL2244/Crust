import Moulin.Proof.Nonce.RemData

namespace Moulin.Proof.Nonce.Hrem
set_option maxRecDepth 100000

theorem okR3 : okR 30 10 = true := by decide +kernel

end Moulin.Proof.Nonce.Hrem
