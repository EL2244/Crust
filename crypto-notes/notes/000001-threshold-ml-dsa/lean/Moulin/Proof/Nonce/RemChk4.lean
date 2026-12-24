import Moulin.Proof.Nonce.RemData

namespace Moulin.Proof.Nonce.Hrem
set_option maxRecDepth 100000

theorem okR4 : okR 40 10 = true := by decide +kernel

end Moulin.Proof.Nonce.Hrem
