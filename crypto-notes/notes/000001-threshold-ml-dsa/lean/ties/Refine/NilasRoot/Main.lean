import Refine.NilasRoot.Proof.Approver
import Refine.NilasRoot.Proof.X509
import Refine.NilasRoot.Proof.Stock.Top
import Refine.NilasRoot.Proof.Stock.Solvers
import Refine.NilasRoot.Proof.Game.Quantum
import Refine.NilasRoot.Proof.StockRoot
import Refine.NilasRoot.Proof.KeyApart
import Nilas.Main
import ShortLived.Main
/-! # The tops of the tie of nilas-root -/
namespace Refine.NilasRoot

theorem refines : Claim := claim writes kinds
theorem carried : Code.Carried := Code.carried_of refines Refine.Nilas.claim
theorem secure : Code.Secure := Code.secure_of carried _root_.Nilas.bound ShortLived.rowsFit
theorem joinCosts : Code.JoinCosts := Code.joinCosts
theorem secureAtRows : Code.SecureAtRows := Code.secureAtRows_of secure
theorem secureRules : Code.SecureRules := Code.secureRules_of carried _root_.Nilas.boundRules ShortLived.rowsFit
theorem stockRoot : Code.StockRoot := Code.stockRoot_of secureRules joinCosts
theorem stockRootSize : Code.StockRootSize := Code.stockRootSize
theorem coinsUnseen : Code.CoinsUnseen := Code.coinsUnseen
theorem secureStock : Code.SecureStock := Code.secureStock_of carried secureAtRows
theorem secureAtRowsQuantum : Code.SecureAtRowsQuantum := Code.secureAtRowsQuantum_of secureRules
theorem secureStockQuantum : Code.SecureStockQuantum := Code.secureStockQuantum_of secureAtRowsQuantum
theorem solvers : Code.Solvers := Code.solvers
theorem staysQuantum : Code.StaysQuantum := Code.staysQuantum
theorem keyApart : Code.KeyApart := Code.keyApart

end Refine.NilasRoot
