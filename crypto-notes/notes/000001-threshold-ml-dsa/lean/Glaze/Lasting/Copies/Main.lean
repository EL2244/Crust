import Glaze.Lasting.Copies.Proof.Claims
import Glaze.Lasting.Copies.Proof.Marks
import Glaze.Lasting.Copies.Proof.Fresh
/-! # Glaze on a lasting engine key, copies that share a log: the theorems -/
namespace Glaze.Lasting.Copies.Main

/-- The calls under one count form one chain. -/
theorem chain : ChainClaim := chainClaim
/-- An act on digits marks before it shows, and no later read or write of marks passes with a marked signer. -/
theorem marks : MarksClaim := marksClaim
/-- A play with copies is a play of the plain game under the reduction. -/
theorem order : OrderClaim := orderClaim
/-- The plain game reads a new cell of the table of coins in each step. -/
theorem fresh : FreshClaim := freshClaim

end Glaze.Lasting.Copies.Main
