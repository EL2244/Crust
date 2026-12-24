import Glaze.Lasting.Copies.Coins.Proof.Game
/-! # Glaze on a lasting engine key, copies that share a log, on ideal coins: the theorems -/
namespace Glaze.Lasting.Copies.Coins.Main

/-- At one party the games are those of the file on one log. -/
theorem same : SameClaim := sameClaim
/-- On tapes a plain step reads of the value of an entry only the count. -/
theorem tape : TapeClaim := tapeClaim
/-- All honest parties at once, on equal tables. -/
theorem many : ManyClaim := manyClaim
/-- Each event on the views has one chance on tables and on tapes. -/
theorem coins : CoinsClaim := coinsClaim
/-- A forgery has no more chance with copies than in the plain game. -/
theorem win : WinClaim := winClaim

end Glaze.Lasting.Copies.Coins.Main
