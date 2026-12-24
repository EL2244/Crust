import Ml87.Glaze.Centred.Proof.Dealt.Join
import Ml87.Glaze.Centred.Proof.Dealt.Seeds
import Ml87.Glaze.Centred.Proof.Names.Top
import Ml87.Glaze.Centred.Proof.Check.Listing
import Ml87.Glaze.Centred.Game.Fixed.Series
import Ml87.Glaze.Centred.Game.Heavy.Main
import Ml87.Glaze.Centred.Game.Whole.Main
-- A copy of `Glaze.Centred.Proof.Dealt.Main` at the constants of ML-DSA-87.
/-! # The centred row under a dealt key: the theorems -/
namespace Glaze.Game.Dealt.Main

theorem seeds : Seeds := Dealt.seeds
theorem overCoins : OverCoins := overCoins_of seeds Named.names Fixed.Main.sampled Whole.printed Whole.unforgeable
theorem onMessages : OnMessages := onMessages_of OnEngine.Main.wireToIdealCoins overCoins
theorem closed : Closed := closed_of onMessages Centred.listSound Heavy.specifies Fixed.Main.codeMeets
theorem inNumbers : InNumbers :=
  inNumbers_of onMessages Centred.listSound Heavy.specifies Fixed.Main.codeMeets OnEngine.Main.smallTerms OnEngine.Main.wireSmallTerms

end Glaze.Game.Dealt.Main
