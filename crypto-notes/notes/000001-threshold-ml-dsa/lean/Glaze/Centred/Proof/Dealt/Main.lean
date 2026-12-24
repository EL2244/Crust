import Glaze.Centred.Proof.Dealt.Join
import Glaze.Centred.Proof.Dealt.Seeds
import Glaze.Centred.Proof.Names.Top
import Glaze.Centred.Proof.Check.Listing
import Glaze.Centred.Game.Fixed.Series
import Glaze.Centred.Game.Heavy.Main
import Glaze.Centred.Game.Whole.Main
/-! # The centred row under a dealt key: the theorems -/
namespace Glaze.Game.Dealt.Main

theorem seeds : Seeds := Dealt.seeds
theorem overCoins : OverCoins := overCoins_of seeds Named.names Fixed.Main.sampled Whole.printed Whole.unforgeable
theorem onMessages : OnMessages := onMessages_of OnEngine.Main.wireToIdealCoins overCoins
theorem closed : Closed := closed_of onMessages Centred.listSound Heavy.specifies Fixed.Main.codeMeets
theorem inNumbers : InNumbers :=
  inNumbers_of onMessages Centred.listSound Heavy.specifies Fixed.Main.codeMeets OnEngine.Main.smallTerms OnEngine.Main.wireSmallTerms

end Glaze.Game.Dealt.Main
