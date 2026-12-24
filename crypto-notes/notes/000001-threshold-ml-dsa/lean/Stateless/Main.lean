import Stateless.Proof.Cover
import Stateless.Proof.Signs.Pass
import Stateless.Proof.Core
import Stateless.Proof.Hides
import Stateless.Proof.Widens
import Stateless.Proof.Listed.Top
import Stateless.Proof.Listed.Asks
import Stateless.Proof.Sessions.Top
import Stateless.Proof.Widened
import Stateless.Proof.Cap
import Stateless.Proof.Completes
import Stateless.Proof.CanComplete
/-! # The stateless four-party form: the theorems -/
namespace Stateless

theorem coversNonce' : CoversNonce := coversNonce
theorem coversW' : CoversW := coversW
theorem stockPass' : StockPass := stockPass
theorem meetsCore' : MeetsCore := meetsCore
theorem hides' : Hides := hides
theorem widens' : Widens := widens
theorem listedUnique' : Listed.Unique := Listed.unique_of hides meetsCore
theorem listedAsks' : Listed.Asks := Listed.asks
theorem showsListed' : Sessions.ShowsListed := Sessions.showsListed
theorem sessionsUnique' : Sessions.Unique := Sessions.unique_of_listed listedUnique'
theorem sessionsUnique65' : Sessions.Unique65 := Sessions.unique65_of sessionsUnique'
theorem sessionsUniqueTail' : Sessions.UniqueTail := Sessions.uniqueTail_of sessionsUnique'
theorem sessionsUniqueAll' : Sessions.UniqueAll := Sessions.uniqueAll_of sessionsUnique'
theorem sessionsUniqueTail65' : Sessions.UniqueTail65 := Sessions.uniqueTail65_of sessionsUniqueTail'
theorem sessionsUniqueAll65' : Sessions.UniqueAll65 := Sessions.uniqueAll65_of sessionsUniqueAll'
theorem oneSignature' : Sessions.OneSignature := Sessions.oneSignature
theorem completes' : Sessions.Completes := Sessions.completes
theorem takesTrue' : Sessions.TakesTrue := Sessions.takesTrue
theorem canComplete' : Sessions.CanComplete := Sessions.canComplete
end Stateless
