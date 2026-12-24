import Gyre.Standard.Proof.Bridge
/-! # Gyre down to FIPS 204 as written: the theorems -/
namespace Gyre.Standard.Main
open Common Gyre.Reshare Finset

theorem short : Short := fun p X b 𝒜 NG N qG a n pre S h hL hb => by
  have asks g := Online.asksOnce' _ b.tries N _ ((Reshare.Main.realizes p X.out (Fips204.matrixOf X.G b) _ NG N qG a (bounded h)).2 g)
  refine ⟨(onBytes hb _ _ NG N 𝒜).trans ((Reshare.Main.unforgeable p _ _ _ NG N qG a b.tries (bounded h) hL).trans ?_),
    fun g => (toStandard hb pre S n N false _ (asks g)).2⟩
  exact add_le_add_left (add_le_add_left (sum_le_sum fun g _ => add_le_add_left (toStandard hb pre S n N false _ (asks g)).1 _) _) _
theorem wide : Wide := fun p X b 𝒜 NG N qG a n pre S h hL hb => by
  have asks g := Band.asksOnce' _ b.tries N _ ((Band.Reshare.Main.realizes p X.out (Fips204.matrixOf X.G b) _ NG N qG a (bounded h)).2 g)
  refine ⟨(onBytes hb _ _ NG N 𝒜).trans ((Band.Reshare.Main.unforgeable p _ _ _ NG N qG a b.tries (bounded h) hL).trans ?_),
    fun g => (toStandard hb pre S n N false _ (asks g)).2⟩
  exact add_le_add_left (add_le_add_left (sum_le_sum fun g _ => (toStandard hb pre S n N false _ (asks g)).1) _) _
theorem shortStrong : ShortStrong := fun p X b 𝒜 NG N qG a n pre S h hL hb => by
  have asks g := Online.asksOnce' _ b.tries N _ (Online.Released.reduces _ _ N _
    ((Reshare.Main.strongRealizes p X.out (Fips204.matrixOf X.G b) _ NG N qG a (bounded h)).2 g)).2
  refine ⟨(onBytes hb _ _ NG N 𝒜).trans ((Reshare.Main.strongUnforgeable p _ _ _ NG N qG a b.tries (bounded h) hL).trans ?_),
    fun g => (toStandard hb pre S n N true _ (asks g)).2⟩
  exact add_le_add_left (add_le_add_left (sum_le_sum fun g _ => add_le_add_left (toStandard hb pre S n N true _ (asks g)).1 _) _) _
theorem wideStrong : WideStrong := fun p X b 𝒜 NG N qG a n pre S h hL hb => by
  have asks g := BandStrong.asks p X.out (Fips204.matrixOf X.G b) (decoded 𝒜) g N b.tries
  refine ⟨(onBytes hb _ _ NG N 𝒜).trans ((BandStrong.unforgeable p _ _ _ NG N qG a b.tries (bounded h) hL).trans ?_),
    fun g => (toStandard hb pre S n N true _ (asks g)).2⟩
  exact add_le_add_left (add_le_add_left (sum_le_sum fun g _ => (toStandard hb pre S n N true _ (asks g)).1) _) _
theorem agrees : Agrees := bothWays
end Gyre.Standard.Main
