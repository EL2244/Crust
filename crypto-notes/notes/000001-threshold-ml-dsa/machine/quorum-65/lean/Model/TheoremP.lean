import Model.SK.Given
import Model.SK.Early
import Model.SB.Main
import Model.SR.Main
namespace E2E.RO
open Skel E2E E2E.Fig

/-- The simulator of Model/SR/SimR.lean. -/
noncomputable def simP (K : Kem1) : SimR K := fun cd U cap np nk cm named _ A => SR.simR K cd U cap np nk cm named A
theorem hops2 (K : Kem1) : Hops2 K (simP K) (SR.simS K) := ⟨hopDraw K, hopBox K, hopEarly K, SR.hopNoCut K, SR.hopRef K, SR.hopRefS K⟩
theorem sealed62 (K : Kem1) : Final K (simP K) (SR.simS K) a1025 (2 ^ 62) (153 / 100) (1 / 2 ^ 195) :=
  given (hops2 K) holds1025 tier62

end E2E.RO
