import Model.SK.Given
import Model.SB.Main
import Model.SR.Main
namespace E2E.RO
open Skel E2E E2E.Fig

/-- The simulator of Model/SR/SimR.lean. -/
noncomputable def simP (K : Kem1) : SimR K := fun cd U cap np nk cm named _ A => SR.simR K cd U cap np nk cm named A
theorem sealed62 (K : Kem1) : Final K (simP K) (SR.simS K) a1025 (2 ^ 62) (27 / 20) (1 / 2 ^ 131) :=
  given (hopDraw K) (hopBox K) (SR.hopRef K) (SR.hopRefS K) holds1025 tier62

end E2E.RO
