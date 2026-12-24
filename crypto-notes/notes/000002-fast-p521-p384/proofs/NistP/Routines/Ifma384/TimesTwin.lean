import NistP.Routines.Ifma384.TimesScripts
namespace NistP.Routines.Ifma384
open P384Ifma256 Sched OverScript

theorem twin_script : (script% "twin.script").proves params384.p params384.n a b lineChain (lineGiven twin) (lineClaims twin 3) = true := by over_script

end NistP.Routines.Ifma384
