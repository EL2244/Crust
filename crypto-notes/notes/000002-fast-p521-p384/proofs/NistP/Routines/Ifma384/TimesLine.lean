import NistP.Routines.Ifma384.TimesScripts
namespace NistP.Routines.Ifma384
open P384Ifma256 Sched OverScript

theorem line_script : (script% "line.script").proves params384.p params384.n a b lineChain (lineGiven times384) (lineClaims times384 0) = true := by over_script

end NistP.Routines.Ifma384
