import NistP.Routines.Ifma384.TimesScripts
namespace NistP.Routines.Ifma384
open P384Ifma256 Sched OverScript

theorem odd_script : (script% "odd.script").proves params384.p params384.n a b Ifma384.lanesChain
    (planeFacts 1 0 0 ++ (planeFacts 1 1 5 ++ (planeFacts 1 2 10 ++ (planeFacts 1 3 15 ++
      [.pnz [(1, 0)], .pnz [(1, 1)], .pnz [(1, 2)], .pnz [(1, 3)]])))) tableClaims = true := by over_script

end NistP.Routines.Ifma384
