import Frm.TestStd
import Frm.PreAlg
/-! Tests of the simulators for programs on presignatures. -/
namespace Frm.Test
open Skel Skel.Prog Skel.Dist Comp Comp.Tests Frm.Pre

/-- Slot a reads the key and record a + 1, has a set unless the public data of this record end in the digit 5, and opens two values. -/
def presigned : Prg Nat Nat Nat Nat Nat Nat Nat Nat where
  once := true
  G a := [0, a + 1]
  W _ p := if p.getLastD 0 % 10 = 5 then none else some [3, 4, 9]
  next a p m vs := match vs with
    | [] => .ask m fun y => .ret (some fun v => v 0 + y + p.sum)
    | [x] => .ret (some fun v => v (a + 1) + x + m)
    | _ => .ret none
  o0 := 0

/-- Over the resource with presignatures the simulator answers as the ideal execution on the source of presignatures does. -/
theorem simPre_run :
    let l : List ((SH Nat Nat Nat ⊕ EA Nat Nat Nat ⊕ Std.SA Nat ⊕ Nat) × Option (SB Nat Nat ⊕ EC Nat Nat Nat Nat ⊕ SC Nat Nat ⊕ Nat)) :=
      [adv (.inr (.inl .pub)) (.inr (.inl (.pub 6))), adv (.inl (.hold 3 0)) (.inl (.pub none)), adv (.inr (.inl (.give 3))) (.inr (.inl (.bit true))),
       adv (.inr (.inl (.give 9))) (.inr (.inl (.bit true))), hon (.key 3) (.key (some 6)), adv (.inr (.inl (.hand 1 4))) (.inr (.inl (.bit false))),
       adv (.inr (.inl (.new 2 [3]))) (.inr (.inl (.part none))), adv (.inr (.inl (.new 1 [3, 4, 9]))) (.inr (.inl (.part (some 6)))),
       adv (.inr (.inl (.new 1 [5]))) (.inr (.inl (.part none))), adv (.inl (.hold 4 2)) (.inl (.pub none)),
       adv (.inr (.inl (.hand 1 5))) (.inr (.inl (.bit false))), adv (.inr (.inl (.hand 1 4))) (.inr (.inl (.bit true))),
       adv (.inr (.inl (.hand 1 9))) (.inr (.inl (.bit true))), hon (.approve (3, 8, none)) .unit, hon (.approve (4, 8, none)) .unit,
       hon (.approve (3, 6, none)) .unit, adv (.inl .appr) (.inl (.appr [(3, 6, none), (4, 8, none), (3, 8, none)])),
       adv (.inl (.hold 4 2)) (.inl (.pub (some 63))), adv (.inl (.hold 9 0)) (.inl (.pub (some 6))), adv (.inl (.hold 9 2)) (.inl (.pub (some 63))),
       adv (.inl (.hold 3 0)) (.inl (.pub (some 6))), adv (.inl (.bind 1 8)) (.inl (.bit false)), adv (.inr (.inl (.hand 1 3))) (.inr (.inl (.bit true))),
       adv (.inl (.hold 3 2)) (.inl (.pub (some 63))), adv (.inl (.bind 1 6)) (.inl (.bit false)), adv (.inl (.opn 1 8)) (.inl (.val none)),
       adv (.inl (.bind 1 8)) (.inl (.bit true)), adv (.inl (.bind 1 8)) (.inl (.bit false)), adv (.inl (.opn 1 6)) (.inl (.val (some 81))),
       adv (.inl (.opn 1 6)) (.inl (.val (some 195))), adv (.inl (.opn 1 8)) (.inl (.val none)), adv (.inl (.opn 1 8)) (.inl (.val none)),
       adv (.inr (.inl (.new 0 [1, 2, 3, 4, 9]))) (.inr (.inl (.part (some 5)))), adv (.inr (.inl (.hand 0 3))) (.inr (.inl (.bit true))),
       adv (.inl (.hold 3 1)) (.inl (.pub (some 55))), adv (.inl (.bind 0 8)) (.inl (.bit false)), adv (.inr (.inr 1)) (.inr (.inr 7))]
    Says (ideal presigned pol 0 [7] (preSrc two' (fun W p => W.length + 10 * p) 2)) l ∧
      Says ((simPre presigned pol (fun W p => W.length + 10 * p) 2 fun _ p m o => .ask m fun y =>
        .ret [o[0]! + y + p.sum, o[0]! + o[2]! + y + p.sum + m]).on (preRes two' pol [7])) l := by
  constructor <;> steps [ideal, exec, oracle, read1, Cache.keep, Cache.val, pubs, ESt.Ready, Prg.name, HP.prog, presigned, preSrc, Simu.on, simPre,
    simE, simS, replay, liftH, getPub, getAppr, preRes, two', pol, lazy, look, E_one, Pol.Signed, Pol.Gate, Approved, and_or_left, or_and_right,
    exists_or]

/-- A scheme whose presignatures have no public part is a plain algorithm, and calls of pre and fin are answered over it. -/
theorem algStep_run :
    let F : Two Nat Nat Unit Nat Nat Nat Nat :=
      { gen := .pure 5, pub := (· + 1), pre := fun k => .pure ((), k + 100), fin := fun k _ x m => .ask m fun y => .ret (k + 2 * x + m + y) }
    Says (Simu.on ⟨Unit, (), algStep⟩ (F.alg.res pol true [7]))
      [adv .pub (.pub 6), hon (.key 3) (.key none), adv (.give 3) .unit, hon (.key 3) (.key (some 6)), adv (.pre 1) (.part ()), stops (.fin 1 8),
       hon (.approve (3, 8, none)) .unit, hon (.approve (4, 8, none)) .unit, adv .appr (.appr [(4, 8, none), (3, 8, none)]),
       adv (.fin 1 8) (.out 230), adv (.hash 1) (.y 7)] := by
  steps [Simu.on, algStep, Two.alg, Alg.res, pol, lazy, look, E_one, Pol.Signed, Pol.Gate, Approved]

end Frm.Test
