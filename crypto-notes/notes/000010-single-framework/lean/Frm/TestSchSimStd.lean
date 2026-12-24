import Frm.TestStd
/-! Test that the simulator for standard programs gives the answers of the ideal execution. -/
namespace Frm.Test
open Skel Skel.Prog Skel.Dist Comp Comp.Tests Frm.Std

/-- Slot a reads the key and record a + 1, has a set unless this record names five parties, and opens two values. -/
def drawn : Prg Nat Nat Nat Nat Nat Nat Nat Nat where
  once := true
  G a := [0, a + 1]
  W _ p := if p.getLast? = some 5 then none else some [3, 4, 9]
  next a p m vs := match vs with
    | [] => .ask m fun y => .ret (some fun v => v 0 + y + p.sum)
    | [x] => .ret (some fun v => v (a + 1) + x + m)
    | _ => .ret none
  o0 := 0

/-- Over the algorithm as an oracle the simulator answers as the ideal execution on the standard source does. -/
theorem simStd_run :
    let l : List ((SH Nat Nat Nat ⊕ EA Nat Nat Nat ⊕ SA Nat ⊕ Nat) × Option (SB Nat Nat ⊕ EC Nat Nat Nat Nat ⊕ (Nat ⊕ Bool) ⊕ Nat)) :=
      [adv (.inr (.inl .pub)) (.inr (.inl (.inl 6))), adv (.inl (.hold 3 0)) (.inl (.pub none)), adv (.inr (.inl (.give 3))) (.inr (.inl (.inr true))),
       adv (.inr (.inl (.give 9))) (.inr (.inl (.inr true))), hon (.key 3) (.key (some 6)), adv (.inr (.inl (.hand 1 4))) (.inr (.inl (.inr false))),
       adv (.inr (.inl (.new 2 [3]))) (.inr (.inl (.inr false))), adv (.inr (.inl (.new 1 [3, 4, 9]))) (.inr (.inl (.inr true))),
       adv (.inr (.inl (.new 1 [5]))) (.inr (.inl (.inr false))), adv (.inl (.hold 4 2)) (.inl (.pub none)),
       adv (.inr (.inl (.hand 1 5))) (.inr (.inl (.inr false))), adv (.inr (.inl (.hand 1 4))) (.inr (.inl (.inr true))),
       adv (.inr (.inl (.hand 1 9))) (.inr (.inl (.inr true))), hon (.approve (3, 8, none)) .unit, hon (.approve (4, 8, none)) .unit,
       hon (.approve (3, 6, none)) .unit, adv (.inl .appr) (.inl (.appr [(3, 6, none), (4, 8, none), (3, 8, none)])),
       adv (.inl (.hold 4 2)) (.inl (.pub (some 3))), adv (.inl (.hold 9 0)) (.inl (.pub (some 6))), adv (.inl (.hold 9 2)) (.inl (.pub (some 3))),
       adv (.inl (.hold 3 0)) (.inl (.pub (some 6))), adv (.inl (.bind 1 8)) (.inl (.bit false)), adv (.inr (.inl (.hand 1 3))) (.inr (.inl (.inr true))),
       adv (.inl (.hold 3 2)) (.inl (.pub (some 3))), adv (.inl (.bind 1 6)) (.inl (.bit false)), adv (.inl (.opn 1 8)) (.inl (.val none)),
       adv (.inl (.bind 1 8)) (.inl (.bit true)), adv (.inl (.bind 1 8)) (.inl (.bit false)), adv (.inl (.opn 1 6)) (.inl (.val (some 21))),
       adv (.inl (.opn 1 6)) (.inl (.val (some 44))), adv (.inl (.opn 1 8)) (.inl (.val none)), adv (.inl (.opn 1 8)) (.inl (.val none)),
       adv (.inr (.inl (.new 0 [1, 2, 3, 4, 9]))) (.inr (.inl (.inr true))), adv (.inr (.inl (.hand 0 3))) (.inr (.inl (.inr true))),
       adv (.inl (.hold 3 1)) (.inl (.pub (some 5))), adv (.inl (.bind 0 8)) (.inl (.bit false)), adv (.inr (.inr 1)) (.inr (.inr 7))]
    Says (ideal drawn pol 0 [7] (stdSrc alg.gen alg.pub (fun k => .pure (k + 10)) List.length 2)) l ∧
      Says ((simStd drawn pol List.length some 2 fun _ p m o => .ask m fun y => .ret [o.1 + y + p.sum, 2 * o.1 + 10 + y + p.sum + m]).on
        (alg.res pol true [7])) l := by
  constructor <;> steps [ideal, exec, oracle, read1, Cache.keep, Cache.val, pubs, ESt.Ready, Prg.name, HP.prog, drawn, stdSrc, Simu.on, simStd, simE,
    simS, replay, liftH, getPub, pubsOf, Alg.res, alg, pol, lazy, look, E_one, Pol.Signed, Pol.Gate, Approved, and_or_left, or_and_right, exists_or]

end Frm.Test
