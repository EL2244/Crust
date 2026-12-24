import Frm.TestInv
import Frm.InvStd
/-! Tests of the simulators of the inversion class: each gives the answers of the system it stands for. -/
namespace Frm.Test
open Skel Skel.Prog Skel.Dist Comp Comp.Tests Frm.Inv

/-- Over the single-party game the simulator answers as the ideal execution on the source does: records, binding and opened values. -/
theorem simA_run :
    let l : List ((SH Nat Nat Nat ⊕ EA Nat Nat Nat ⊕ SA Nat ⊕ Nat) × Option (SB (Pub Nat Nat Nat) Nat ⊕ EC Nat (Pub Nat Nat Nat) Nat Nat ⊕ SC Nat Nat ⊕ Nat)) :=
      [adv (.inr (.inl .pub)) (.inr (.inl (.pk 105))), adv (.inl (.hold 3 0)) (.inl (.pub none)), adv (.inr (.inl (.give 3))) (.inr (.inl (.bit true))),
       adv (.inr (.inl (.give 9))) (.inr (.inl (.bit true))), hon (.key 3) (.key (some (.key 105))), adv (.inr (.inl (.hand 1 4))) (.inr (.inl (.bit false))),
       adv (.inr (.inl (.new 2 [3]))) (.inr (.inl (.bit false))), adv (.inr (.inl (.new 1 [3, 4, 9]))) (.inr (.inl (.sp 6))),
       adv (.inr (.inl (.new 1 [5]))) (.inr (.inl (.bit false))), adv (.inl (.hold 4 2)) (.inl (.pub none)),
       adv (.inr (.inl (.hand 1 5))) (.inr (.inl (.bit false))), adv (.inr (.inl (.hand 1 4))) (.inr (.inl (.bit true))),
       adv (.inr (.inl (.hand 1 9))) (.inr (.inl (.bit true))), hon (.approve (3, 8, none)) .unit, hon (.approve (4, 8, none)) .unit,
       hon (.approve (3, 6, none)) .unit, adv (.inl .appr) (.inl (.appr [(3, 6, none), (4, 8, none), (3, 8, none)])),
       adv (.inl (.hold 4 2)) (.inl (.pub (some (.slot [3, 4, 9] 6)))), adv (.inl (.bind 1 8)) (.inl (.bit false)),
       adv (.inl (.hold 9 0)) (.inl (.pub (some (.key 105)))), adv (.inl (.hold 9 2)) (.inl (.pub (some (.slot [3, 4, 9] 6)))),
       adv (.inl (.hold 3 0)) (.inl (.pub (some (.key 105)))), adv (.inl (.bind 1 8)) (.inl (.bit false)),
       adv (.inr (.inl (.hand 1 3))) (.inr (.inl (.bit true))), adv (.inl (.hold 3 2)) (.inl (.pub (some (.slot [3, 4, 9] 6)))),
       adv (.inl (.bind 1 6)) (.inl (.bit false)), adv (.inl (.bind 0 8)) (.inl (.bit false)), adv (.inl (.opn 1 8)) (.inl (.val none)),
       adv (.inl (.bind 1 8)) (.inl (.bit true)), adv (.inl (.bind 1 8)) (.inl (.bit false)), adv (.inl (.opn 1 6)) (.inl (.val (some 130))),
       adv (.inl (.opn 1 6)) (.inl (.val (some 166))), adv (.inl (.opn 1 8)) (.inl (.val none)), adv (.inr (.inr 1)) (.inr (.inr 7))]
    Says (ideal cls.prg pol 0 [7] (cls.src 2)) l ∧ Says ((simA pol 2).on (cls.single pol 2 [7])) l := by
  constructor <;> steps [ideal, exec, oracle, read1, Cache.keep, Cache.val, pubs, ESt.Ready, Prg.name, HP.prog, Cls.prg, Cls.src, ans, Simu.on, simA,
    Mir.Ready, Mir.serve, Cls.single, Cls.slots, Cls.go, cls, prodF, List.range, List.range.loop, setAt, pol, lazy, look, E_one, Pol.Signed, Pol.Gate,
    Approved, and_or_left, or_and_right, exists_or]

/-- The key is 5 and a slot holds 15. It opens plus key, input and H of the input plus 1, and the plain signer outputs 100 more. -/
def plainOne : Cls Nat Nat Unit Nat Nat Nat Nat Nat :=
  ⟨.pure 5, (· + 100), (· * 2), fun k => .pure ((), k + 10), (), 0, 0, (· + 1),
    fun _ _ m h vs => match vs with | [] => some fun k x => k + x + m + h | _ => none, 1, fun _ _ _ _ vs h => by match vs, h with | _ :: _, _ => rfl⟩
def signOne : Plain plainOne Nat := ⟨fun k m h => .pure (3 * k + 110 + m + h), fun y m h o => .pure [o + y + m + h - 220]⟩

/-- Over the plain algorithm the simulator answers as the single-party game does, with one run for each of the n slots. -/
theorem simB_run :
    let l : List ((SH Nat Nat Nat ⊕ GA Nat Nat Nat) × Option (SB (Pub Nat Nat Unit) Nat ⊕ GC Nat Nat Unit Nat Nat Nat)) :=
      [adv .pub (.pk 105), hon (.key 3) (.key none), adv (.give 3) .unit, hon (.key 3) (.key (some (.key 105))), adv (.presign 1) (.sp ()),
       stops (.run 1 8), hon (.approve (3, 8, none)) .unit, hon (.approve (4, 8, none)) .unit, adv .appr (.appr [(4, 8, none), (3, 8, none)]),
       stops (.run 2 8), adv (.run 1 8) (.vals [40]), stops (.run 1 8), adv (.run 0 8) (.vals [40]), stops (.run 1 8), adv (.hash 1) (.y 7)]
    Says (plainOne.single pol 2 [7]) l ∧ Says ((signOne.simB 2).on (signOne.alg.res pol true [7])) l := by
  constructor <;> steps [Simu.on, Plain.simB, Plain.alg, Alg.res, signOne, plainOne, Cls.single, Cls.slots, Cls.go, prodF, List.range, List.range.loop,
    setAt, pol, lazy, look, E_one, Pol.Signed, Pol.Gate, Approved]

/-- Calls on the source drawn at the outset get the same answers from the standard source. -/
theorem toStd_run :
    let l : List (((Nat × Nat) ⊕ SA Nat) × Option (Option (Pub Nat Nat Unit × Nat) ⊕ SC Nat Unit)) :=
      [adv .pub (.pk 105), hon (3, 0) none, adv (.give 3) (.bit true), hon (3, 0) (some (.key 105, 10)), adv (.hand 1 3) (.bit false),
       adv (.new 2 [3]) (.bit false), adv (.new 1 [3]) (.sp ()), adv (.new 1 [4]) (.bit false), adv (.hand 1 4) (.bit false),
       adv (.hand 1 3) (.bit true), hon (3, 2) (some (.slot [3] (), 15))]
    Says (plainOne.src 2) l ∧ Says ((toStd Nat Nat).on (plainOne.stdSrc (· / 2) 2)) l := by
  constructor <;> steps [Simu.on, toStd, Cls.stdSrc, Std.stdSrc, mkSlot, Cls.src, Cls.slots, ans, plainOne, prodF, List.range, List.range.loop, setAt]

/-- The standard form of the program opens the same values and stops at the depth of the class without a call of H. -/
theorem cls_std : let Γ := cls.std (Pt := Nat)
    Γ.next 1 [.key 105, .slot [3] 6] 8 [0] = cls.prg.next 1 [.key 105, .slot [3] 6] 8 [0] ∧ Γ.next 1 [.key 105, .slot [3] 6] 8 [0, 0] = .ret none ∧
      Γ.next 1 [.key 105, .slot [3] 6] 8 [0, 0, 0] = .ret none :=
  ⟨rfl, rfl, rfl⟩

end Frm.Test
