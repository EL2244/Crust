import Frm.TestLive
import Frm.RunLiveTop
/-! Test of the relay on the resource for openings. -/
namespace Frm.Test
open Skel Skel.Prog Skel.Dist Comp Comp.Tests Frm.Ad Frm.Live

/-- Through the relay the resource for openings answers as verified openings do: the log shows no value, and a value is seen or
delivered only after all honest members have asked. -/
theorem relay_run :
    let r := req 0 [3, 4, 9] [1, 2]
    let r' := req 1 [3, 4, 9] [1]
    let l : List ((BH Nat Nat Nat Nat ⊕ VN Nat Nat Nat Nat ⊕ Unit) × Option (BB Nat Nat ⊕ VD Nat Nat Nat Nat ⊕ Nat)) :=
      [hon (.opn 3 r') (.bit true), hon (.opn 3 r) (.bit true), adv (.inl .log) (.inl (.log [(3, r), (3, r')])),
       adv (.inl (.look r)) (.inl (.val none)), adv (.inl (.allow 3 r)) (.inl (.bit false)), hon (.get 3 r) (.val none), hon (.opn 4 r) (.bit true),
       adv (.inl (.look r)) (.inl (.val (some 2210))), adv (.inl (.look r')) (.inl (.val none)), adv (.inl (.allow 9 r)) (.inl (.bit false)),
       adv (.inl (.allow 3 r)) (.inl (.bit true)), hon (.get 3 r) (.val (some 2210)), hon (.get 4 r) (.val none), adv (.inr ()) (.inr 5)]
    Says ((vbox par).on drift) l ∧ Says ((relay par.cor _ _ _ _ _).on ((box par).on drift)) l := by
  constructor <;> steps [Simu.on, relay, pick, List.find?, vbox, Ad.All, box, drift, par, req, readAll, read1, Cache.keep, Cache.val, BSt.Asked]

end Frm.Test
