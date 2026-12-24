import Frm.TestProg
import Frm.RunLiveDef
/-! Tests of verified openings and of the network that delivers. -/
namespace Frm.Test
open Skel Skel.Prog Skel.Dist Comp Comp.Tests Frm.Ad Frm.Live

/-- The adversary sees who asked, and sees or delivers the value only after all honest members have asked, if there is one. -/
theorem vbox_opens :
    let r := req 0 [3, 4, 9] [1, 2]
    Says ((vbox par).on drift)
      [adv (.inl (.look (req 0 [9] []))) (.inl (.val none)), hon (.opn 3 r) (.bit true), adv (.inl .log) (.inl (.log [(3, r)])),
       adv (.inl (.look r)) (.inl (.val none)), adv (.inl (.allow 3 r)) (.inl (.bit false)), hon (.get 3 r) (.val none), hon (.opn 4 r) (.bit true),
       adv (.inl (.look r)) (.inl (.val (some 2110))), adv (.inl (.allow 9 r)) (.inl (.bit false)), hon (.get 3 r) (.val none),
       adv (.inl (.allow 3 r)) (.inl (.bit true)), hon (.get 4 r) (.val none), adv (.inl (.allow 4 r)) (.inl (.bit true)),
       hon (.get 3 r) (.val (some 2110)), adv (.inl .log) (.inl (.log [(4, r), (3, r)]))] := by
  steps [vbox, Ad.All, box, drift, par, req, readAll, read1, Cache.keep, Cache.val, BSt.Asked]

theorem delivered_values : delivered (prg true) [3, 4] 3 [10, 108] = [[some 55, some 55], [some 10, some 10], [some 108, some 108], [none, none]] ∧
    delivered (prg false) [3] 1 [10, 108] = [[some 10]] ∧
    ∀ G, (law (prg true) [7] (.pure 20) (fun y g => (g + 1, y + g)) [3] 1 8 2 fun y l => .ask 0 fun h => .ret (y, h, l)).E G =
      G (20, 7, [[some 55], [some 27], [some 80]]) := by
  refine ⟨by decide, by decide, fun G => ?_⟩
  unfolds [law, delivered, rows, Std.trace, Std.hbind, prg, HP.prog, lazy, look, E_one]

end Frm.Test
