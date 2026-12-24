import Frm.TestProg
import Frm.AdWMix
import Frm.AdCost
/-! Tests of the resources, protocols and games with adaptive corruptions on a small program. -/
namespace Frm.Test.AdBox
open Skel Skel.Prog Skel.Dist Comp Comp.Tests Frm.Ad
variable {H B A C : Type}

abbrev halts (h : H) : (H ⊕ A) × Option (B ⊕ C) := (.inl h, none)
abbrev ask (h : H) (b : B) : ((H ⊕ Nat) ⊕ A) × Option ((B ⊕ Unit) ⊕ C) := hon (.inl h) (.inl b)
abbrev corrupt (i : Nat) : ((H ⊕ Nat) ⊕ A) × Option ((B ⊕ Unit) ⊕ C) := hon (.inr i) (.inr ())
abbrev net {N D : Type} (n : N) (d : D) : (H ⊕ (N ⊕ A) ⊕ Unit) × Option (B ⊕ (D ⊕ C) ⊕ List Nat) := adv (.inl (.inl n)) (.inl (.inl d))
abbrev fallen (l : List Nat) : (H ⊕ A ⊕ Unit) × Option (B ⊕ C ⊕ List Nat) := adv (.inr ()) (.inr l)
/-- At most two parties are corrupted. -/
def fit (c : List Nat) : Prop := c.length ≤ 2

/-- All parties start honest. A corrupted party makes no more requests and is no longer waited for, and a third corruption stops the system. -/
theorem boxA_run :
    let r := req 0 [3, 4, 9] [1, 2]
    Says (boxA fit par drift)
      [fallen [], ask (.opn 9 r) (.bit true), ask (.opn 3 r) (.bit true), net (.allow 3 r) (.bit false), corrupt 4, fallen [4],
       ask (.opn 4 r) (.bit false), ask (.get 3 r) (.val none), net (.allow 3 r) (.bit true), fallen [4], ask (.get 3 r) (.val (some 2110)),
       corrupt 5, fallen [5, 4], halts (.inr 6), net .log (.log [(3, r, 2110), (9, r, 2110)]), adv (.inl (.inr ())) (.inl (.inr 4)), fallen [5, 4]] := by
  steps [boxA, Fam.dyn, Ad.par, mem, fit, box, drift, Test.par, req, readAll, read1, Cache.keep, Cache.val, BSt.Asked]

/-- The log of verified sums has no values. A value shows, and may be delivered to a party that asked, once all honest members have asked,
and not if all members are corrupt. -/
theorem vboxA_run :
    let r := req 0 [3, 4, 5] [1, 2]
    Says (vboxA (fun _ => True) par drift)
      [net .log (.log []), net (.look r) (.val none), ask (.opn 3 r) (.bit true), net .log (.log [(3, r)]), net (.look r) (.val none), net (.allow 3 r) (.bit false),
       ask (.get 3 r) (.val none), ask (.opn 4 r) (.bit true), net (.look r) (.val none), corrupt 5, net (.look r) (.val (some 2110)),
       net (.look (req 1 [3, 4, 5] [1, 2])) (.val none), ask (.get 3 r) (.val none), net (.allow 5 r) (.bit false), net (.allow 3 r) (.bit true),
       ask (.get 3 r) (.val (some 2110)), ask (.get 4 r) (.val none), net (.allow 4 r) (.bit true), ask (.get 3 r) (.val (some 2110)),
       net .log (.log [(4, r), (3, r)]), corrupt 4, net (.look r) (.val (some 2110)), corrupt 3, net (.look r) (.val none),
       net (.allow 3 r) (.bit false), ask (.opn 3 r) (.bit false), ask (.opn 6 (req 2 [6, 7, 8] [1])) (.bit true), corrupt 7, corrupt 8,
       net (.look (req 2 [6, 7, 8] [1])) (.val (some 2110))] ∧
    Says ((vbox par).on drift) [hon (.opn 3 (req 0 [3, 8, 9] [1])) (.bit true), hon (.opn 8 (req 0 [3, 8, 9] [1])) (.bit true),
      adv (.inl (.look (req 0 [3, 8, 9] [1]))) (.inl (.val (some 7710)))] := by
  constructor <;> steps [vboxA, vbox, All, ↓List.forall_mem_cons, Fam.dyn, Ad.par, mem, box, drift, Test.par, req, readAll, read1, Cache.keep, Cache.val, BSt.Asked]

/-- With label 0 a request is a sum and shows after all honest members have asked. With another label it shows after one has. -/
theorem mbox_run :
    let s := req 0 [3, 4, 9] [1]
    let r := req 1 [3, 4, 9] [1]
    Says ((W.mbox (· == 0) par).on drift)
      [adv (.inl (.look r)) (.inl (.val none)), hon (.opn 3 s) (.bit true), adv (.inl (.look s)) (.inl (.val none)),
       adv (.inl (.look r)) (.inl (.val none)), hon (.opn 3 r) (.bit true), adv (.inl (.look r)) (.inl (.val (some 7710))),
       adv (.inl (.allow 3 r)) (.inl (.bit false)), hon (.opn 4 s) (.bit true), adv (.inl (.look s)) (.inl (.val (some 7710))),
       adv (.inl .log) (.inl (.log [(4, s), (3, r), (3, s)])), adv (.inl (.allow 3 s)) (.inl (.bit true)), hon (.get 3 s) (.val (some 7710))] ∧
    ¬ W.Shown (· == 0) (· == 9) [(9, r, 0), (5, r, 0)] r := by
  constructor
  · steps [W.mbox, W.Shown, vbox, All, box, drift, Test.par, req, readAll, read1, Cache.keep, Cache.val, BSt.Asked]
  · simp [W.Shown, req]

/-- A one-time slot binds once all members that are not corrupted have approved and an honest party holds its records. -/
theorem idealA_run : Says (idealA (prg true) pol.ok fit 77 [7] still)
    [ask (.approve (3, 8, none)) .unit, net (.hold 3 0) (.pub (some 1)), net (.hold 3 1) (.pub (some 2)), corrupt 9, net (.bind 1 8) (.bit false),
     corrupt 4, fallen [4, 9], halts (.inr 3), net (.bind 1 8) (.bit true), net (.opn 1 8) (.val (some 10)), ask (.key 3) (.key (some 1))] ∧
    Says (idealA (prg false) pol.ok fit 77 [7] still)
      [ask (.approve (4, 8, none)) .unit, net (.hold 3 0) (.pub (some 1)), net (.hold 3 1) (.pub (some 2)), corrupt 3, net (.bind 1 8) (.bit false),
       net (.hold 4 0) (.pub (some 1)), net (.hold 4 1) (.pub (some 2)), net (.bind 1 8) (.bit true)] := by
  constructor <;> steps [idealA, Fam.dyn, Ad.pol, mem, fit, ideal, exec, oracle, lazy, look, E_one, Test.still, Test.pol, prg, read1, Cache.keep,
    Cache.val, pubs, ESt.Ready, Prg.name, HP.prog, Pol.Signed, Pol.Gate, Approved, and_or_left, or_and_right, exists_or]

end Frm.Test.AdBox
