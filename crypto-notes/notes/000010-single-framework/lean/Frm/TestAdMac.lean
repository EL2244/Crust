import Frm.TestProg
import Frm.AdTagTop
import Frm.AdPadFree
import Frm.AdPadSum
/-! Tests of keys, MACs and tests for verified sums with adaptive corruptions, over the integers. -/
namespace Frm.Test.AdMac
open Skel Skel.Prog Skel.Dist Comp Comp.Tests Frm.Ad Frm.Ad.Pad

/-- Party i holds the records g ≤ i, with public data g + 1 and value 10 g + 3. The adversary reads a counter of its calls. -/
def src : Src Nat Nat Int Unit Nat :=
  ⟨Nat, .pure 0, fun t q => .pure (if q.2 ≤ q.1 then some (q.2 + 1, 10 * q.2 + 3) else none, t), fun t _ => .pure (t, t + 1)⟩
private theorem fixed : Fixed src fun _ g => 10 * g + 3 :=
  ⟨fun _ _ _ h => by cases supp_pure h; exact ⟨rfl, fun _ e => by dsimp only at e; split at e <;> cases e; rfl⟩, fun _ _ _ _ => rfl⟩
def φ (v : Nat → Int) : Int := v 0 + 2 * v 1
def bp : BoxPar Nat Int Int := ⟨fun _ => true, (· = [1, 2, 3]), fun G f => G.length ≤ 2 ∧ f = φ, 0⟩
def rq (l : Nat) : Req Nat Nat Int Int := ⟨l, [1, 2, 3], [0, 1], φ⟩
/-- Party 1 holds all values, for each component in I. -/
def whole (I : Type) : Sum.Par Nat (Pad.Rq Nat bp) Int (Fin 2 → I → Int) (I → Int) where
  W _ := [1, 2, 3]
  z _ := 1
  φ _ x o := φ (ext Int (x · o))
  ψ _ i x o := if i = 1 then φ (ext Int (x · o)) else 0
  base _ x := x
  sh _ _ _ _ := 0
  nodup _ := by decide
  mem _ := by decide
  add _ i a b := funext fun o => by
    show (if i = 1 then a 0 o + b 0 o + 2 * (a 1 o + b 1 o) else 0) = (if i = 1 then a 0 o + 2 * a 1 o else 0) + if i = 1 then b 0 o + 2 * b 1 o else 0
    split <;> omega
  shAdd _ _ _ := rfl
  recover _ _ x := funext fun o => show 0 + x 0 o + 2 * (0 + x 1 o) + 0 = x 0 o + 2 * x 1 o by omega
abbrev fit (c : List Nat) : Prop := c.length ≤ 2
/-- Receiver j has the key j + 1, and record g has the MAC 100 (g + 1) + j toward j. -/
def keys : Dist (Nat → Int) := .pure fun j => j + 1
def macs : Dist (Fin 2 → Nat → Int) := .pure fun g j => 100 * (g.val + 1) + j
/-- The MACs less key times value. -/
def betas : Dist (Fin 2 → Nat → Int) := .pure fun g j => 100 * (g.val + 1) + j - (j + 1) * (10 * g.val + 3)

/-- The numbers in an answer to the adversary. -/
def view : (Sum.IC Nat (Pad.Rq Nat bp) (Option Nat → Int) ⊕ MC 2 Int Nat Nat Int Int Nat) ⊕ List Nat → List Int
  | .inl (.inl (.log K)) => K.flatMap fun x => [x.1, x.2.1.lab]
  | .inl (.inl (.val o)) => o.elim [] fun y => [y none, y (some 2), y (some 3)]
  | .inl (.inr (.bit b)) => [b.toNat]
  | .inl (.inr (.key o)) => o.elim [] fun k => [k.1, k.2 0, k.2 1]
  | .inl (.inr (.got l)) => l.flatMap fun x => [x.1, x.2.1.lab, x.2.2]
  | .inl (.inr (.src c)) => [c]
  | .inr c => c.map Int.ofNat
/-- The numbers in an answer of plain sums. -/
def plainView : (Sum.IC Nat (Pad.Rq Nat bp) (Unit → Int) ⊕ Nat) ⊕ List Nat → List Int
  | .inl (.inl (.log K)) => K.flatMap fun x => [x.1, x.2.1.lab]
  | .inl (.inl (.val o)) => o.elim [] fun y => [y ()]
  | .inl (.inr c) => [c]
  | .inr c => c.map Int.ofNat
/-- The resource R with f applied to its answers to the adversary. -/
def viewed {H B A C D : Type} (f : C → D) (R : Res H B A C) : Res H B A D := ⟨R.σ, R.init, R.hon, fun s a => (R.adv s a).map fun r => (f r.1, r.2)⟩

abbrev Line := ((BH Nat Nat Int Int ⊕ Nat) ⊕ (Sum.IA (Pad.Rq Nat bp) ⊕ MA Nat Nat Int Int Unit) ⊕ Unit) × Option ((BB Nat Int ⊕ Unit) ⊕ List Int)
abbrev opens (i l : Nat) (b : Bool) : Line := hon (.inl (.opn i (rq l))) (.inl (.bit b))
abbrev gets (i l : Nat) (o : Option Int) : Line := hon (.inl (.get i (rq l))) (.inl (.val o))
abbrev corrupt (i : Nat) : Line := hon (.inr i) (.inr ())
abbrev says (a : MA Nat Nat Int Int Unit) (l : List Int) : Line := adv (.inl (.inr a)) l
abbrev gives (j : Nat) (y t : Int) (b : Int) : Line := says (.dlv j (rq 0) y t) [b]
abbrev looks (l : List Int) : Line := adv (.inl (.inl (.look ⟨rq 0, rfl, by decide, rfl⟩))) l

local macro "runs" : tactic => `(tactic| steps [viewed, view, plainView, sums, Sum.Done, Mv.AllN, All, ↓List.forall_mem_cons, Fam.dyn, Simu.on, host, free, untagged,
  Pad.hon, Pad.adv, advU, Can, beta, vals, ext, adm, Mac.Vs.names, macSim, macStep, macAct, Mv.look, Mv.drawn, Mv.dStep, asks, asksSim, vboxA, vbox, box,
  Ad.par, mem, BSt.Asked, readAll, read1, Cache.keep, Cache.val, Mod.smul, whole, src, bp, rq, φ, keys, macs, betas])

/-- Requests, the value 29 with its MACs 506 and 509, keys of corrupted parties and calls of the source. -/
abbrev shown : List Line :=
  [looks [], opens 2 0 true, opens 4 0 false, opens 1 1 true, looks [], opens 1 0 true, says (.key 3) [], says (.src ()) [0], corrupt 3, opens 3 0 false,
   looks [29, 506, 509], says (.key 3) [4, 91, 151], says (.key 2) [], hon (.inl (.info 0 1)) (.inl (.pub none)),
   hon (.inl (.info 1 1)) (.inl (.pub (some 2))), says (.src ()) [1], adv (.inl (.inl .log)) [1, 0, 1, 1, 2, 0], adv (.inr ()) [3]]
/-- Four tests. The third hands over a false value with the MAC that fits the key, with the answer b. -/
abbrev tested (b : Int) : List Line :=
  [gives 2 29 506 0, opens 2 0 true, gives 2 29 506 0, opens 1 0 true, corrupt 3, gets 2 0 none, gives 2 29 507 0, gets 2 0 none, gives 2 29 506 1,
   gets 2 0 (some 29), gets 1 0 none, gets 2 1 none, gives 1 30 505 b, gives 1 29 503 1, gives 2 29 506 0, says (.got 2) [], corrupt 2,
   says (.got 2) [2, 0, 29], says (.got 1) []]

/-- The value and its MACs show once the honest members have asked, and a key shows when its receiver is corrupted. -/
theorem mac_shown : Says (viewed view (sums (whole _) fit (host bp 2 4 fixed keys macs []))) shown ∧
    Says (viewed view ((macSim bp 2 4 keys betas Nat Unit Nat).on (vboxA fit bp src))) shown := by
  constructor <;> runs

/-- A receiver that has asked accepts a value with the MAC that fits its key, once the honest members have asked and while tests are left. -/
theorem mac_tested : Says (viewed view (sums (whole _) fit (host bp 2 4 fixed keys macs []))) (tested 1) := by runs

/-- A strict receiver refuses a false value, and so does the simulator. -/
theorem mac_strict : Says (viewed view (sums (whole _) fit (host bp 2 4 fixed keys macs [1]))) (tested 0) ∧
    Says (viewed view ((macSim bp 2 4 keys betas Nat Unit Nat).on (vboxA fit bp src))) (tested 0) := by
  constructor <;> runs

/-- With no cap every delivery is tested, and a party gets the value that it accepted last. -/
theorem free_run : Says (viewed view (sums (whole _) fit (free bp 2 fixed keys macs)))
    [opens 1 0 true, opens 2 0 true, gives 2 29 506 0, corrupt 3, gives 2 29 507 0, gives 2 29 506 1, gives 2 30 509 1, gets 2 0 (some 30),
     corrupt 2, gives 2 29 506 0, says (.got 2) [2, 0, 30, 2, 0, 29]] := by runs

/-- With no test of who has asked, a receiver accepts before the other members ask. It must be honest, have asked and have tests left. -/
theorem untagged_run : Says (viewed view (sums (whole _) fit (untagged bp 2 3 fixed keys macs)))
    [gives 2 29 506 0, opens 1 0 true, opens 2 0 true, gives 2 29 507 0, gives 2 29 506 1, corrupt 1, gives 1 29 503 0, gives 2 30 509 1,
     gives 2 29 506 0, gets 2 0 (some 30), corrupt 2, says (.got 2) [2, 0, 30, 2, 0, 29], says (.key 2) [3, 93, 163]] := by runs

/-- Each clause of the condition for a test refuses a delivery that the others admit. -/
theorem can_sides :
    let r := rq 0
    let bad : Req Nat Nat Int Int := ⟨0, [1, 2, 3], [0, 1, 2], φ⟩
    Can bp 2 1 [3] [(1, r), (2, r)] 2 r ∧ Can bp 3 0 [] [(1, r), (2, r), (3, r)] 2 r ∧ ¬ Can bp 2 1 [2, 3] [(1, r), (2, r)] 2 r ∧
      ¬ Can bp 2 1 [3] [(1, r), (2, r)] 4 r ∧ ¬ Can bp 2 1 [] [(1, r), (2, r)] 2 r ∧ ¬ Can bp 2 1 [1, 2, 3] [(4, r)] 4 r ∧
      ¬ Can bp 2 2 [3] [(1, r), (2, r)] 2 r ∧ ¬ Can bp 2 1 [3] [(1, bad), (2, bad)] 2 bad := by
  simp [Can, Mv.AllN, ↓List.forall_mem_cons, bp, rq]

/-- A member takes a delivery on an admitted request once it has accepted the tags of the other members. Other calls need no tag. -/
theorem tagged_sides :
    let l : Pad.Rq Nat bp := ⟨rq 0, rfl, by decide, rfl⟩
    let T (got : List (Nat × Nat)) (a : MA Nat Nat Int Int Unit) := Tagged bp (got.map fun x => (x.1, x.2, l)) a
    T [(1, 2), (3, 2)] (.dlv 2 (rq 0) 0 0) ∧ ¬ T [(1, 2), (2, 2)] (.dlv 2 (rq 0) 0 0) ∧ ¬ T [(2, 1), (2, 3)] (.dlv 2 (rq 0) 0 0) ∧
      ¬ T [(1, 4), (2, 4), (3, 4)] (.dlv 4 (rq 0) 0 0) ∧ ¬ T [(1, 2), (3, 2)] (.dlv 2 (rq 1) 0 0) ∧ ¬ T [] (.dlv 2 ⟨0, [2], [0], φ⟩ 0 0) ∧ T [] (.key 2) := by
  simp [Tagged, ↓List.forall_mem_cons, rq]
  simp [bp]

/-- The log keeps the admitted requests, records above m read as 0, and only deliveries are counted. -/
theorem small_parts : (adm bp [(1, rq 0), (2, ⟨0, [1, 2], [0], φ⟩), (3, ⟨0, [1, 2, 3], [0, 1, 2], φ⟩), (2, rq 1)]).map (fun x => (x.1, x.2.1.lab)) = [(1, 0), (2, 1)] ∧
    [0, 1, 2, 3].map (ext Int fun g : Fin 2 => (g.val + 5 : Int)) = [5, 6, 0, 0] ∧
    ([.inl (.inr (.dlv 2 (rq 0) 0 0)), .inl (.inr (.key 2)), .inl (.inl ()), .inr ()].map (deliveries (A := Unit))) = [1, 0, 0, 0] := by
  simp [adm, ext, deliveries, bp, rq]

/-- Plain sums show the value once the honest members have asked and give it to no party, and so does their simulator. -/
theorem asks_run :
    let r : Pad.Rq Nat bp := ⟨rq 0, rfl, by decide, rfl⟩
    let l := [hon (.inl (.opn 1 (rq 0))) (.inl (.bit true)), hon (.inl (.opn 2 (rq 0))) (.inl (.bit true)), adv (.inl (.inl (.look r))) [],
      adv (.inl (.inr ())) [0], hon (.inr 3) (.inr ()), hon (.inl (.opn 3 (rq 0))) (.inl (.bit false)), adv (.inl (.inl (.look r))) [29],
      hon (.inl (.get 1 (rq 0))) (.inl (.val none)), adv (.inl (.inr ())) [1], adv (.inl (.inl .log)) [2, 0, 1, 0], adv (.inr ()) [3]]
    Says (viewed plainView (sums (whole _) fit (asks Nat bp 2 fixed))) l ∧ Says (viewed plainView ((asksSim Nat bp Unit Nat).on (vboxA fit bp src))) l := by
  constructor <;> runs

end Frm.Test.AdMac
