import Frm.TestProg
import Frm.GatServeCov
/-! Tests of conditional sums from masks: the parties, the simulator, the coordinator and the conditions on requests. -/
namespace Frm.Test.SumGate
open Skel Skel.Prog Skel.Dist Comp Comp.Tests Frm.Sum

/-- Party i holds the records g below i, with public data g + 1 and value 10 g + 3. -/
def src : Src Nat Nat Int Unit Nat :=
  ⟨Unit, .pure (), fun _ q => .pure (if q.2 < q.1 then some (q.2 + 1, 10 * q.2 + 3) else none, ()), fun _ _ => .pure (0, ())⟩
/-- Record g has the mask 100 + g, and the product reads it through f' and the first error through f. Errors fit if they are 0 and the record is 0 or 1. -/
def V (f : Int → Int := id) (h : f 0 = 0 := by rfl) (f' : Int → Int := id) : Cover Int Int Int (.pure 100) (.pure (215 : Int)) :=
  ⟨(· + ·), fun a e => f' a * f (e.headD 0), 0, fun a e z => by cases e <;> simp_all, fun g e => g ≤ 1 ∧ ∀ y ∈ e, y = 0, fun _ _ _ u => u,
    fun _ _ _ _ => rfl, fun _ _ _ _ f ⟨y, m, n⟩ => absurd (f.2 y m) n, fun _ _ _ _ _ _ => rfl⟩
abbrev Rq := GReq Nat Nat Int Int
/-- The request opens record 1 under the claim that record 2 has the value c. -/
def rq (l : Nat) (c : Int) (gate : Bool := true) (W : List Nat := [3, 4, 9]) (G : List Nat := [1, 2]) : Rq := ⟨⟨l, W, G, (· 1)⟩, [((· 2), c)], gate⟩
def γ (x : Rq) : Nat := x.r.lab / 10
def bpar : BoxPar Nat Int Int := ⟨(· == 9), fun _ => False, fun G _ => G.length ≤ 2, 77⟩
def Q (x : Rq) : Prop := x.r.lab ≠ 0

abbrev Line := (GH Nat Nat Int Int ⊕ CA Nat Nat Int Int Int Unit) × Option (BB Nat Int ⊕ CC Nat Nat Int Int Int Nat)
abbrev asks (i : Nat) (x : Rq) (b : Bool := true) : Line := hon (.inr (i, x)) (.bit b)
abbrev sees (x : Rq) (live : Bool) (o : Option Int) : Line := adv (.inr (.inl (.inr (.look (tr V γ x live))))) (.inr (.inl (.inr (.val o))))
def refusals : List Line :=
  [hon (.inl (.info 3 1)) (.pub (some 2)), hon (.inl (.opn 3 (rq 10 0).r)) (.bit false), hon (.inl (.get 3 (rq 10 0).r)) (.val none),
   asks 9 (rq 10 0) false, asks 5 (rq 10 0) false, asks 3 (rq 0 0) false, asks 3 (rq 10 0 (G := [0, 1, 2])) false, asks 3 (rq 10 0 (G := [1, 3])) false,
   adv (.inr (.inl (.inl .log))) (.inr (.inl (.inl (.log [])))), adv (.inr (.inl (.inl (.allow 3 (tr V γ (rq 10 0) true).r)))) (.inr (.inl (.inl (.bit false)))),
   adv (.inr (.inr ())) (.inr (.inr 0)), sees (rq 10 0) true none, asks 3 (rq 11 23), asks 4 (rq 11 23), sees (rq 11 23) true (some 13)]
def session : List Line :=
  [asks 3 (rq 12 21 false), asks 4 (rq 12 21 false), asks 3 (rq 10 21), sees (rq 10 21) true none, asks 4 (rq 10 21), sees (rq 10 21) true (some 215),
   asks 3 (rq 11 23), asks 4 (rq 11 23), sees (rq 11 23) true none, sees (rq 11 23) false (some 0), asks 3 (rq 10 21), asks 3 (rq 20 23), asks 4 (rq 20 23),
   sees (rq 20 23) true (some 13), sees (rq 12 21 false) true (some 13), sees (rq 10 21) true (some 215)]
def mixed : List Line :=
  [asks 3 (rq 10 21), asks 3 (rq 11 23), asks 4 (rq 11 23), asks 3 (rq 10 21), asks 3 (rq 12 0 false),
   adv (.inr (.inl (.inr .log))) (.inr (.inl (.inr (.log [(3, tr V γ (rq 12 0 false) true), (3, tr V γ (rq 10 21) true), (4, tr V γ (rq 11 23) true),
     (3, tr V γ (rq 11 23) false), (3, tr V γ (rq 10 21) true)])))), sees (rq 11 23) true none, sees (rq 11 23) false none]
local macro "runs" : tactic => `(tactic| steps [refusals, session, mixed, Simu.on, gater, qbox, covered, withMask, covSim, gLog, trLog, firstUse, gbox, box,
  tr, errs, neg, Mod.smul, Sum.Live, BSt.Asked, GReq.Ok, AllAsked, Holds, V, rq, γ, bpar, Q, src, readAll, read1, Cache.keep, Cache.val])

/-- The parties refuse openings and the requests that the box refuses. A conditional sum opens as the value plus mask times errors, each party
uses a mask for its first conditional request only, and later requests on the mask open 0. -/
theorem gater_run : let R := (gater V γ bpar Q).on ((qbox bpar.cor (77, 0) fun _ => True).on (covered V src))
    Says R refusals ∧ Says R session ∧ Says R mixed := by
  refine ⟨?_, ?_, ?_⟩ <;> runs
/-- The parties refuse corrupt parties and parties outside the set themselves, also over a layer that takes every call. -/
theorem gater_refuses : Says ((gater V γ bpar Q).on (⟨Unit, .pure (), fun _ _ => .pure (.bit true, ()), fun _ _ => .pure ((), ())⟩ : Res _ (BB Nat Int) Unit Unit))
    [hon (.inr (9, rq 10 0)) (.bit false), hon (.inr (5, rq 10 0)) (.bit false), hon (.inr (3, rq 10 0)) (.bit true)] := by
  runs
/-- The simulator over the box for sums gives the same answers, with a fresh value in place of a masked one. -/
theorem covSim_run : let R := (covSim V γ bpar.cor Unit Nat).on ((gbox bpar Q).on src)
    Says R refusals ∧ Says R session ∧ Says R mixed := by
  refine ⟨?_, ?_, ?_⟩ <;> runs
/-- The simulator draws one fresh value for each mask. -/
theorem covSim_fresh (d : Dist Int) (W : Cover Int Int Int (.pure 0) d) (G : List (Option Int) → Rat) :
    let look (x : Rq) := Sum.inr (β := CA Nat Nat Int Int Int Unit) (.inr (.inl (.inr (.look (tr W γ x true)))))
    ((script [.inl (.inr (3, rq 10 0 (W := [3]))), .inl (.inr (3, rq 20 0 (W := [3]))), look (rq 10 0 (W := [3])), look (rq 20 0 (W := [3])),
        look (rq 10 0 (W := [3]))]).out ((covSim W γ bpar.cor Unit Nat).on ((gbox bpar Q).on src)).sys).E
      (fun l => G (l.map fun a => match a with | .inr (.inr (.inl (.inr (.val o)))) => o | _ => none)) =
    d.E fun a => d.E fun b => G [none, none, some a, some b, some a] := by
  unfolds [Res.sys, Simu.on, Proto.on, covSim, gLog, trLog, firstUse, gbox, tr, Sum.Live, GReq.Ok, AllAsked, Holds, rq, γ, bpar, Q, src, readAll, read1,
    Cache.keep, Cache.val]

/-- The box for sums alone admits no opening and every map. -/
theorem qbox_run : Says ((qbox (· == 9) 77 Q).on src)
    [hon (.inl (.opn 3 (rq 10 0).r)) (.bit false), hon (.inr (3, rq 10 0 (G := [0, 1, 2]))) (.bit true), hon (.inr (3, rq 0 0)) (.bit false)] := by
  runs

/-- The coordinator asks below for the live request and passes other calls on. -/
theorem lower_run :
    let R : Res Empty Empty (Empty ⊕ (LReq Nat Nat Int Int Int ⊕ Nat)) (Empty ⊕ (Int ⊕ Nat)) := ⟨Unit, .pure (), fun _ e => e.elim, fun _ q => .pure (match q with
      | .inl e => e.elim | .inr (.inl y) => .inr (.inl (y.r.fn fun g => (g, 10 * g))) | .inr (.inr a) => .inr (.inr (a + 1)), ())⟩
    Says ((lower V γ Nat Nat).on R) [adv (.inl (rq 30 0)) (.inl 61), adv (.inr 4) (.inr 5)] := by
  steps [Simu.on, lower, tr, errs, neg, Mod.smul, V, rq, γ]

/-- A conditional request has to read its mask, to have errors that fit for all values, and to share its set with the requests on this mask. -/
theorem covered_sides :
    let x (l : Nat) (gate : Bool) (W G : List Nat) : Rq := ⟨⟨l, W, G, (· 1)⟩, [], gate⟩
    Covered V γ (· ∈ [x 10 true [3] [1], x 11 true [3] [0, 1], x 12 false [4] [], x 0 true [4] [0], x 20 false [5] []]) ∧ ¬ Covered V γ (· = x 10 true [3] [2]) ∧
      ¬ Covered V γ (· = x 20 true [3] [2]) ∧ ¬ Covered V γ (· = rq 10 0) ∧ ¬ Covered V γ (· ∈ [x 10 true [3] [1], x 11 true [4] [1]]) := by
  refine ⟨by simp [Covered, V, γ, errs], by simp [Covered, γ], by simp [Covered, V, γ], fun h => ?_, by simp [Covered, γ]⟩
  exact absurd (((h _ rfl rfl).2.1 fun _ => 1).2 _ (List.mem_singleton.2 rfl)) (by decide)

/-- The requests below are those of admitted requests, live or not. -/
theorem below_sides : Below V γ bpar Q (tr V γ (rq 10 0) true) ∧ Below V γ bpar Q (tr V γ (rq 10 0) false) ∧ ¬ Below V γ bpar Q (tr V γ (rq 0 0) true) ∧
    ¬ Below V γ bpar Q (tr V γ (rq 10 0 (G := [0, 1, 2])) true) ∧ ¬ Below V γ bpar Q { tr V γ (rq 10 0) true with gate := true } := by
  refine ⟨⟨_, _, rfl, by simp [Q, rq, GReq.Ok, bpar]⟩, ⟨_, _, rfl, by simp [Q, rq, GReq.Ok, bpar]⟩, ?_, ?_, ?_⟩ <;> rintro ⟨x, b, e, q, o⟩
  · cases congrArg (·.r.lab.1) e; exact q rfl
  · cases congrArg (·.r.lab.1) e; exact absurd (show 3 ≤ 2 from o.1) (by decide)
  · cases congrArg (·.gate) e

/-- Linear maps respect sums and multiples. The product has to be linear in the mask and in the errors. -/
theorem linear_sides : (Hom Int (fun a : Int => 3 * a) ∧ ¬ Hom Int (fun a : Int => a + 1) ∧ ¬ Hom Int fun a : Int => a * a) ∧
    Bilinear (X := Int) V ∧ ¬ Bilinear (X := Int) (V fun e => e * e) ∧
    ¬ Bilinear (X := Int) (V (f' := fun a => a * a)) := by
  refine ⟨⟨fun a b r => ?_, fun h => absurd (h 0 0 1) (by decide), fun h => absurd (h 1 1 1) (by decide)⟩, ⟨fun e a b r => ?_, fun l a E E' r => ?_⟩,
    fun h => absurd (h.2 [(fun _ => 0, 0)] 1 (fun _ => 1) (fun _ => 1) 1) (by decide), fun h => absurd (h.1 [1] 1 1 1) (by decide)⟩
  · show 3 * (a + r * b) = 3 * a + r * (3 * b); grind
  · show (a + r * b) * e.headD 0 = a * e.headD 0 + r * (b * e.headD 0); grind
  · cases l with
    | nil => show a * 0 = a * 0 + r * (a * 0); grind
    | cons c l => show a * (E c + r * E' c) = a * E c + r * (a * E' c); grind

end Frm.Test.SumGate
