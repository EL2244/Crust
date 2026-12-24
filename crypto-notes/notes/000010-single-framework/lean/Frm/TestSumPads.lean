import Frm.TestProg
import Frm.PadsPairQuad
/-! Tests of the pads for sums: over the honest members, over the full set, and from values for pairs. -/
namespace Frm.Test.SumPads
open Skel Skel.Prog Skel.Dist Comp Comp.Tests Frm.Sum
open Frm.Lss (lookup msum)

abbrev Rq := GReq Nat Nat Int Int
def x : Rq := ⟨⟨0, [3, 4, 5, 8, 9], [], fun _ => 0⟩, [], false⟩
def y : Rq := ⟨⟨1, [3, 9], [], fun _ => 0⟩, [], false⟩
def cor (i : Nat) : Bool := 8 ≤ i
local macro "draws" "[" ds:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  unfolds [x, y, cor, Res.sys, Simu.on, lookup, msum, Last, keys, neg, Mod.smul, $ds,*]
  all_goals (repeat refine congrArg _ (funext fun _ => ?_)); refine congrArg _ ?_; simp; all_goals omega))

/-- A shift keeps the uniform bit and moves a fixed one, and the empty distribution has no mass. -/
theorem flat_sides : Flat (Arith.Zp 2) (unif [(0 : Arith.Zp 2), 1]) ∧ ¬ Flat Int (.pure (0 : Int)) ∧ ¬ Flat Int (.zero : Dist Int) :=
  ⟨flat_unif _ (by decide) (by decide : ∀ u : Fin 2, u ∈ [0, 1]), fun h => absurd (h.shift 1 fun u => ind (u == 0)) (by decide +kernel), fun h => absurd h.mass (by decide +kernel)⟩

/-- A member is last once all other honest members have an entry. -/
theorem last_sides : Last cor [(4, 0), (5, 0)] [3, 4, 5, 9] 3 ∧ ¬ Last cor [(4, 0)] [3, 4, 5, 9] 3 ∧ ¬ Last cor [(3, 0), (9, 0)] [3, 4, 9] 3 ∧
    Last cor ([] : List (Nat × Nat)) [3, 9] 3 := by
  simp +decide [Last, keys, cor]

/-- A pad is drawn once for each member and request, and the last honest pad makes the sum 0. -/
theorem pads_run (d : Dist Int) (G) : ((script [.inl (3, x), .inl (3, x), .inl (3, y), .inl (4, x), .inl (5, x), .inl (3, x), .inl (5, x)]).out
      (pads Int cor d).sys).E G =
    d.E fun a => d.E fun b => G [.inl a, .inl a, .inl 0, .inl b, .inl (-a - b), .inl a, .inl (-a - b)] := by
  draws [pads]

/-- The adversary names pads until the first honest pad of the request is drawn. The last honest pad makes the sum over the set 0. -/
theorem padsAll_run : Says (padsAll Int cor (.pure 6))
    [adv (x, 9, 7) (), adv (x, 8, 20) (), adv (x, 9, 10) (), adv (x, 4, 300) (), hon (3, x) 6, adv (x, 9, 1) (), adv (y, 8, 5) (), hon (3, y) 0,
     hon (4, x) 6, hon (3, x) 6, hon (5, x) (-42), hon (5, x) (-42), hon (4, x) 6] := by
  steps [padsAll, name, corSum, x, y, cor, lookup, msum, Last, keys, neg, Mod.smul]

/-- Each ordered pair has one value for each request. A pad is the sum of the differences, in which the pair of a party with itself cancels.
The adversary reads pairs with a corrupt party. -/
theorem pairPads_run (d : Dist Int) (G) :
    let z : Rq := ⟨⟨2, [3, 4], [], fun _ => 0⟩, [], false⟩
    ((script [.inr (y, 9, 3), .inl (3, y), .inr (y, 3, 9), .inr (y, 9, 3), .inr (z, 3, 4), .inl (3, z), .inl (4, z), .inr (z, 4, 3), .inl (3, y)]).out
      (pairPads Int cor d).sys).E G =
    d.E fun a => d.E fun _ => d.E fun b => d.E fun _ => d.E fun c => d.E fun e => d.E fun _ =>
      G [.inr (some a), .inl (b - a), .inr (some b), .inr (some a), .inr none, .inl (c - e), .inl (e - c), .inr none, .inl (b - a)] := by
  draws [pairPads, readPair, draw, fill, Sum.part, pairs]

/-- Party i sends 100 i for every request, and party 6 nothing. A call a of the adversary is answered with a + 1. -/
def sends : Res Empty Empty ((Nat × Rq) ⊕ (Nat ⊕ Empty)) (Option Int ⊕ (Nat ⊕ Empty)) :=
  ⟨Unit, .pure (), fun _ e => e.elim, fun _ q => .pure (match q with
    | .inl q => .inl (if q.1 = 6 then none else some (100 * q.1)) | .inr (.inl a) => .inr (.inl (a + 1)) | .inr (.inr e) => e.elim, ())⟩
/-- The same with deliveries n, which are answered with n + 2. -/
def sends' : Res Empty Empty ((Nat ⊕ (Nat × Rq)) ⊕ (Nat ⊕ Empty)) ((Nat ⊕ Option Int) ⊕ (Nat ⊕ Empty)) :=
  ⟨Unit, .pure (), fun _ e => e.elim, fun _ q => .pure (match q with
    | .inl (.inl n) => .inl (.inl (n + 2)) | .inl (.inr q) => .inl (.inr (if q.1 = 6 then none else some (100 * q.1)))
    | .inr (.inl a) => .inr (.inl (a + 1)) | .inr (.inr e) => e.elim, ())⟩

/-- The simulators for named pads take their sum from the message of the last honest member only. -/
theorem shift_run : Says ((quadShift Int cor Nat Nat).on sends)
      [adv (.inr (.inr (x, 9, 7))) (.inr (.inr ())), adv (.inl (6, x)) (.inl none), adv (.inr (.inr (x, 8, 20))) (.inr (.inr ())),
       adv (.inl (3, x)) (.inl (some 300)), adv (.inr (.inr (x, 9, 1))) (.inr (.inr ())), adv (.inl (3, y)) (.inl (some 300)),
       adv (.inr (.inl 4)) (.inr (.inl 5)), adv (.inl (4, x)) (.inl (some 400)), adv (.inl (5, x)) (.inl (some 473))] ∧
    Says ((padShift Int cor Nat Nat Nat Nat).on sends')
      [adv (.inr (.inr (x, 9, 7))) (.inr (.inr ())), adv (.inl (.inr (3, x))) (.inl (.inr (some 300))), adv (.inr (.inr (x, 9, 1))) (.inr (.inr ())),
       adv (.inl (.inl 4)) (.inl (.inl 6)), adv (.inl (.inr (3, y))) (.inl (.inr (some 300))), adv (.inr (.inl 4)) (.inr (.inl 5)),
       adv (.inl (.inr (4, x))) (.inl (.inr (some 400))), adv (.inl (.inr (5, x))) (.inl (.inr (some 493)))] := by
  constructor <;> steps [Simu.on, quadShift, quadShiftStep, padShift, padShiftStep, shift, name, corSum, sends, sends', x, y, cor, msum, Last, keys, neg, Mod.smul]

/-- The simulators for pairwise pads add to a message the differences for the pairs with corrupt members, which the adversary reads. -/
theorem pair_run (d : Dist Int) :
    let z : Rq := ⟨⟨2, [3, 4, 9], [], fun _ => 0⟩, [], false⟩
    (∀ G, ((script [.inr (.inr (.inr (z, 9, 3))), .inr (.inl (6, z)), .inr (.inl (3, z)), .inr (.inr (.inl 4)), .inr (.inr (.inr (z, 3, 9))),
        .inr (.inr (.inr (z, 3, 4)))]).out ((quadPair Int cor d Nat Nat).on sends).sys).E G =
      d.E fun a => d.E fun b => G [.inr (.inr (.inr (some a))), .inr (.inl none), .inr (.inl (some (300 + (b - a)))), .inr (.inr (.inl 5)),
        .inr (.inr (.inr (some b))), .inr (.inr (.inr none))]) ∧
    ∀ G, ((script [.inr (.inr (.inr (z, 9, 3))), .inr (.inl (.inl 4)), .inr (.inl (.inr (3, z))), .inr (.inr (.inl 4)), .inr (.inr (.inr (z, 3, 9))),
        .inr (.inr (.inr (z, 9, 3)))]).out ((padPair Int cor d Nat Nat Nat Nat).on sends').sys).E G =
      d.E fun a => d.E fun b => G [.inr (.inr (.inr (some a))), .inr (.inl (.inl 6)), .inr (.inl (.inr (some (300 + (b - a))))), .inr (.inr (.inl 5)),
        .inr (.inr (.inr (some b))), .inr (.inr (.inr (some a)))] := by
  refine ⟨fun G => ?_, fun G => ?_⟩ <;>
    draws [quadPair, quadPairStep, padPair, padPairStep, addKnown, readPair, draw, fill, Sum.part, pairs, sends, sends']

end Frm.Test.SumPads
