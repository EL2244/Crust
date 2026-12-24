import Frm.TestProg
import Frm.GatJoin
/-! Tests of the MPC layers for sums: the parties send their pieces under pads; the simulators give the same messages. -/
namespace Frm.Test.SumPieces
open Skel Skel.Prog Skel.Dist Comp Comp.Tests Frm.Sum Frm.Lss

/-- Parties 3, 4 and 9 hold the values at 3, 2 and 1 of the line x + ρ t. The visible part fixes the row of party 9. -/
def line : Par Nat Nat Int := ⟨(· / 10), fun i => [i], fun _ _ => 1, fun _ k _ => if k = 3 then 3 else if k = 4 then 2 else 1, fun _ => 1, fun _ _ => -1⟩
def co (W : List Nat) (p : Nat × Nat) : Int := if W.length = 2 then (if p.1 = 4 then -1 else 2) else if p.1 = 3 then 1 else if p.1 = 4 then -3 else 3
/-- Party i holds the records g below i, with public data g + 1 and value 10 g + 3. -/
def src : Src Nat Nat Int Unit Nat :=
  ⟨Unit, .pure (), fun _ q => .pure (if q.2 < q.1 then some (q.2 + 1, 10 * q.2 + 3) else none, ()), fun _ _ => .pure (0, ())⟩
abbrev Rq := GReq Nat Nat Int Int
def rq (l : Nat) (W : List Nat := [3, 4, 9]) (G : List Nat := [1, 2]) : Rq := ⟨⟨l, W, G, fun v => v 1 + 100 * v 2⟩, [], false⟩
def bpar : BoxPar Nat Int Int := ⟨(· == 9), fun _ => True, fun G _ => G.length ≤ 2, 77⟩
def Q (x : Rq) : Prop := x.r.lab ≠ 0
/-- The resource R with the adversary's calls made through f and its answers read through g. -/
@[reducible] def see {H B A C A' C' : Type} (f : A' → A) (g : C → C') (R : Res H B A C) : Res H B A' C' :=
  ⟨R.σ, R.init, R.hon, fun s q => (R.adv s (f q)).map fun r => (g r.1, r.2)⟩

/-- The adversary activates a party, or calls the dealing or the source. -/
abbrev Act := (Nat × Rq) ⊕ DN Nat Int ⊕ Unit
abbrev Line := (GH Nat Nat Int Int ⊕ Act) × Option (BB Nat Int ⊕ Option Int)
def seen : Option (Nat → Int) ⊕ Nat → Option Int | .inl o => o.map (· 9) | .inr n => some n
def pads' (R : Res (GH Nat Nat Int Int) (BB Nat Int) (GA Nat Nat Nat Int Int (DN Nat Int ⊕ Unit)) (GC Nat Nat Nat Int Int (Option (Nat → Int) ⊕ Nat))) :=
  see (A' := Act) (fun | .inl q => .inl (.inr q) | .inr q => .inr (.inl (.inl q))) (fun | .inl (.inr o) => o | .inr (.inl (.inl y)) => seen y | _ => none) R
def quads' (R : Res (GH Nat Nat Int Int) (BB Nat Int) (QA Nat Nat Int Int Unit) (QC Nat Int Int Nat)) :=
  see (A' := Act) (fun | .inl q => .inl q | .inr q => .inr (.inl q)) (fun | .inl o => o | .inr (.inl y) => seen y | _ => none) R
abbrev asks (i : Nat) (x : Rq) (b : Bool := true) : Line := hon (.inr (i, x)) (.bit b)
abbrev wake (i : Nat) (x : Rq) (o : Option Int := none) : Line := adv (.inl (i, x)) o
def refusals : List Line :=
  [hon (.inl (.info 3 1)) (.pub (some 2)), hon (.inl (.info 3 3)) (.pub none), hon (.inl (.get 3 (rq 1).r)) (.val none), asks 9 (rq 1) false, wake 9 (rq 1),
   asks 5 (rq 1) false, wake 5 (rq 1), asks 3 (rq 0) false, wake 3 (rq 0), asks 3 (rq 1 [3] [1, 3]) false, wake 3 (rq 1 [3] [1, 3]),
   stops (.inr (.inl (.set 1 0 fun _ => 5))), adv (.inr (.inl (.peek 4 4))) none, adv (.inr (.inl (.set 4 0 fun _ => 5))) none,
   adv (.inr (.inl (.peek 5 9))) (some 0), stops (.inr (.inl (.set 5 0 fun _ => 5))), adv (.inr (.inr ())) (some 0)]
def session : List Line :=
  [adv (.inr (.inl (.set 1 0 fun _ => 5))) none, stops (.inr (.inl (.set 1 0 fun _ => 6))), adv (.inr (.inl (.peek 1 9))) (some 5), wake 3 (rq 1), asks 3 (rq 1),
   wake 4 (rq 1), wake 3 (rq 2), wake 3 (rq 1) (some (-3611)), wake 3 (rq 1), asks 3 (rq 1), wake 3 (rq 1), asks 4 (rq 1), asks 4 (rq 2 [4, 9]),
   wake 4 (rq 2 [4, 9]) (some 2303), wake 4 (rq 1) (some 5909), wake 4 (rq 2 [4, 9]), wake 4 (rq 1)]
local macro "runs" "[" ds:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| steps [refusals, session, see, pads', quads', seen, Simu.on, pads, piece,
  locP, Last, keys, neg, Mod.smul, msum, ksum, lookup, deal, Par.share, Par.row, Par.ell, Par.ent, Vis.at, Vis.fix, List.range, List.range.loop, gbox, qbox, box,
  GReq.Ok, AllAsked, line, co, rq, bpar, Q, src, readAll, read1, Cache.keep, Cache.val, $ds,*])

/-- A party that has asked for a sum sends its weighted share plus its pad, once. The messages and the corrupt piece 15 add up to the value 2313. -/
theorem padEngine_run : let R := pads' (padEngine line co bpar Q (.pure 1000) ((deal line bpar.cor 77).on src))
    Says R refusals ∧ Says R session ∧ Says R [asks 3 (rq 1 (G := [0, 1, 2])) false, hon (.inl (.opn 3 (rq 1).r)) (.bit true)] := by
  refine ⟨?_, ?_, ?_⟩ <;> runs [padEngine, summers, sumH, sumN, paH, onCall, who, tags]
/-- The same holds for pieces, where no opening is admitted and maps are not restricted. -/
theorem quadEngine_run : let R := quads' (quadEngine Int (locP line co) bpar.cor Q (.pure 1000) ((deal line bpar.cor 77).on src))
    Says R refusals ∧ Says R session ∧ Says R [asks 3 (rq 1 (G := [0, 1, 2])), hon (.inl (.opn 3 (rq 1).r)) (.bit false)] := by
  refine ⟨?_, ?_, ?_⟩ <;> runs [quadEngine, quads, quadH, quadN]
/-- The simulators draw the messages, and choose the last honest one such that all add up to the value. -/
theorem sims_run : Says (pads' ((padSim line co bpar.cor (.pure (-3611)) Unit Nat).on ((gbox bpar Q).on src))) session ∧
    Says (quads' ((quadSim line (locP line co) bpar.cor (.pure (-3611)) Unit Nat).on ((qbox bpar.cor 77 Q).on src))) session ∧
    Says (quads' ((quadSim line (locP line co) bpar.cor (.pure 0) Unit Nat).on ((qbox bpar.cor 77 Q).on src)))
      [adv (.inr (.inl (.peek 4 4))) none, adv (.inr (.inl (.set 4 0 fun _ => 5))) none, adv (.inr (.inl (.peek 5 9))) (some 0),
       stops (.inr (.inl (.set 5 0 fun _ => 5))), adv (.inr (.inr ())) (some 0)] := by
  refine ⟨?_, ?_, ?_⟩ <;> runs [padSim, padStep, quadSim, quadStep, up, lift1, step, Prog.fail, known, knownQ, gLog]

end Frm.Test.SumPieces
