import Refine.MoulinMajorityFull.Proof.ClaimStopsBound
open Common Moulin MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open scoped ENNReal
variable {G : Setup} {α β : Type}

def rareH : (x : Point) → Set x.Ans
  | .inl (.h y) => if y.length = 48 then {o | Short o} else ∅
  | _ => ∅
def rareGP : (x : Point) → Set x.Ans
  | .inr (.g l _) => {s | l ≠ label "tie" ∧ (Spends s Moulin.P ∨ Spends s q ∨ (l = label "source" ∧ Blank s) ∨
      (l = label "audit" ∧ AuditSpent s))}
  | .inr (.prf _ _ _) => {s | Spends s Moulin.P ∨ Spends s q}
  | _ => ∅
theorem bad_iff (g : Tables) (z : Point) : Bad g z ↔ g.pt z ∈ rareH z ∨ g.pt z ∈ rareGP z := by
  rcases z with (y | _ | _) | (_ | _ | _)
  · by_cases hy : y.length = 48
    · simp only [Bad, rareH, rareGP, Tables.pt, hy, if_true, Set.mem_ofPred_eq, true_and, Set.mem_empty_iff_false, or_false]
    · simp only [Bad, rareH, rareGP, Tables.pt, hy, if_false, false_and, Set.mem_empty_iff_false, or_false]
  all_goals simp only [Bad, rareH, rareGP, Tables.pt, Set.mem_ofPred_eq, Set.mem_empty_iff_false, false_or, or_false]

def searchOn (R : (x : Point) → Set x.Ans) : Search.Game (Party G → Dig) Nothing Point.Ans where
  ω := PMF.uniformOfFintype _
  ν := fun e => e.elim
  μ := Point.dist
  rare _ x := pure (R x)

def readAs : Bool → Prog Point Point.Ans β →
    Prog (Search.Call Empty Point ⊕ Empty) (Two (Search.Call.Reply Nothing Point.Ans) Nothing) β
  | _, .ret b => .ret b
  | l, .draw p f => .draw p fun c => readAs l (f c)
  | true, .ask z f => .ask (.inl (.look z)) fun v => readAs true (f v)
  | false, .ask z f => .ask (.inl (.ask z)) fun v => readAs false (f v)
def idle : (x : Move G) → Prog (Search.Call Empty Point ⊕ Empty) (Two (Search.Call.Reply Nothing Point.Ans) Nothing) x.Reply
  | .ora z => readAs false (call (Q := Point) (R := Point.Ans) (.inl z))
  | .fn f => readAs false (call (Q := Point) (R := Point.Ans) (.inr f))
  | .committee .. => pure false
  | .spawn .. => pure false
  | .ask .. => pure (.word false)
def toSearch (k : Kit G) (P : ProgFed G α) (s : Party G → Dig) :
    Common.Relay (Frame.Reply (Move.Reply (G := G)) (Party G → Bytes) (α := α)) (Search.Call.Reply Nothing Point.Ans) where
  σ := Option P.σ
  Z := Empty
  V := Nothing
  ν := fun e => e.elim
  start := none
  answer
    | .start, _ => (fun t => (fun j => (k.K.gen (s j)).1, some t)) <$> readAs false (P.first s)
    | .call x, some t => if x.isOra then (fun r => (r.1, some r.2)) <$> readAs false (P.step x 0 t)
        else .draw (PMF.uniformOfFintype (Fin 3 → Sixty)) fun u => (fun r => (r.1, some r.2)) <$> readAs true (P.step x u t)
    | .call x, none => (·, none) <$> idle x
    | .finish _, st => pure (false, st)
end Refine.MoulinMajorityFull
