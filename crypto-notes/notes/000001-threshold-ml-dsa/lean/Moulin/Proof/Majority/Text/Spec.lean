import Shared.Gauss.Hints.HintRing
import Moulin.Model.Window.Defs
import MoulinUnaided.Layout.Rounds
import MoulinUnaided.Proof.Majority.Deal
import MoulinUnaided.Whole.Steps
open Moulin.Engine Moulin.Proof
noncomputable section
namespace MoulinUnaided.Layout
open Classical Finset Function MoulinUnaided.Box Shared.Games
open Moulin.Engine (Form Cell OnePolynomial Task)
open Moulin.Engine.Maj (Plan)
variable (P : Placing) (V : View) {G : Moulin.Engine.Setup}

def Lab.IsY : Lab → Prop | .Y _ => True | _ => False
def View.later (n : ℕ) : List Lab :=
  if n = 4 then (V.order P 4).filter (¬ ·.IsY)
  else if n = 5 ∧ V.k.Deals then (List.finRange 6).map .Y ++ V.order P 5 else V.order P n
def flights (dst : Option ℕ) : (f n : ℕ) → View → Rounds G (Option Results)
  | 0, _, V => .done (some (V.outs P))
  | f + 1, n, V => let l := V.later P n
    .step (n = 4 && dst.isSome) (n = 5 && dst.isSome) (l.map (P.form V.k ∘ V.told)) fun h =>
      let V' : View := { V.hear l h.v with g := fun l p => h.g l (spotNo p) }
      if (n = 5 → ∀ ρ ∈ dst, OnePolynomial ρ (fun l => V'.sh (.Y l)) h.y) ∧ (n = 10 → V'.Goods) ∧ (n = 5 → V'.Cubes) then flights dst f (n + 1) V'
      else .done none

def rising {n : ℕ} (s : Set (Fin n × Cell)) : List (Fin n × Cell) :=
  (univ.filter (· ∈ s)).toList.mergeSort fun x y => 16384 * x.1.val + x.2.val ≤ 16384 * y.1.val + y.2.val
def Pr.Checked : Pr → Prop | .row r .. => r = .tag | _ => True
def Placing.plan (k : Kind) (r : Moulin.Proof.Row) (dst : Option ℕ) : Plan G where
  L := P.layout k r dst
  dealt := rising {x | ∃ n, n.Uses k ∧ P.spot n = x}
  multiplied := rising {x | ∃ p, p.Uses k ∧ P.at k p = x}
  checked := rising {x | ∃ p, p.Uses k ∧ p.Checked ∧ P.at k p = x}
  squares := rising {x | ∃ s, s.Uses k ∧ P.at k (.sign s) = x}
  run cells := let V : View := ⟨k, r, fun s => uncurry cells (P.at k (.sign s)), 0, 0⟩
    if V.Squares then flights P dst (k.last - 3) 4 V else .done none
def textPlan (place : Kind → Placing) (cls : ℕ → Moulin.Proof.Class) (t : Moulin.Engine.Task G) : Plan G :=
  (place (kindOf t)).plan (kindOf t) (cls (homeOf t)).row t.to

end MoulinUnaided.Layout
