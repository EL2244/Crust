-- Counterpart under static corruption: `MoulinMajority.Counted.Proof.Programs.EarlyParts`.
import MoulinMajority.Adaptive.Static.Proof.Packed.Base
import MoulinMajority.Adaptive.Static.Model.CheckTerms
import Moulin.Counted.PhiKept
import MoulinMajority.Adaptive.Counted.Proof.Code.EarlyView
import MoulinMajority.Adaptive.Counted.Proof.Code.ProgDefs
import MoulinMajority.Adaptive.Counted.Proof.Code.RunPlan
open Cost Moulin
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option linter.unusedVariables false
namespace MoulinMajority.Adaptive.Code.Early
attribute [local instance] Bad.none
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val
open Cost.Data (code)
open Moulin.Engine (nth)
variable {G : Setup} {v w : Val} {a b j k m m' m'' n s N : ℕ}

abbrev Ctx.at (x : Ctx G) : Affine → Fp := x.t.plan.eval x.t x.i x.o
def evalShown (a : Affine → Fp) (y : OpenedRelation) : (List (Fp × Fp) × Fp) × Fp := ((y.1.1.map fun p => (a p.1, a p.2), a y.1.2), y.2)
def seenAt (x : Ctx G) : _root_.Cost.Rep (List OpenedRelation) := fun l w =>
  many (_root_.Cost.both (_root_.Cost.both (many (_root_.Cost.both fp fp) 127) fp) fp) (2 ^ 22) (l.map (evalShown x.at)) w ∧ products l ≤ x.t.plan.products
def shownAt (x : Ctx G) : _root_.Cost.Rep (Outputs Affine × List OpenedRelation × ℕ) := fun y w =>
  outs (y.1.map x.at) w.fst ∧ seenAt x y.2.1 w.snd.fst ∧ upto 30 y.2.2 w.snd.snd
def Squared (t : Task G) (r : Broadcast G) : Prop :=
  (∀ n < t.plan.signs, (r.sum n).1 ≠ 0 ∧ IsSquare (r.sum n).1) ∧ #r.audited = t.attempts ∧ r.audited ⊆ range (2 * t.attempts)
def showing (t : Task G) (i : Party G) (r : Broadcast G) (b : PartyState G → Message G) : PreCommit G (Outputs Affine × List OpenedRelation × ℕ) :=
  t.plan.openings t i (t.plan.program (fun n => (sqrtLow (r.sum n).1)⁻¹ • cell false n) (candidateOf t r))
    (if · then t.plan.firstKeptMask else t.plan.signs)
    ((List.range t.plan.signs).map fun n => (([(cell false n, cell false n)], 0), (r.sum n).1)) 4 b

end MoulinMajority.Adaptive.Code.Early
