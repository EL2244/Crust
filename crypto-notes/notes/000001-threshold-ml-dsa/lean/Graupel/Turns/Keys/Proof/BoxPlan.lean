import Graupel.Statement.Tamper.Layers
import Graupel.Turns.Crew.Proof.BoxPlan
/-! # The box for points with a hidden key, for a caller that names the setting after its first calls -/
noncomputable section
namespace Graupel.Turns.Keys.Box
open Classical Function Common
export Graupel.Turns.Crew.Sealed (Setting Call Call.Reply Call.counts Cell Cell.Ans Cell.dist Cell.own Cell.base Cell.other Code)
open Graupel.Tamper (Named)
variable (S : Setting)

/-- The rest needs no piece, and the key is its key. -/
def Hit (ω : S.Ω) (p : S.K × S.X) : Prop := S.needs ω p.2 = [] ∧ S.key ω p.2 (fun _ => Classical.arbitrary _) = some p.1
/-- The own cell of a rest is read at a listed point that names the rest, if there is one. -/
def routed (l : List (S.K × S.X)) : (c : Cell S) → Code S (c.Ans S)
  | .own x => (l.find? (·.2 = x)).elim (call (R := Cell.Ans S) (Cell.own x)) fun p => call (R := Cell.Ans S) (Cell.base p.1 x)
  | c => call c
/-- The setting, once it is named, the listed points and the pieces that were shown. -/
abbrev State := Option S.Ω × List (S.K × S.X) × List S.C
/-- Before the setting is named, the box answers other cells and asks, lists the asks, and gives each other call the reply
no. At the naming it keeps the asks that hit. From then on it is the box of the world late. -/
def host (no : (x : Call S) → x.Reply S) (late : Bool) : (x : Call S ⊕ S.Ω) → State S → Code S (Named (Call.Reply S) S.Ω x × State S)
  | .inl (.other z), (none, s) => (·, none, s) <$> call (R := Cell.Ans S) (Cell.other z)
  | .inl (.ask k x), (none, l, s) => (·, none, (k, x) :: l, s) <$> call (R := Cell.Ans S) (Cell.base k x)
  | .inl x, (none, s) => pure (no x, none, s)
  | .inl x, (some ω, l, s) => (fun r => (r.1, some ω, l, r.2)) <$>
      (Crew.Sealed.host S late late ω x s).via (routed S (if late then l else []))
  | .inr ω, (none, l, s) => pure ((), some ω, l.filter (fun p => decide (Hit S ω p)), s)
  | .inr _, s => pure ((), s)
def game (no : (x : Call S) → x.Reply S) (late : Bool) : Game Unit (Named (Call.Reply S) S.Ω) Bool :=
  .on (Cell.dist S) (pure ((), none, [], [])) (host S no late) fun b _ => pure b
/-- The worlds are near, for a caller with at most n asks and tests before and after the naming. -/
def Near : Prop := ∀ (S : Setting) (μ : ℝ) no (D : Unit → Prog _ (Named (Call.Reply S) S.Ω) Bool) (n : ℕ), 0 ≤ μ → S.Fits μ →
  Law.Calls (onBelow Call.counts) (D ()) n → (game S no false).chance D ≤ (game S no true).chance D + n * μ
end Graupel.Turns.Keys.Box
