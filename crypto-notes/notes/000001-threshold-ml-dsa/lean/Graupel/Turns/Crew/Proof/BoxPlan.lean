import Common.Hops.Game
/-! # A box for points of an oracle whose key is made of pieces that are shown one by one -/
noncomputable section
namespace Graupel.Turns.Crew.Sealed
open Classical Function Common

/-- Other cells O with a first step that gives ω, pieces C with values N, keys K, rests X with answers Y. The key of a
rest reads the pieces that needs lists. -/
structure Setting where
  (O C N K X Y Ω : Type) (V : O → Type) (ν : (z : O) → PMF (V z)) [fN : Fintype N] [nN : Nonempty N] [fY : Fintype Y] [nY : Nonempty Y]
  (start : Prog O V Ω) (needs : Ω → X → List C) (key : Ω → X → (C → N) → Option K)
attribute [instance] Setting.fN Setting.nN Setting.fY Setting.nY
variable (S : Setting)
/-- The key reads the listed pieces alone, and one fresh piece gives a fixed key with chance at most μ. -/
structure Setting.Fits (μ : ℝ) : Prop where
  countable : ∀ z, Countable (S.V z)
  reads : ∀ ω x g g', (∀ c ∈ S.needs ω x, g c = g' c) → S.key ω x g = S.key ω x g'
  spread : ∀ ω x g k, ∀ c ∈ S.needs ω x, ((unif S.N).map fun v => S.key ω x (update g c v) = some k) True ≤ .ofReal μ
inductive Call | other (z : S.O) | piece (c : S.C) | eval (x : S.X) | ask (k : S.K) (x : S.X) | test (k : S.K) (x : S.X)
abbrev Call.Reply : Call S → Type | other z => S.V z | piece _ => S.N | eval _ | ask .. => S.Y | test .. => Bool
def Call.counts {S : Setting} : Call S → Bool | ask .. | test .. => true | _ => false
inductive Cell | other (z : S.O) | piece (c : S.C) | own (x : S.X) | base (k : S.K) (x : S.X)
abbrev Cell.Ans : Cell S → Type | other z => S.V z | piece _ => S.N | own _ | base .. => S.Y
def Cell.dist : (c : Cell S) → PMF (c.Ans S) | other z => S.ν z | piece _ => unif S.N | own _ | base .. => unif S.Y
abbrev Code := Prog (Cell S) (Cell.Ans S)
/-- Reads the pieces of a rest and forms its key. -/
def look (ω : S.Ω) (x : S.X) : Code S (Option S.K) :=
  (fun l => S.key ω x fun c => ((l.find? (·.1 = c)).map (·.2)).getD (Classical.arbitrary _)) <$>
    (S.needs ω x).mapM fun c => (c, ·) <$> call (R := Cell.Ans S) (Cell.piece c)
/-- All pieces of the rest were shown. -/
def Shown (ω : S.Ω) (sent : List S.C) (x : S.X) : Prop := ∀ c ∈ S.needs ω x, c ∈ sent
/-- In world late, eval reads a cell of its own, which ask reaches only once all pieces were shown. If guard holds, a test
passes only once all pieces were shown. -/
def host (late guard : Bool) (ω : S.Ω) : (x : Call S) → List S.C → Code S (x.Reply S × List S.C)
  | .other z, s => (·, s) <$> call (R := Cell.Ans S) (Cell.other z)
  | .piece c, s => (·, c :: s) <$> call (R := Cell.Ans S) (Cell.piece c)
  | .eval x, s => (·, s) <$> if late then call (R := Cell.Ans S) (Cell.own x) else look S ω x >>= fun
      | some k => call (R := Cell.Ans S) (Cell.base k x)
      | none => call (R := Cell.Ans S) (Cell.own x)
  | .ask k x, s => (·, s) <$> if late ∧ Shown S ω s x then look S ω x >>= fun k' =>
      if k' = some k then call (R := Cell.Ans S) (Cell.own x) else call (R := Cell.Ans S) (Cell.base k x)
    else call (R := Cell.Ans S) (Cell.base k x)
  | .test k x, s => (·, s) <$> if guard ∧ ¬ Shown S ω s x then pure false else (fun k' => decide (k' = some k)) <$> look S ω x
abbrev Caller := S.Ω → Prog (Call S) (Call.Reply S) Bool
def game (late guard : Bool) : Game S.Ω (Call.Reply S) Bool := .on (Cell.dist S)
  ((fun ω => (ω, ω, [])) <$> S.start.via fun z => call (R := Cell.Ans S) (Cell.other z))
  (fun x s => (fun y => (y.1, s.1, y.2)) <$> host S late guard s.1 x s.2) fun b _ => pure b
/-- The worlds are near, for a caller with at most n asks and tests. -/
def Near : Prop := ∀ (S : Setting) (μ : ℝ) (D : Caller S) (n : ℕ), 0 ≤ μ → S.Fits μ → (∀ ω, Law.Calls Call.counts (D ω) n) →
  (game S false false).chance D ≤ (game S true true).chance D + n * μ ∧
  (game S false false).chance D ≤ (game S false true).chance D + 2 * (n * μ)
end Graupel.Turns.Crew.Sealed
