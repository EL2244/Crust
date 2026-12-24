import Common.Oracle
import Ml87.Glaze.Common.Tools.Mean
-- A copy of `MoulinUnaided.Statement.ByParts`, cut to what is used here, with no constant changed.
/-! # A random oracle with long answers, drawn part by part

The value at a point is a family of independent parts. A table may draw the whole value at the first call, or it may draw
each part when it is first read. No program tells the two tables apart. So a reduction that keeps such a table draws one
part for a call that asks for one part. This file holds the two tables and this fact, on which the proofs for `Game/Statement/EngineParts` rest. The fact says nothing
on the size of a part, since one part is fair for every distribution. `OneDraw` in `Game/Statement/EngineParts` bounds the size. -/
noncomputable section
namespace MoulinUnaided.EngineWire.Parts
open Common Classical Function

/-- A value as a family of parts, with the distribution of each part. -/
structure Split (V : Type) : Type 1 where (ι : Type) (B : ι → Type) (e : V ≃ ((i : ι) → B i)) (β : (i : ι) → PMF (B i))
/-- Under `μ` each part has its distribution and is independent of the others: a fresh draw of one part changes nothing. -/
def Split.Fair {V : Type} (σ : Split V) (μ : PMF V) : Prop :=
  ∀ i, μ = (σ.β i).bind fun b => μ.map fun v => σ.e.symm (update (σ.e v) i b)
/-- Points, their values with the distributions `μ`, and their parts. -/
structure Shape : Type 1 where (X : Type) (V : X → Type) (μ : (x : X) → PMF (V x)) (σ : (x : X) → Split (V x))
variable (Λ : Shape)
/-- Read one part, read the whole value, or write it. -/
inductive Call | part (x : Λ.X) (i : (Λ.σ x).ι) | whole (x : Λ.X) | set (x : Λ.X) (v : Λ.V x)
abbrev Call.Ans : Call Λ → Type | .part x i => (Λ.σ x).B i | .whole x => Λ.V x | .set .. => Unit
abbrev Wholes := (x : Λ.X) → Option (Λ.V x)
abbrev Known := (x : Λ.X) → (i : (Λ.σ x).ι) → Option ((Λ.σ x).B i)
variable {Λ}
/-- The table that draws whole values. -/
def atOnce : (c : Call Λ) → Wholes Λ → PMF (c.Ans × Wholes Λ)
  | .part x i, T => ((T x).elim (Λ.μ x) .pure).map fun v => ((Λ.σ x).e v i, update T x (some v))
  | .whole x, T => ((T x).elim (Λ.μ x) .pure).map fun v => (v, update T x (some v))
  | .set x v, T => .pure ((), update T x (some v))
/-- The table that draws parts. A call for the whole value keeps the parts that are known and draws the others. -/
def byParts : (c : Call Λ) → Known Λ → PMF (c.Ans × Known Λ)
  | .part x i, t => ((t x i).elim ((Λ.σ x).β i) .pure).map fun b => (b, update t x (update (t x) i (some b)))
  | .whole x, t => (Λ.μ x).map fun v => let f i := (t x i).getD ((Λ.σ x).e v i); ((Λ.σ x).e.symm f, update t x fun i => some (f i))
  | .set x v, t => .pure ((), update t x fun i => some ((Λ.σ x).e v i))
/-- **No program tells the two tables apart.** -/
def Claim : Prop := ∀ (Λ : Shape) (α : Type) (A : Prog (Call Λ) (Call.Ans Λ) α), (∀ x, (Λ.σ x).Fair (Λ.μ x)) →
  (lawWith byParts A fun _ _ => none).map Prod.fst = (lawWith atOnce A fun _ => none).map Prod.fst
end MoulinUnaided.EngineWire.Parts
