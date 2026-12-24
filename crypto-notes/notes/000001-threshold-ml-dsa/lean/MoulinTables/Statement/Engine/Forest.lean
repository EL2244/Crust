import Common.Prog

/-! # Digests of digests

A digest hashes a tag and a list of further digests. A *forest* writes down how a list of digests was formed. Whoever sees all calls of the hash can read
the forest back from the digests, unless two calls meet or a digest is guessed. A digest is noted only if all digests in its call were. -/
noncomputable section
namespace MoulinTables
open Common Function Classical

/-- A list of trees. Each has a tag and the trees below it. -/
inductive Forest (Tag : Type) | nil | cons (t : Tag) (below rest : Forest Tag)
namespace Forest
variable {Tag D Q : Type} {R : Q → Type}
/-- One tree. -/
def one (t : Tag) (below : Forest Tag := nil) : Forest Tag := cons t below nil
/-- Two lists, one after the other. -/
def both : Forest Tag → Forest Tag → Forest Tag | nil, g => g | cons t b r, g => cons t b (both r g)
/-- The digests of the trees, where `h` calls the hash. -/
def digests (h : Tag → List D → Prog Q R D) : Forest Tag → Prog Q R (List D)
  | nil => pure []
  | cons t b r => do let d ← h t (← digests h b); (d :: ·) <$> digests h r
variable (Tag D) in
/-- The trees of the digests that were seen. -/
abbrev Seen := D → Option (Tag × Forest Tag)
/-- The forest of a list of digests, if all were seen. -/
def Seen.read (k : Seen Tag D) (ds : List D) : Option (Forest Tag) := ds.foldr (fun d r => do let x ← k d; cons x.1 x.2 <$> r) (some nil)
/-- Notes the answer `d` to a call, if the digests in the call were seen. -/
def Seen.note (k : Seen Tag D) (t : Tag) (ds : List D) (d : D) : Seen Tag D := (k.read ds).elim k fun b => update k d (some (t, b))
end Forest

end MoulinTables
