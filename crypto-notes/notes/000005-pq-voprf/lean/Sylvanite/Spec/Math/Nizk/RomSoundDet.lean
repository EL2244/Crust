import Sylvanite.Spec.Math.Nizk.Defs
import Sylvanite.Spec.Lemmas.Math.Merkle
/-! What a partial table of hash values determines: the committed leaves under a root. -/
namespace Sylvanite.Nizk
variable {St Msg Leaf D : Type}
/-- The digests that occur in a hash input. -/
def HQ.refs : HQ St Msg Leaf D → List D
  | .init _ => []
  | .root a b => [a, b]
  | .absorb _ h _ => [h]
  | .leaf _ _ => []
  | .node _ a b => [a, b]

abbrev HTab (St Msg Leaf D : Type) := HQ St Msg Leaf D → Option D

/-- The table holds the leaf `v` at position `i` and a path from it to `rt`. -/
def Opened (H : HTab St Msg Leaf D) (logN : ℕ) (rt : D) (i : ℕ) (v : Leaf) : Prop :=
  ∃ d, H (.leaf (2 ^ logN + i) v) = some d ∧
    Merkle.Path (fun j a b => H (.node j a b)) (2 ^ logN + i) d rt

open Classical in
/-- The leaves under the root `rt` that the table reveals. -/
noncomputable def committedIn (H : HTab St Msg Leaf D) (logN : ℕ) (rt : D) (i : ℕ) : Option Leaf :=
  if h : ∃ v, Opened H logN rt i v then some h.choose else none

end Sylvanite.Nizk
