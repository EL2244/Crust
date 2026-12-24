import Sylvanite.Spec.Math.Nizk.Client
import Sylvanite.Spec.Math.Nizk.RomSound
/-! The straight-line extractor of the client proof. It follows the oldest entries of the log. -/
namespace Sylvanite.Nizk

section
variable {St Msg Leaf D X : Type} [DecidableEq D]

/-- The children in the oldest entry for node `j` with digest `d`. -/
def firstNode (Λ : Log (Q St Msg Leaf D) (Ans St Msg Leaf D X)) (j : ℕ) (d : D) : Option (D × D) :=
  Λ.reverse.findSome? fun
    | ⟨.inl (.node i a b), d'⟩ => if i = j ∧ d' = d then some (a, b) else none
    | _ => none

def firstLeaf (Λ : Log (Q St Msg Leaf D) (Ans St Msg Leaf D X)) (j : ℕ) (d : D) : Option Leaf :=
  Λ.reverse.findSome? fun
    | ⟨.inl (.leaf i v), d'⟩ => if i = j ∧ d' = d then some v else none
    | _ => none

/-- The digest at heap index `j` below the root `rt`. -/
def digestAt (Λ : Log (Q St Msg Leaf D) (Ans St Msg Leaf D X)) (rt : D) (j : ℕ) : Option D :=
  if h : j ≤ 1 then some rt else
  ((digestAt Λ rt (j / 2)).bind (firstNode Λ (j / 2))).map fun ab => if j % 2 = 0 then ab.1 else ab.2
decreasing_by omega

/-- The leaves under `rt`, following the oldest entries. -/
def committedFirst (Λ : Log (Q St Msg Leaf D) (Ans St Msg Leaf D X)) (logN : ℕ) (rt : D) (i : ℕ) :
    Option Leaf :=
  (digestAt Λ rt (2 ^ logN + i)).bind (firstLeaf Λ (2 ^ logN + i))

end

namespace ClientCfg
variable {P : Params} {K : Type} [Field K] [Fintype K] [Algebra (ZMod P.q) K] {c : ClientCfg P K}
  {H : Hashes P}

open Classical in
variable (c) in
/-- The extractor on the whole table, following the oldest entries. -/
noncomputable def extFirst (L : (c.sys H).L) (st : ClSt H) (_ : P.FullKey) (π : (c.sys H).Proof) :
    P.ClWit :=
  Client.toWit (c.read ((c.tail H).extW (committedFirst L c.logN π.rt) π.msgs
    (@loggedChallenges _ _ _ _ _ _ (c.sys H).decQ L st π)))

end ClientCfg

end Sylvanite.Nizk
