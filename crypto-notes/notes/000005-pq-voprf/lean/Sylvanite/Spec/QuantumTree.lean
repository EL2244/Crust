import Sylvanite.Spec.QuantumThin
import Sylvanite.Spec.Math.Quantum.ChainSuites
/-! The extractor of the client proof that measures leaf and node hashes only. -/
namespace Sylvanite.Nizk
open Quantum
variable {St Msg Part Leaf X D : Type}

/-- Inputs of leaf and node hashes whose index fits the encoding. -/
abbrev Tree (Leaf D : Type) := (Fin (2 ^ 32) × Leaf) ⊕ (Fin (2 ^ 32) × D × D)
abbrev TreeR (Leaf D : Type) : Tree Leaf D → Type := fun _ => D

def treeOf : Q St Msg Leaf D → Option (Tree Leaf D)
  | .inl (.leaf i v) => if h : i < 2 ^ 32 then some (.inl (⟨i, h⟩, v)) else none
  | .inl (.node i a b) => if h : i < 2 ^ 32 then some (.inr (⟨i, h⟩, a, b)) else none
  | _ => none

/-- A view of the tree as a table of hashes. -/
def treeTab (p : Quantum.Part (TreeR Leaf D)) : HTab St Msg Leaf D :=
  fun q => (treeOf (.inl q)).bind p

/-- The round challenges of a proof. -/
def chalsM {m : Type → Type*} [Monad m] (O : Oracle m St Msg Leaf D X) (st : St)
    (π : Proof Msg Part D) : m (List X) := do
  let h₀ ← O.hash (.init st)
  let h₁ ← O.hash (.root h₀ π.rt)
  Prod.snd <$> Iop.replay O h₁ [] π.msgs

open Classical in
/-- It walks down from the root, interpolates the rows, reads the witness and tests its norms.
`pk` chooses when a digest has several preimages. -/
noncomputable def ClientCfg.thin {P : Params} {K : Type} [Field K] [Fintype K]
    [Algebra (ZMod P.q) K] (c : ClientCfg P K) (H : Hashes P) (pk : c.Picks) : (c.sys H).Thin where
  T := Tree (Nizk.Leaf (ZMod P.q) (TailA.Row c.nr c.e) c.η) Digest
  D := Digest
  Aux := List (Raw c.B)
  Tab := Fin c.nr → Fin c.k → ZMod P.q
  decT := Classical.decEq _
  src := treeOf
  val | .inl _, d => d | .inr _, _ => Classical.arbitrary (Raw c.B)
  aux := chalsM romOracle
  ext _ _ π xs p := (c.tail H).extW
    (resolve pk.1 pk.2 (treeTab (St := Unit) (Msg := Unit) p) c.logN π.rt) π.msgs xs
  fin st K W := if (Client.toWit (c.read W)).Short K st.h st.ct then some (Client.toWit (c.read W))
    else none

end Sylvanite.Nizk
