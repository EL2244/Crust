import SeedEngine.Statement.Branches
import SeedEngine.Statement.Tree

/-! # The engine on seeds: the tree with the low bit first

The specification `specs/seed-engine.md` puts `V_k[n] = V_{k+1}[2n] V_{k+1}[2n + 1]` and gives coordinate `i` of a point to bit
`i - 1` of the index. So the bit that splits a node stands first, and the coin that ends a layer joins the point at its front, where
`Statement.Link` puts it at the end. This file states the test in this order, with the claims on an honest dealer and on hashed
coins. -/
noncomputable section
namespace SeedEngine
open Finset Function Classical Common
open scoped ENNReal

section Tree
variable {K : Type} [CommRing K]

/-- The state after a part and its coin. At the end of a layer `u` becomes `(z, s)`, and all else is as in `Stage.step`. -/
def Stage.turn (t : Stage K) (part : K × K) (z : K) : Stage K :=
  if t.Ends then ⟨z :: t.s, [], part.1 + z * (part.1 + part.2)⟩ else t.step part z

/-- The state after `i` parts from the claim `c₀`. -/
def Stage.turned (c₀ : K) (part : ℕ → K × K) (z : ℕ → K) : ℕ → Stage K
  | 0 => ⟨[], [], c₀⟩
  | i + 1 => (turned c₀ part z i).turn (part i) (z i)

/-- All own claims of a list hold: `A B = c` at the end of each layer, and `c` equals the extension of the leaves at the end. A
leaf is named by the bits of its index, low bit first. -/
def AcceptsTurned (V : List Bool → K) (d : ℕ) (c₀ : K) (part : ℕ → K × K) (z : ℕ → K) : Prop :=
  (∀ i < parts d, (Stage.turned c₀ part z i).Ends → (part i).1 * (part i).2 = (Stage.turned c₀ part z i).c) ∧
  (Stage.turned c₀ part z (parts d)).c = extend (Stage.turned c₀ part z (parts d)).u V

/-- The leaves of dealer `p` do not multiply to the first claim, and all own claims of its list hold in this order. -/
def Proving.FooledTurned {Name Dg View D : Type} (L : Proving Name Dg View D K) (x : Name) (g : Dg) (t : View) (p : D)
    (l : List ((K × K) × K)) : Prop :=
  l.length = parts (L.depth x p) ∧ ∏ y : List.Vector Bool (L.depth x p), L.leaves x g t p y.toList ≠ L.first x g t p ∧
    AcceptsTurned (L.leaves x g t p) (L.depth x p) (L.first x g t p) (fun i => L.mask x g p i + (l[i]?.map Prod.fst).getD 0)
      fun i => (l[i]?.map Prod.snd).getD 0
end Tree

/-- **This order is a case of `Statement.Tree`.** It is the order `pos k = 0`. -/
def TurnedFirst : Prop := ∀ (K : Type) [CommRing K] (pos : ℕ → ℕ), (∀ k, pos k = 0) →
  Stage.stepAt (K := K) pos = Stage.turn ∧ Stage.afterAt (K := K) pos = Stage.turned ∧ AcceptsAt (K := K) pos = AcceptsTurned

/-- **An honest dealer passes in this order.** There are parts, each a function of the earlier coins only, with which the product
of the leaves passes all own claims on all coins. -/
def TurnedComplete : Prop := ∀ (K : Type) [CommRing K] [CharP K 2] (V : List Bool → K) (d : ℕ),
  ∃ part : (ℕ → K) → ℕ → K × K, (∀ z z' i, (∀ j < i, z j = z' j) → part z i = part z' i) ∧
    ∀ z, AcceptsTurned V d (∏ x : List.Vector Bool d, V x.toList) (part z) z

/-- **The hashed coins of a batch, in this order.** The bound of `BatchHashed` holds for trees with the low bit first. -/
def TurnedHashed : Prop := ∀ (K : Type) [Field K] [CharP K 2] [Fintype K] (S : Calling (K × K)) (G : Rings)
  (F : Checking G S.Name S.Dg (S.Said K)), F.Ok → ∀ (L : Proving S.Name S.Dg (S.View G.Coins K) S.D K)
  (P : Prog S.Ask (S.Ans G.Coins K) (S.Name × List S.Str)) (Q : ℕ),
    (Calling.cheats F.Fooled L.FooledTurned P).Calls (fun _ => true) Q →
      (S.oracle G.Coins K).law (Calling.cheats F.Fooled L.FooledTurned P) True ≤
        Q * max (∑ c, (F.roots : ℝ≥0∞) / residues (G.Λ c)) (2 / Fintype.card K) + 2 * Q ^ 2 / Fintype.card S.Dg

end SeedEngine
