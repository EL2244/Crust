import SeedEngine.Statement.Link

/-! # The engine on seeds: the tree of the link in any order

In the tree of `Statement.Link` each layer puts its new variable last, as in `proofs/seed-engine.md`. Here an *order* `pos` names its
place: the step from layer `k` to layer `k + 1` puts the new variable after the first `pos k` of the `k` old ones, or last if `pos k` is
larger than `k`. So *any order* means any place for the new variable. The old ones keep their order, and a sumcheck that changes it
from layer to layer is not covered. This file holds the tree in this form and the claims on its steps. Two further claims say that
the order `pos k = k` gives the tree of `Statement.Link`, and that `pos k = 0` gives step 6 of Algorithm 3 of `specs/seed-engine.md`
without its hash. The coins, the runs of leaves and the fill of that algorithm are not treated here. -/
noncomputable section
namespace SeedEngine
open Finset Function Classical Common
open scoped ENNReal

/-- The list `x` of length `k` with `b` put in after its first `pos k` entries, or at its end. -/
def putAt {A : Type} (pos : ℕ → ℕ) (x : List A) (b : A) : List A := x.insertIdx (min (pos x.length) x.length) b

section Tree
variable {K : Type} [CommRing K] (pos : ℕ → ℕ)

/-- The product of the `2^h` leaves below the node `x`. For `d` layers, `V_k` is `belowAt pos V (d - k)` on lists of `k` bits. -/
def belowAt (V : List Bool → K) : ℕ → List Bool → K
  | 0, x => V x
  | h + 1, x => belowAt V h (putAt pos x false) * belowAt V h (putAt pos x true)

namespace Stage

/-- The state after a part and its coin `z`. Inside a layer the part is `(t₁, t₂)`, and `c` becomes `t₀ + z t₁ + z² t₂` for
`t₀ = c + u_i (t₁ + t₂)`. At the end of a layer the part is `(A, B)`, `c` becomes `A + z (A + B)`, and `u` becomes `s` with `z` put in. -/
def stepAt (t : Stage K) (part : K × K) (z : K) : Stage K :=
  if t.Ends then ⟨putAt pos t.s z, [], part.1 + z * (part.1 + part.2)⟩
  else ⟨t.u, t.s ++ [z], t.c + t.u.getD t.s.length 0 * (part.1 + part.2) + z * part.1 + z ^ 2 * part.2⟩

/-- `Ṽ_{k+1}` at `(s, y)` with `b` put in, for the layer `k` of the state, in a tree of `d` layers. -/
def childAt (t : Stage K) (V : List Bool → K) (d : ℕ) (y : List K) (b : K) : K :=
  extend (putAt pos (t.s ++ y) b) (belowAt pos V (d - t.u.length - 1))

/-- The value that `c` should have. After the last layer it is the extension of the leaves at `u`. -/
def truthAt (t : Stage K) (V : List Bool → K) (d : ℕ) : K :=
  if t.u.length < d then
    extend (t.u.drop t.s.length) fun x => t.childAt pos V d (elements x) 0 * t.childAt pos V d (elements x) 1
  else extend t.u V

/-- The part that an honest dealer inputs. -/
def partAt (t : Stage K) (V : List Bool → K) (d : ℕ) : K × K :=
  if t.Ends then (t.childAt pos V d [] 0, t.childAt pos V d [] 1) else
    let a (X b : K) (x : List Bool) : K := t.childAt pos V d (X :: elements x) b
    (extend (t.u.drop (t.s.length + 1)) fun x => a 0 0 x * (a 0 1 x + a 1 1 x) + a 0 1 x * (a 0 0 x + a 1 0 x),
      extend (t.u.drop (t.s.length + 1)) fun x => (a 0 0 x + a 1 0 x) * (a 0 1 x + a 1 1 x))

/-- The state after `i` parts from the claim `c₀`. -/
def afterAt (c₀ : K) (part : ℕ → K × K) (z : ℕ → K) : ℕ → Stage K
  | 0 => ⟨[], [], c₀⟩
  | i + 1 => (afterAt c₀ part z i).stepAt pos (part i) (z i)
end Stage

/-- All own claims of a list hold: `A B = c` at the end of each layer, and `c` equals the extension of the leaves at the end. -/
def AcceptsAt (V : List Bool → K) (d : ℕ) (c₀ : K) (part : ℕ → K × K) (z : ℕ → K) : Prop :=
  (∀ i < parts d, (Stage.afterAt pos c₀ part z i).Ends → (part i).1 * (part i).2 = (Stage.afterAt pos c₀ part z i).c) ∧
  (Stage.afterAt pos c₀ part z (parts d)).c = extend (Stage.afterAt pos c₀ part z (parts d)).u V

/-- The index of a list of bits, with the lowest bit first. -/
def indexOf : List Bool → ℕ
  | [] => 0
  | b :: x => 2 * indexOf x + b.toNat

/-- The layers by index. For `d` layers and the leaves `T`, `V_k` is `layerOf T (d - k)`, so `V_k[n] = V_{k+1}[2n] V_{k+1}[2n + 1]`. -/
def layerOf (T : ℕ → K) : ℕ → ℕ → K
  | 0, n => T n
  | h + 1, n => layerOf T h (2 * n) * layerOf T h (2 * n + 1)

/-- The multilinear extension `Σ_n eq(u, n) T[n]` in characteristic 2, where entry `i` of `u` stands for bit `i` of `n`, both counted
from 0. -/
def extendIndex (u : List K) (T : ℕ → K) : K :=
  ∑ n ∈ range (2 ^ u.length), (∏ i ∈ range u.length, (1 + u.getD i 0 + (n.testBit i).toNat)) * T n
end Tree

/-- **The shape of the proof.** In any order the points `u` and `s` read the coins only, `d` layers take `d (d + 1) / 2` parts, and the
first true value is the product of all leaves. Inside a layer the honest part holds the coefficients of `X` and `X²` in
`Σ_x eq(u_{>i}, x) Ã(s, X, x) B̃(s, X, x)`, where `Ã` and `B̃` have 0 and 1 put in. -/
def TreeShapeAt : Prop := ∀ (K : Type) [CommRing K] [CharP K 2] (pos : ℕ → ℕ) (V : List Bool → K) (d : ℕ) (c₀ c₀' : K)
  (part part' : ℕ → K × K) (z : ℕ → K),
  (∀ i, (Stage.afterAt pos c₀ part z i).u = (Stage.afterAt pos c₀' part' z i).u ∧
    (Stage.afterAt pos c₀ part z i).s = (Stage.afterAt pos c₀' part' z i).s) ∧
  (∀ i < parts d, (Stage.afterAt pos c₀ part z i).u.length < d ∧
    (Stage.afterAt pos c₀ part z i).s.length ≤ (Stage.afterAt pos c₀ part z i).u.length) ∧
  ((Stage.afterAt pos c₀ part z (parts d)).u.length = d ∧ (Stage.afterAt pos c₀ part z (parts d)).s = []) ∧
  (Stage.afterAt pos c₀ part z 0).truthAt pos V d = ∏ x : List.Vector Bool d, V x.toList ∧
  ∀ t : Stage K, ¬ t.Ends → ∃ t₀, ∀ X,
    (extend (t.u.drop (t.s.length + 1)) fun x => t.childAt pos V d (X :: elements x) 0 * t.childAt pos V d (X :: elements x) 1) =
      t₀ + X * (t.partAt pos V d).1 + X ^ 2 * (t.partAt pos V d).2

/-- **An honest dealer passes.** In any order, if `c` is true, the honest part meets `A B = c` at the end of a layer, and the next `c` is
true for each coin. -/
def TreeCompleteAt : Prop := ∀ (K : Type) [CommRing K] [CharP K 2] (pos : ℕ → ℕ) (V : List Bool → K) (d : ℕ) (t : Stage K),
  t.u.length < d → t.s.length ≤ t.u.length → t.c = t.truthAt pos V d →
    (t.Ends → (t.partAt pos V d).1 * (t.partAt pos V d).2 = t.c) ∧
    ∀ z, (t.stepAt pos (t.partAt pos V d) z).c = (t.stepAt pos (t.partAt pos V d) z).truthAt pos V d

/-- **A step of the tree is sound.** In any order, if `c` is false, and the part meets `A B = c` at the end of a layer, a uniform coin
makes the next `c` true with chance at most `2 / |K|`. -/
def TreeSoundAt : Prop := ∀ (K : Type) [Field K] [CharP K 2] [Fintype K] (pos : ℕ → ℕ) (V : List Bool → K) (d : ℕ) (t : Stage K)
  (part : K × K), t.u.length < d → t.s.length ≤ t.u.length → t.c ≠ t.truthAt pos V d → (t.Ends → part.1 * part.2 = t.c) →
    mean (unif K) (fun z => ind ((t.stepAt pos part z).c = (t.stepAt pos part z).truthAt pos V d)) ≤ 2 / Fintype.card K

/-- **The new variable last.** The order `pos k = k` gives the tree of `Statement.Link`. -/
def OrderLast : Prop := ∀ (K : Type) [CommRing K] (pos : ℕ → ℕ), (∀ k, pos k = k) →
  belowAt (K := K) pos = below ∧ Stage.stepAt (K := K) pos = Stage.step ∧ Stage.childAt (K := K) pos = Stage.child ∧
  Stage.truthAt (K := K) pos = Stage.truth ∧ Stage.partAt (K := K) pos = Stage.part ∧
  Stage.afterAt (K := K) pos = Stage.after ∧ AcceptsAt (K := K) pos = Accepts

/-- **The new variable first.** The order `pos k = 0` gives the rule of step 6 in the specification. Let the leaves stand at their indices.
Then entry `i` of a list is bit `i` of its index, the nodes are the layers by index, and the extensions agree. `Ã` and `B̃` extend
`n ↦ V_{k+1}[2n]` and `n ↦ V_{k+1}[2n + 1]`. Inside a layer `c` becomes `c + (u_i + z) t₁ + (u_i + z²) t₂`, and at its end `u` becomes
`(z, s)`. -/
def OrderFirst : Prop := ∀ (K : Type) [CommRing K] [CharP K 2] (pos : ℕ → ℕ), (∀ k, pos k = 0) → ∀ (T : ℕ → K) (d : ℕ),
  let V : List Bool → K := fun x => T (indexOf x)
  (∀ (x : List Bool) (i : ℕ), (indexOf x).testBit i = x.getD i false) ∧
  (∀ h x, belowAt pos V h x = layerOf T h (indexOf x)) ∧
  (∀ u, extend u V = extendIndex u T) ∧
  (∀ (t : Stage K) (y : List K),
    t.childAt pos V d y 0 = extendIndex (t.s ++ y) (fun n => layerOf T (d - t.u.length - 1) (2 * n)) ∧
    t.childAt pos V d y 1 = extendIndex (t.s ++ y) fun n => layerOf T (d - t.u.length - 1) (2 * n + 1)) ∧
  ∀ (t : Stage K) (part : K × K) (z : K), t.stepAt pos part z =
    if t.Ends then ⟨z :: t.s, [], part.1 + z * (part.1 + part.2)⟩
    else ⟨t.u, t.s ++ [z], t.c + (t.u.getD t.s.length 0 + z) * part.1 + (t.u.getD t.s.length 0 + z ^ 2) * part.2⟩

end SeedEngine
