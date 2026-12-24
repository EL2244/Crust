import Mathlib.LinearAlgebra.Lagrange

/-!
# Resharing by enrolled pads: the algebra of one deal

An old committee holds a key `s` as Shamir shares: old party `j` holds `f(x j)`, where `f` has
degree below `T` and `f(0) = s`. A new committee `K` is named with threshold `T'`, and a *base* `B`
of `T' - 1` of its members. Before the naming, each candidate `k` enrolled a one-time pad for each
old party `j`; its value is `v k j` (zero if `j` found the pad false, see `openPads`).

Old party `j` deals its share on the polynomial `h_j` of degree below `T'` through `(0, f(x j))`
and through `(y b, v b j)` for each base party `b` (`Committee.poly`). For each member `k` it posts the
offset `c_jk = Λ_k0 f(x j) + Σ_b Λ_kb v b j - v k j`, where `Λ_k0` and `Λ_kb` are the weights that
interpolate from the nodes `{0} ∪ B` to the point of `k` (`Committee.offset`; only the offsets outside the
base are posted, since they are zero on it). Any `T` valid deals `S` define the new sharing
`f' = Σ_{j ∈ S} L_j h_j`, where `L_j` are the Lagrange weights at 0 for the points of `S` (`newPoly`), and the
record of `k` holds the offset `Σ_{j ∈ S} L_j c_jk` (`newOffset`).

The claims are the algebra of Theorem 1 (a) of `proofs/enrolled-pads.md`, in its paragraph on the
new sharing, and of its rule Claim. The values of the pads are taken as given, and the offsets are
in their honest form. The claims say what `T` such deals give, and not that they come. Left out:
* that a valid deal has this form, except with the soundness error of that theorem;
* commitments, proofs, ciphertexts and the board;
* progress, which is Theorem 1 (b), and that all readers take one set `S`, which is Theorem 1 (c);
* the rule that refuses a deal whose open set has `T'` or more members.

A `Committee` may have as few as `T' - 1` members, too few to rebuild the key. `Rebuilds` asks for
`T'` of them.
-/

namespace Enrol

open Polynomial

variable {F P Q : Type*} [Field F] [DecidableEq P] [DecidableEq Q]

/-- The Lagrange weight of node `i` among the nodes `S` with points `pt`, at `z`: the value at `z` of the
polynomial of degree below `#S` that is 1 at `pt i` and 0 at the points of the other nodes. -/
noncomputable def weight {ι : Type*} [DecidableEq ι] (S : Finset ι) (pt : ι → F) (i : ι) (z : F) : F :=
  (Lagrange.basis S pt i).eval z

/-- A named committee with its base. -/
structure Committee (F Q : Type*) [Field F] where
  /-- the members of the new committee -/
  members : Finset Q
  /-- the point of each member -/
  y : Q → F
  y_inj : Set.InjOn y members
  y_ne : ∀ k ∈ members, y k ≠ 0
  /-- the new threshold -/
  T' : ℕ
  /-- the base: `T' - 1` members whose pads are their subshares -/
  B : Finset Q
  B_sub : B ⊆ members
  B_card : B.card + 1 = T'

/-- The nodes of a deal: the point 0, written `none`, and the base parties. -/
def nodes (B : Finset Q) : Finset (Option Q) := insert none (B.map Function.Embedding.some)

/-- The point of a node: 0, or the point of a base party. -/
def nodePt (y : Q → F) (o : Option Q) : F := o.elim 0 y

/-- The value of a node: the dealer's share at 0, and the pad of a base party at its point. -/
def nodeVal (a : F) (v : Q → F) (o : Option Q) : F := o.elim a v

namespace Committee

variable (com : Committee F Q)

/-- The polynomial `h` of a dealer with share `a` and pads `v`: the polynomial of degree below `T'` through
`(0, a)` and `(y b, v b)` for each base party `b`. -/
noncomputable def poly (a : F) (v : Q → F) : F[X] :=
  Lagrange.interpolate (nodes com.B) (nodePt com.y) (nodeVal a v)

/-- The offset that a dealer with share `a` and pads `v` posts for `k`:
`Λ_k0 a + Σ_{b ∈ B} Λ_kb v b - v k` (step 2 of the rule Deal). -/
noncomputable def offset (a : F) (v : Q → F) (k : Q) : F :=
  weight (nodes com.B) (nodePt com.y) none (com.y k) * a
    + ∑ b ∈ com.B, weight (nodes com.B) (nodePt com.y) (some b) (com.y k) * v b - v k

end Committee

/-- The Lagrange weight `L_j` at 0 of old party `j` among the dealers `S`. -/
noncomputable def lag (x : P → F) (S : Finset P) (j : P) : F := weight S x j 0

/-- The polynomial `h_j` that old party `j` deals from the sharing `f`, where `v k j` is the pad of `k` to `j`. -/
noncomputable def dealOf (com : Committee F Q) (x : P → F) (f : F[X]) (v : Q → P → F) (j : P) : F[X] :=
  com.poly (f.eval (x j)) (fun k => v k j)

/-- The offset `c_jk` that old party `j` posts for `k`. -/
noncomputable def offsetOf (com : Committee F Q) (x : P → F) (f : F[X]) (v : Q → P → F) (j : P) (k : Q) : F :=
  com.offset (f.eval (x j)) (fun k => v k j) k

/-- The new sharing `f' = Σ_{j ∈ S} L_j h_j` of the deals `S`. -/
noncomputable def newPoly (com : Committee F Q) (x : P → F) (S : Finset P) (f : F[X]) (v : Q → P → F) : F[X] :=
  ∑ j ∈ S, C (lag x S j) * dealOf com x f v j

/-- The offset `off'_k = Σ_{j ∈ S} L_j c_jk` in the record of new party `k`. -/
noncomputable def newOffset (com : Committee F Q) (x : P → F) (S : Finset P) (f : F[X]) (v : Q → P → F)
    (k : Q) : F :=
  ∑ j ∈ S, lag x S j * offsetOf com x f v j k

/-- The values of the pads when old party `j` puts the candidates `O j` into its open set: their pads
count as zero, and the others are the pads `p`. -/
def openPads (O : P → Finset Q) (p : Q → P → F) (k : Q) (j : P) : F := if k ∈ O j then 0 else p k j

/-- **The key arrives.** Let the old sharing `f` have degree below `T`, and let `S` hold at least `T`
old parties with distinct points. Then for pads of any values:
each `h_j` has degree below `T'` and passes through `(0, f(x j))` and the base pads;
each `h_j` takes the value `v k j + c_jk` at the point of every `k`, and `c_jb = 0` on the base;
the new sharing `f'` has degree below `T'` and `f'(0) = f(0)`;
the record offset is zero on the base, and `off'_k + Σ_{j ∈ S} L_j v k j = f'(y k)` for every `k`. -/
def Arrives : Prop :=
  ∀ (F P Q : Type) [Field F] [DecidableEq P] [DecidableEq Q] (com : Committee F Q) (x : P → F),
    Function.Injective x → ∀ (T : ℕ) (f : F[X]) (S : Finset P) (v : Q → P → F),
      f.degree < T → T ≤ S.card →
      (∀ j, (dealOf com x f v j).degree < com.T' ∧ (dealOf com x f v j).eval 0 = f.eval (x j) ∧
        ∀ b ∈ com.B, (dealOf com x f v j).eval (com.y b) = v b j) ∧
      (∀ j k, (dealOf com x f v j).eval (com.y k) = v k j + offsetOf com x f v j k) ∧
      (∀ j, ∀ b ∈ com.B, offsetOf com x f v j b = 0) ∧
      (newPoly com x S f v).degree < com.T' ∧
      (newPoly com x S f v).eval 0 = f.eval 0 ∧
      (∀ b ∈ com.B, newOffset com x S f v b = 0) ∧
      ∀ k, newOffset com x S f v k + ∑ j ∈ S, lag x S j * v k j = (newPoly com x S f v).eval (com.y k)

/-- **The key arrives, with open sets.** When each dealer `j` sets the pads of its open set `O j` to zero,
new party `k` gets its share `f'(y k)` from the record offset and its own pads to the dealers whose open
set it is not in: `off'_k + Σ_{j ∈ S, k ∉ O j} L_j p k j = f'(y k)`, and still `f'(0) = f(0)`. -/
def ArrivesOpen : Prop :=
  ∀ (F P Q : Type) [Field F] [DecidableEq P] [DecidableEq Q] (com : Committee F Q) (x : P → F),
    Function.Injective x → ∀ (T : ℕ) (f : F[X]) (S : Finset P) (O : P → Finset Q) (p : Q → P → F),
      f.degree < T → T ≤ S.card →
      (newPoly com x S f (openPads O p)).eval 0 = f.eval 0 ∧
      ∀ k, newOffset com x S f (openPads O p) k + ∑ j ∈ S.filter (fun j => k ∉ O j), lag x S j * p k j
        = (newPoly com x S f (openPads O p)).eval (com.y k)

/-- The share that new party `k` computes by the rule Claim: the record offset, plus its own pads to
the dealers whose open set it is not in. -/
noncomputable def claimed (com : Committee F Q) (x : P → F) (S : Finset P) (f : F[X]) (O : P → Finset Q)
    (p : Q → P → F) (k : Q) : F :=
  newOffset com x S f (openPads O p) k + ∑ j ∈ S.filter (fun j => k ∉ O j), lag x S j * p k j

/-- **A quorum rebuilds the key.** Let at least `T` old parties deal from a sharing `f` of degree below
`T`, with any pads and open sets. Then any `T'` or more members `K` interpolate the shares that they
claim to `f(0)`. -/
def Rebuilds : Prop :=
  ∀ (F P Q : Type) [Field F] [DecidableEq P] [DecidableEq Q] (com : Committee F Q) (x : P → F),
    Function.Injective x → ∀ (T : ℕ) (f : F[X]) (S : Finset P) (O : P → Finset Q) (p : Q → P → F),
      f.degree < T → T ≤ S.card → ∀ K ⊆ com.members, com.T' ≤ K.card →
        ∑ k ∈ K, weight K com.y k 0 * claimed com x S f O p k = f.eval 0

end Enrol
