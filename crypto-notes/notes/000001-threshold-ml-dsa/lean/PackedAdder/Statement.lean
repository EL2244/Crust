import Packed.Statement
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Data.ZMod.Basic
import Mathlib.SetTheory.Cardinal.Finite

/-!
# The packed adder on transfers: condition (O) and the new masks of a gate

Three steps of the proof in proofs/nunatak-ot-engine.md: Lemma 1 (section 1),
step (E2) of parts (b) and (c), and the count under (O) that ends part (b) (section 5).

*Lemma 1.* A `Program` keeps what condition (O) reads: wires as sums over `GF(2)` of inputs, gates and
a public bit, owners, groups, graphs and the order of the outputs. `TreesMeetO` is the lemma, for any
family of trees, any placing of signers (a signer may stand at several leaves), any widths and both
forms of the carry at the root. `Adds` shows that on each run the sum wires add the numbers of the
leaves. `OneSigner` is the sentence on a single signer. `OneComponent` says that the gate of (O) has a
connected graph on its members in `H`, which is how part (b) joins (O) to (E2).

*Step (E2).* One gate, its members in `H`, one mask pair for each member and the pads between
members. All draws are uniform, so a chance is a count of draws, and "uniform on a set" reads: one
number `N > 0` of draws gives each element of the set, and none gives another value. `N` is chosen after
the set `J` and the graph, and before the values at the columns, the vectors `a_h` and the words `b_h`, so
it reads none of these. `MaskCoset`, `PadsReach` and `TupleCount` are the sentences of (E2) in their
order, `GateCount` is the number of all solutions, and `NewMasks` is the last sentence. `MaskBits` ties the
bits `λ` to the row `Λ`.

*The count under (O).* `CountUnderO` takes the new mask bits of all gates together, under the sums
that (E2) fixes and the output rows of (E3). It is stated on bits alone: by `NewMasks` each tuple of
bits with the right sums stands for one number of draws, by `MaskBits` later gates read a mask pair
only through its bits and columns (this needs exactly `P` given columns, as in proofs/nunatak-ot-engine.md), and by
`SameComponents` both counts speak of the same components. It has three premises: the sum at a gate
reads only the bits of gates that this gate reads, the values `t` of (E3) are constants, and all
solutions of (E2) give an output one sum (`Truth`). The proof takes the first two from (E1) to (E3) and the third from (G4), by which this sum is the true one on a good past.

What a reader must accept as modelling:
* A wire has the same summands in all slots, so slots are left out of a program and `Adds` speaks of
  one slot. A term that stands twice in a sum cancels and owns nothing. Early and late inputs are not
  told apart, since (O) does not read this.
* A `Program` does not bar cycles, and a public bit may read any output. On a program with a cycle (O)
  gives no count and `Adds` may be void, since no run need exist. `CountUnderO` asks that no gate reads
  itself, and the witness `design` is a circuit with a run on each input.
* The equation of a member has the form of Lemma 2. All pads and mask pairs are jointly uniform and
  apart from the past, which rests on ideal transfers and channels.
* A `Past` holds constants. That `b_h` lies in `C²` needs near partners (G2). That the past fixes `a_h` needs
  errors at tested positions inside `J` alone (G3). That it fixes `b_h` on `J` is (E0), and neither reads
  the pairs or pads of this gate since each serves once. Cheaters enter through these constants
  alone. The columns `J` are fixed before the rows are drawn.

Not in Lean: Lemma 2; the step from rows, pads and a real past to the equations on bits; the steps
from (G1), (G2) and (G4) to `Truth` with the true sums, and from true sums to "the values give the outputs of the past"; the
product of these counts with those of the other steps (E0) to (E8); and parts (a) to (e) of the
theorem as a whole. No adversary and no secret value occurs in the counts, and no game plays the
batch.
-/

namespace PackedAdder

open Polynomial Finset Packed
open scoped symmDiff

/-- The graph that joins `i ∈ A` to `j ∈ B`, `i ≠ j`. -/
def joins {V : Type} (A B : Finset V) : SimpleGraph V :=
  SimpleGraph.fromRel fun i j => i ∈ A ∧ j ∈ B

/-! ## Programs and condition (O) -/

/-- A wire is a sum of inputs (named in `I`), gates (named in `G`) and a public bit, which may read
the `m` outputs. -/
structure Wire (I G : Type) (m : ℕ) where
  inputs : Finset I
  gates : Finset G
  pub : (Fin m → ZMod 2) → ZMod 2

namespace Wire

variable {I G : Type} {m : ℕ}

/-- Sums are over `GF(2)`: a term that stands in both wires cancels. -/
instance [DecidableEq I] [DecidableEq G] : Add (Wire I G m) :=
  ⟨fun w w' => ⟨w.inputs ∆ w'.inputs, w.gates ∆ w'.gates, w.pub + w'.pub⟩⟩

/-- The sum of the inputs in `s`. -/
def ofInputs (s : Finset I) : Wire I G m := ⟨s, ∅, 0⟩

/-- The gate `l`. -/
def ofGate (l : G) : Wire I G m := ⟨∅, {l}, 0⟩

/-- The public bit `o ⊕ 1`, for the output `o` with number `k`. -/
def bar (k : Fin m) : Wire I G m := ⟨∅, ∅, fun o => o k + 1⟩

/-- The owners of a wire: the owner of each input and the group of each gate in its sum. -/
def owners {S : Type} [DecidableEq S] (owner : I → S) (group : G → Finset S) (w : Wire I G m) :
    Finset S :=
  w.inputs.image owner ∪ w.gates.biUnion group

/-- The bit on a wire in one slot, for bits `x` on inputs, `g` on gates and `o` on outputs. -/
def value (w : Wire I G m) (x : I → ZMod 2) (g : G → ZMod 2) (o : Fin m → ZMod 2) : ZMod 2 :=
  ∑ a ∈ w.inputs, x a + ∑ l ∈ w.gates, g l + w.pub o

end Wire

/-- A program over signers `S`: each input has an owner, each gate has two operands and a group that
holds their owners, and `m` wires open, in the order of their numbers. -/
structure Program (S I G : Type) [DecidableEq S] (m : ℕ) where
  owner : I → S
  left : G → Wire I G m
  right : G → Wire I G m
  group : G → Finset S
  holds : ∀ l, (left l).owners owner group ∪ (right l).owners owner group ⊆ group l
  out : Fin m → Wire I G m

namespace Program

variable {S I G : Type} [DecidableEq S] {m : ℕ} (p : Program S I G m)

/-- The owners of a wire of the program. -/
def owners (w : Wire I G m) : Finset S := w.owners p.owner p.group

/-- `p.Reads l' l`: the gate `l'` reads the gate `l` through operands, over one gate or more. -/
def Reads : G → G → Prop :=
  Relation.TransGen fun l' l => l ∈ (p.left l').gates ∨ l ∈ (p.right l').gates

/-- The edges of the graph of `l` whose two ends lie in `H`. -/
def graph (l : G) (H : Finset S) : SimpleGraph S :=
  joins (p.owners (p.left l) ∩ H) (p.owners (p.right l) ∩ H)

/-- The same graph on the members `H ∩ G_l` alone, as (E2) reads it. -/
def inner (l : G) (H : Finset S) : SimpleGraph ↥(p.group l ∩ H) :=
  joins ((p.owners (p.left l)).subtype (· ∈ p.group l ∩ H))
    ((p.owners (p.right l)).subtype (· ∈ p.group l ∩ H))

/-- The gate `l` is a summand of output `k` and meets (i), (ii) and (iii) of condition (O). -/
structure Serves (H : Finset S) (k : Fin m) (l : G) : Prop where
  summand : l ∈ (p.out k).gates
  /-- (i) The owners in `H` lie in the group of `l`. -/
  within : p.owners (p.out k) ∩ H ⊆ p.group l
  /-- (i) Edges inside `H` connect them. -/
  joined : ∀ i ∈ p.owners (p.out k) ∩ H, ∀ j ∈ p.owners (p.out k) ∩ H, (p.graph l H).Reachable i j
  /-- (ii) No other summand of this output reads `l`. -/
  unread : ∀ l' ∈ (p.out k).gates, l' ≠ l → ¬ p.Reads l' l
  /-- (iii) No summand of an earlier output is `l` or reads it. -/
  fresh : ∀ k' < k, ∀ l' ∈ (p.out k').gates, l' ≠ l ∧ ¬ p.Reads l' l

/-- **Condition (O)** for the set `H`. -/
def MeetsO (H : Finset S) : Prop :=
  ∀ k, 2 ≤ (p.owners (p.out k) ∩ H).card → ∃ l, p.Serves H k l

/-- The bits `g` on gates and `o` on outputs are those that the inputs `x` give. -/
structure Run (x : I → ZMod 2) (g : G → ZMod 2) (o : Fin m → ZMod 2) : Prop where
  gate : ∀ l, g l = (p.left l).value x g o * (p.right l).value x g o
  out : ∀ k, o k = (p.out k).value x g o

end Program

/-! ## Trees of ripple adders -/

/-- A binary tree of adders. A leaf names its signer and the input that holds each bit of its
number. A node names the gate at each place. -/
inductive AdderTree (S I G : Type) where
  | leaf (signer : S) (bit : ℕ → I)
  | node (gate : ℕ → G) (left right : AdderTree S I G)

section Adder

variable {S I G : Type} [DecidableEq S] [DecidableEq I] [DecidableEq G] {m : ℕ}

/-- The carry into place `i` of a node with these gates. The first carry is zero. The carry out of
place `i` is `β ⊕ (x ⊕ β)(y ⊕ β)`, where the product is the gate at place `i`. Here `β` is the carry
into place `i`, or `o ⊕ 1` if `short i` names an output `o`. -/
def carry (gate : ℕ → G) (short : ℕ → Option (Fin m)) : ℕ → Wire I G m
  | 0 => .ofInputs ∅
  | i + 1 => (short i).elim (carry gate short i) .bar + .ofGate (gate i)

/-- The wire `β` at place `i`, which both operands of the gate add. -/
def base (gate : ℕ → G) (short : ℕ → Option (Fin m)) (i : ℕ) : Wire I G m :=
  (short i).elim (carry gate short i) .bar

/-- No place takes the second form of the carry. -/
def full : ℕ → Option (Fin m) := fun _ => none

namespace AdderTree

/-- The signers below a node. -/
def signers : AdderTree S I G → Finset S
  | leaf s _ => {s}
  | node _ l r => l.signers ∪ r.signers

/-- The inputs of the leaves at place `i`. -/
def bits (i : ℕ) : AdderTree S I G → List I
  | leaf _ bit => [bit i]
  | node _ l r => l.bits i ++ r.bits i

/-- The gates of a tree that adds modulo `2^n`: places `0` to `n - 2` of each node. -/
def gates (n : ℕ) : AdderTree S I G → List G
  | leaf _ _ => []
  | node gate l r => (List.range (n - 1)).map gate ++ (l.gates n ++ r.gates n)

/-- The sum bit `x ⊕ y ⊕ γ` at place `i` of the root. Only the root reads `short`. -/
def sum : AdderTree S I G → (ℕ → Option (Fin m)) → ℕ → Wire I G m
  | leaf _ bit, _, i => .ofInputs {bit i}
  | node gate l r, short, i => l.sum full i + r.sum full i + carry gate short i

/-- The program holds the tree, modulo `2^n`: the signer of a leaf owns all bits of its number, each
gate multiplies `x ⊕ β` by `y ⊕ β` for the sum bits `x, y` of the two halves, and its group is the set
of signers below its node. -/
def Wired (p : Program S I G m) (n : ℕ) : AdderTree S I G → (ℕ → Option (Fin m)) → Prop
  | leaf s bit, _ => ∀ i < n, p.owner (bit i) = s
  | node gate l r, short => l.Wired p n full ∧ r.Wired p n full ∧ ∀ i, i + 1 < n →
      p.left (gate i) = l.sum full i + base gate short i ∧
      p.right (gate i) = r.sum full i + base gate short i ∧
      p.group (gate i) = l.signers ∪ r.signers

/-- The sum of the numbers of `n` bits at the leaves, over the integers. -/
def total (n : ℕ) (x : I → ZMod 2) : AdderTree S I G → ℕ
  | leaf _ bit => ∑ i ∈ range n, (x (bit i)).val * 2 ^ i
  | node _ l r => l.total n x + r.total n x

end AdderTree

/-- Trees named in `T`. Tree `τ` adds modulo `2^(width τ)`, and `short τ` says where its root takes
the second form of the carry. `place k` is the tree and the place of output `k`, if it has one. -/
structure Forest (S I G T : Type) (m : ℕ) where
  tree : T → AdderTree S I G
  width : T → ℕ
  short : T → ℕ → Option (Fin m)
  place : Fin m → Option (T × ℕ)

namespace Forest

variable {T : Type} (f : Forest S I G T m) (p : Program S I G m)

/-- The program holds each tree, and the second form stands only above an output `o = x ⊕ y ⊕ γ`. -/
def Wired : Prop :=
  ∀ τ, (f.tree τ).Wired p (f.width τ) (f.short τ) ∧
    ∀ i k, f.short τ i = some k → p.out k = (f.tree τ).sum (f.short τ) i

/-- At each place the inputs of the leaves of a tree are distinct, each node and place has a gate of
its own, and two trees share no gate. -/
def Apart : Prop :=
  (∀ τ, ∀ i < f.width τ, ((f.tree τ).bits i).Nodup) ∧ (∀ τ, ((f.tree τ).gates (f.width τ)).Nodup) ∧
    ∀ τ τ', τ ≠ τ' → ((f.tree τ).gates (f.width τ)).Disjoint ((f.tree τ').gates (f.width τ'))

/-- An output has one owner at most, or it is a sum bit of a root at a place from `low` on, plus any
inputs of signers at the leaves of this tree. -/
def Outputs (low : ℕ) : Prop :=
  ∀ k, match f.place k with
    | none => (p.owners (p.out k)).card ≤ 1
    | some (τ, i) => low ≤ i ∧ i < f.width τ ∧ ∃ s : Finset I,
        (∀ a ∈ s, p.owner a ∈ (f.tree τ).signers) ∧
        p.out k = (f.tree τ).sum (f.short τ) i + .ofInputs s

/-- The outputs of one tree open from the lowest place up. -/
def Upward : Prop :=
  ∀ k k' τ i i', k < k' → f.place k = some (τ, i) → f.place k' = some (τ, i') → i < i'

end Forest

end Adder

/-- **Lemma 1.** Trees of ripple adders, with outputs at places `≥ 1`, meet (O) for each `H`. -/
def TreesMeetO : Prop :=
  ∀ (S I G T : Type) [DecidableEq S] [DecidableEq I] [DecidableEq G] (m : ℕ) (p : Program S I G m)
    (f : Forest S I G T m), f.Wired p → f.Apart → f.Outputs p 1 → f.Upward → ∀ H, p.MeetsO H

/-- **The trees add.** On each run, under both forms of the carry, the sum bit of a root at place
`i` is bit `i` of the sum of the numbers at its leaves. An output is this bit plus its further inputs. -/
def Adds : Prop :=
  ∀ (S I G T : Type) [DecidableEq S] [DecidableEq I] [DecidableEq G] (m : ℕ) (p : Program S I G m)
    (f : Forest S I G T m), f.Wired p → ∀ x g o, p.Run x g o → ∀ τ, ∀ i < f.width τ,
      ((f.tree τ).sum (f.short τ) i).value x g o = (((f.tree τ).total (f.width τ) x / 2 ^ i : ℕ) : ZMod 2)

/-- **A single signer** meets (O) in every program, since (O) asks only of outputs with two owners in
`H`. -/
def OneSigner : Prop :=
  ∀ (S I G : Type) [DecidableEq S] (m : ℕ) (p : Program S I G m) (h : S), p.MeetsO {h}

/-- **From (O) to (E2).** Let `l` serve an output with an owner in `H`. Then the members of `H ∩ G_l`
are the owners of this output in `H`, and the graph of `l` on them has one component. -/
def OneComponent : Prop :=
  ∀ (S I G : Type) [DecidableEq S] (m : ℕ) (p : Program S I G m) (H : Finset S) (k : Fin m) (l : G),
    p.Serves H k l → (p.owners (p.out k) ∩ H).Nonempty →
      p.group l ∩ H = p.owners (p.out k) ∩ H ∧ (p.inner l H).Connected

/-- **The components agree.** A member reaches members alone, and two members are connected in the
graph on `H ∩ G_l` just if edges inside `H` connect them. -/
def SameComponents : Prop :=
  ∀ (S I G : Type) [DecidableEq S] (m : ℕ) (p : Program S I G m) (H : Finset S) (l : G)
    (i : ↥(p.group l ∩ H)) (j : S),
      (p.graph l H).Reachable i j ↔ ∃ hj : j ∈ p.group l ∩ H, (p.inner l H).Reachable i ⟨j, hj⟩

/-! ## Step (E2) -/

/-- The codes (`Packing`), the element `x` of a mask pair with `n` bit rows, and the maps `φ, φ'` for
`κ` bits in an element. The engine of proofs/nunatak-ot.md takes `n = 17`, `κ = 7` or `n = 15`, `κ = 6`. -/
structure Layout (F : Type) [Field F] (n κ K M P : ℕ) extends Packing F K M P where
  x : F
  φ : (Fin κ → ZMod 2) →+ F
  φ' : F →+ (Fin κ → ZMod 2)

/-- The rows of a mask pair, each by its `K + P` coefficients: `n` bit rows and two free rows. -/
abbrev Pair (F : Type) (n K P : ℕ) := Fin n ⊕ Fin 2 → Fin (K + P) → F

/-- Values of the rows of a mask pair at the columns `J`. -/
abbrev Given (F : Type) (n : ℕ) {M : ℕ} (J : Finset (Fin M)) := Fin n ⊕ Fin 2 → J → F

namespace Layout

variable {F : Type} [Field F] {n κ K M P : ℕ} (L : Layout F n κ K M P)

/-- `φ'(φ(u) φ(v)) = u ∧ v`. -/
def Embeds : Prop := ∀ u v, L.φ' (L.φ u * L.φ v) = u * v

/-- The powers `1, x, …, x^(n-1)` are a basis of `F` over `GF(2)`: each element is the sum of just one
set of them. -/
def Basis : Prop := ∀ y : F, ∃! s : Finset (Fin n), ∑ i ∈ s, L.x ^ (i : ℕ) = y

/-- What (E2) reads of a sound layout and of the given columns `J`. The bound `room` follows there
from `1 ≤ D ≤ M - 2(K + P) + 2`. It makes a word of `C²` follow from its `M` values. -/
structure Sound (J : Finset (Fin M)) : Prop where
  embeds : L.Embeds
  basis : L.Basis
  pos : 0 < P
  free : P ≤ K + 1
  room : 2 * (K + P) - 1 ≤ M
  given : J.card ≤ P

/-- The secrets of the bit rows are bits. -/
def IsPair (c : Pair F n K P) : Prop :=
  ∀ i k, L.secrets (c (.inl i)) k = 0 ∨ L.secrets (c (.inl i)) k = 1

/-- `R = ∑ x^i row_i + Z (R₁ + X^(P-1) R₂)`. -/
noncomputable def R (c : Pair F n K P) : F[X] :=
  L.mask (∑ i : Fin n, C (L.x ^ (i : ℕ)) * rowOf (c (.inl i))) (rowOf (c (.inr 0))) (rowOf (c (.inr 1)))

/-- `Λ = ∑ φ(φ'(x^i)) row_i`, the new mask row. -/
noncomputable def Λ (c : Pair F n K P) : F[X] :=
  ∑ i : Fin n, C (L.φ (L.φ' (L.x ^ (i : ℕ)))) * rowOf (c (.inl i))

/-- The new mask bits `λ = φ'(secrets of R)`, with `κ` bits at each secret point. -/
noncomputable def bits (c : Pair F n K P) (k : Fin K) : Fin κ → ZMod 2 :=
  L.φ' ((L.R c).eval (L.sec k))

/-- The values of a word at all `M` positions. -/
noncomputable def values (w : F[X]) (j : Fin M) : F := w.eval (L.pt j)

/-- The values of a word at the columns `J`. -/
noncomputable def on (J : Finset (Fin M)) (w : F[X]) (j : J) : F := w.eval (L.pt j)

/-- The columns of a mask pair at `J`. -/
noncomputable def columns (J : Finset (Fin M)) (c : Pair F n K P) : Given F n J :=
  fun r => L.on J (rowOf (c r))

/-- The values of `R` at `J` that the columns `v` fix. -/
noncomputable def fixed {J : Finset (Fin M)} (v : Given F n J) (j : J) : F :=
  ∑ i : Fin n, L.x ^ (i : ℕ) * v (.inl i) j
    + L.zero.eval (L.pt j) * (v (.inr 0) j + L.pt j ^ (P - 1) * v (.inr 1) j)

/-- The words of `C²` with the values `u` on `J`: a coset of `𝒵 = L.coset J 0`. -/
def coset (J : Finset (Fin M)) (u : J → F) : Set F[X] :=
  {w | w.degree < (2 * (K + P) - 1 : ℕ) ∧ L.on J w = u}

end Layout

section Members

variable {V W : Type} [Fintype V] [AddCommMonoid W]

/-- The pad `π h h'` is free if `h ∈ A`, `h' ∈ B` and `h ≠ h'`, and zero otherwise. -/
def IsPads (A B : Finset V) (π : V → V → W) : Prop :=
  ∀ h h', ¬ (h ∈ A ∧ h' ∈ B ∧ h ≠ h') → π h h' = 0

/-- The pads in the equation of `h`. -/
def padSum (π : V → V → W) (h : V) : W := ∑ h', (π h h' + π h' h)

open Classical in
/-- The members of a component `Γ` of the graph. -/
noncomputable def members {A B : Finset V} (Γ : (joins A B).ConnectedComponent) : Finset V :=
  univ.filter fun h => h ∈ Γ.supp

end Members

/-- What stands when the equations of one gate are solved, for its members `V = H ∩ G_l`: the given
columns `v h` of each mask pair, the vectors `a h` that the past fixes, and the words `b h` of `C²` in
solved rows. -/
structure Past (F V : Type) [Field F] (n K M P : ℕ) (J : Finset (Fin M)) where
  v : V → Given F n J
  a : V → Fin M → F
  b : V → F[X]
  b_degree : ∀ h, (b h).degree < (2 * (K + P) - 1 : ℕ)

namespace Past

variable {F V : Type} [Field F] [Fintype V] {n κ K M P : ℕ} {J : Finset (Fin M)}
  (q : Past F V n K M P J) (L : Layout F n κ K M P)

/-- The mask pairs `d.1` and the pads `d.2` meet the given columns and the equation
`R_h + ∑ (π_hh' + π_h'h) = a_h + b_h` of each member, at all `M` positions. -/
def Solves (A B : Finset V) (d : (V → Pair F n K P) × (V → V → Fin M → F)) : Prop :=
  (∀ h, L.IsPair (d.1 h) ∧ L.columns J (d.1 h) = q.v h) ∧ IsPads A B d.2 ∧
    ∀ h, L.values (L.R (d.1 h)) + padSum d.2 h = q.a h + L.values (q.b h)

/-- The sum of the `a_h` over the set `Γ` is the word `w` of `C²`, and it fits the columns. This reads
the `b_h` on `J` alone. -/
def Fits (Γ : Finset V) (w : F[X]) : Prop :=
  L.values w = ∑ h ∈ Γ, q.a h ∧ w ∈ L.coset J (∑ h ∈ Γ, (L.fixed (q.v h) + L.on J (q.b h)))

end Past

/-- **The bits under `Λ`.** `Λ` is a row of `C` with the secrets `φ(λ)`. With `P` given columns, the
columns and `λ` fix `Λ`. -/
def MaskBits : Prop :=
  ∀ (F : Type) [Field F] (n κ K M P : ℕ) (L : Layout F n κ K M P) (c : Pair F n K P),
    L.IsPair c → (L.Λ c).degree < (K + P : ℕ) ∧ (∀ k, (L.Λ c).eval (L.sec k) = L.φ (L.bits c k)) ∧
      ∀ (J : Finset (Fin M)) (c' : Pair F n K P), J.card = P → L.IsPair c' →
        L.columns J c = L.columns J c' → L.bits c = L.bits c' → L.Λ c = L.Λ c'

open Classical in
/-- `R` is uniform on the coset of `𝒵` that the columns fix. -/
def MaskCosetAt {F : Type} [Field F] [Fintype F] {n κ K M P : ℕ} (L : Layout F n κ K M P)
    (J : Finset (Fin M)) : Prop :=
  ∃ N, 0 < N ∧ ∀ (v : Given F n J) (w : F[X]),
    (univ.filter fun c => L.IsPair c ∧ L.columns J c = v ∧ L.R c = w).card
      = if w ∈ L.coset J (L.fixed v) then N else 0

/-- **The mask is uniform on a coset.** -/
def MaskCoset : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] [CharP F 2] (n κ K M P : ℕ) (L : Layout F n κ K M P)
    (J : Finset (Fin M)), L.Sound J → MaskCosetAt L J

open Classical in
/-- **The pads** reach equally often each tuple of vectors that adds to zero on each component, and
no other tuple. So the equations hold for some pads just if `∑ R_h = ∑ (a_h + b_h)` on each
component. -/
def PadsReach : Prop :=
  ∀ (F V : Type) [Field F] [Fintype F] [CharP F 2] [Fintype V] (M : ℕ) (A B : Finset V),
    ∃ N, 0 < N ∧ ∀ y : V → Fin M → F,
      (univ.filter fun π => IsPads A B π ∧ padSum π = y).card
        = if ∀ Γ : (joins A B).ConnectedComponent, ∑ h ∈ members Γ, y h = 0 then N else 0

open Classical in
/-- **The tuples of masks on one component,** whose members are here all of `V`. The tuples `(R_h)` in
the cosets of the members with `∑ R_h = ∑ (a_h + b_h)` number `|𝒵|^(|V| - 1)` if the sum of the `a_h`
fits the columns, and zero otherwise. `𝒵` is finite. -/
def TupleCount : Prop :=
  ∀ (F V : Type) [Field F] [Fintype F] [CharP F 2] [Fintype V] [Nonempty V] (n κ K M P : ℕ)
    (L : Layout F n κ K M P) (J : Finset (Fin M)) (q : Past F V n K M P J), L.Sound J →
      (L.coset J 0).Finite ∧
      Nat.card {r : V → F[X] // (∀ h, r h ∈ L.coset J (L.fixed (q.v h))) ∧
          ∑ h, L.values (r h) = ∑ h, (q.a h + L.values (q.b h))}
        = if ∃ w, q.Fits L univ w then Nat.card (L.coset J 0) ^ (Fintype.card V - 1) else 0

open Classical in
/-- **The number of solutions** of the equations of a gate is one number if the sum of the `a_h`
fits the columns on each component, and zero otherwise. -/
def GateCount : Prop :=
  ∀ (F V : Type) [Field F] [Fintype F] [CharP F 2] [Fintype V] (n κ K M P : ℕ)
    (L : Layout F n κ K M P) (J : Finset (Fin M)) (A B : Finset V), L.Sound J →
      ∃ N, 0 < N ∧ ∀ q : Past F V n K M P J,
        (univ.filter (q.Solves L A B)).card
          = if ∀ Γ : (joins A B).ConnectedComponent, ∃ w, q.Fits L (members Γ) w then N else 0

open Classical in
/-- Where the sums fit, by words `w Γ`, the new mask bits are uniform among the tuples whose sum on
each component `Γ` is `φ'` of the secrets of `w Γ + ∑ b_h`. -/
def NewMasksAt {F V : Type} [Field F] [Fintype F] [Fintype V] {n κ K M P : ℕ}
    (L : Layout F n κ K M P) (J : Finset (Fin M)) (A B : Finset V) : Prop :=
  ∃ N, 0 < N ∧ ∀ (q : Past F V n K M P J) (w : (joins A B).ConnectedComponent → F[X]),
    (∀ Γ, q.Fits L (members Γ) (w Γ)) → ∀ lam : V → Fin K → Fin κ → ZMod 2,
      (univ.filter fun d => q.Solves L A B d ∧ ∀ h, L.bits (d.1 h) = lam h).card
        = if ∀ Γ k, ∑ h ∈ members Γ, lam h k
            = L.φ' ((w Γ + ∑ h ∈ members Γ, q.b h).eval (L.sec k)) then N else 0

/-- **The new mask bits are uniform among the tuples with one sum on each component.** -/
def NewMasks : Prop :=
  ∀ (F V : Type) [Field F] [Fintype F] [CharP F 2] [Fintype V] (n κ K M P : ℕ)
    (L : Layout F n κ K M P) (J : Finset (Fin M)) (A B : Finset V), L.Sound J → NewMasksAt L J A B

/-! ## The count under (O) -/

/-- The equations of part (b) on the new mask bits `lam l h` of the members `h ∈ H ∩ G_l`, with values in
`W`. By (E2) their sum on a component `Γ` of the graph of `l` is a value `σ l lam Γ` that reads only
the bits of gates which `l` reads. By (E3) the bits of an owner `h` on the summands of output `k` add
up to a value `t k h`, the sent value less the masks of its inputs. -/
structure System {S I G : Type} [DecidableEq S] {m : ℕ} (p : Program S I G m) (H : Finset S)
    (W : Type) where
  σ : (l : G) → (G → S → W) → (p.graph l H).ConnectedComponent → W
  σ_reads : ∀ l lam lam', (∀ l', p.Reads l l' → lam l' = lam' l') → σ l lam = σ l lam'
  t : Fin m → S → W

namespace System

variable {S I G W : Type} [DecidableEq S] [Fintype S] [AddCommGroup W] {m : ℕ}
  {p : Program S I G m} {H : Finset S} (y : System p H W)

/-- The bits meet (E2) at the gate `l`. A signer outside `H ∩ G_l` has the value zero. -/
def Gate (lam : G → S → W) (l : G) : Prop :=
  (∀ h ∉ p.group l ∩ H, lam l h = 0) ∧ ∀ h ∈ p.group l ∩ H,
    ∑ h' ∈ members ((p.graph l H).connectedComponentMk h), lam l h'
      = y.σ l lam ((p.graph l H).connectedComponentMk h)

/-- The bits meet (E3) at output `k`. -/
def Row (lam : G → S → W) (k : Fin m) : Prop :=
  ∀ h ∈ p.owners (p.out k) ∩ H, ∑ l ∈ (p.out k).gates, lam l h = y.t k h

/-- What (G4) gives on a good past: on each solution of (E2), the bits of `H` on the summands of output `k` have the
same sum `τ k`. -/
def Truth (τ : Fin m → W) : Prop :=
  ∀ lam, (∀ l, y.Gate lam l) → ∀ k,
    ∑ h ∈ p.owners (p.out k) ∩ H, ∑ l ∈ (p.out k).gates, lam l h = τ k

end System

open Classical in
/-- The solutions of (E2) and (E3) number `c > 0` if the values `t` have the sums `τ`,
and zero otherwise. The number `c` reads neither `σ` nor `t`. -/
def CountAt {S I G : Type} [DecidableEq S] [Fintype S] [Fintype G] {m : ℕ} (p : Program S I G m)
    (H : Finset S) (W : Type) [AddCommGroup W] [Fintype W] : Prop :=
  ∃ c, 0 < c ∧ ∀ (y : System p H W) (τ : Fin m → W), y.Truth τ →
    (univ.filter fun lam => (∀ l, y.Gate lam l) ∧ ∀ k, y.Row lam k).card
      = if ∀ k, ∑ h ∈ p.owners (p.out k) ∩ H, y.t k h = τ k then c else 0

/-- **The count under (O),** the end of part (b) on the level of mask bits, for a program in which no
gate reads itself. -/
def CountUnderO : Prop :=
  ∀ (S I G W : Type) [DecidableEq S] [Fintype S] [Fintype G] [AddCommGroup W] [Fintype W] (m : ℕ)
    (p : Program S I G m) (H : Finset S), (∀ l, ¬ p.Reads l l) → p.MeetsO H → CountAt p H W

end PackedAdder
