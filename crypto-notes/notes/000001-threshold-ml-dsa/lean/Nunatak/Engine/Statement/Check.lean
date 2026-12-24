import Common.Tools.Mean
import Mathlib.LinearAlgebra.Lagrange
/-! # The distributed proof of degree-two relations

Each message of the preprocessing, and of key generation, is checked by a distributed proof (specification, section 5).
The party that sent the checked messages is the *prover*. Of the other two parties, the first *verifier* `V₁` knows the
first factor of each product and the second verifier `V₂` the second. Over a small ring `K` (`ℤ/2` in the engine,
`ℤ/q` in key generation) the proof checks, for each of 16 *lanes* `x` and each *relation* `j`,

  `∑_t u_{x,j,t} v_{x,j,t} + l₁_{x,j} + l₂_{x,j} = 0`,

where `V₁` knows `u` and `l₁`, `V₂` knows `v` and `l₂`, and the prover knows all four. The proof runs over a finite field
`E` that contains the image of `K` (`GF(2^256)`, or `ℤ_q[x]/(x^11 - 2)`), with `2^16` distinct *nodes* `nd 0, …, nd (2^16 - 1)`.

**The idea.** Random weights turn each lane's relations into one claim, that a sum of products is zero. Interpolating the
tables across the lanes turns the 16 claims into one polynomial `G₁` of degree at most 30, whose values at the lanes' nodes
each verifier can share from its own constants. The prover shares `G₁` at 15 more nodes, and a random *point* folds the
claim into one inner product `⟨U, V⟩`, with `U` at `V₁` and `V` at `V₂`. Three more levels cut the vectors into blocks,
interpolate across the blocks and fold again. At the last level the prover shares the product of two polynomials through
`U` and `V`, padded at node 0 by fresh values `pu` and `pv`, and a last point gives the final test
`û v̂ = ĝ₁ + ĝ₂`. Every value that the prover shares is split as `g = g⁽¹⁾ + g⁽²⁾`: `V₁` draws `g⁽¹⁾` from a stream
`ST₁` that it shares with the prover, and the prover sends `g⁽²⁾` to `V₂`.

**This file.** It states the proof as functions, level by level as in Algorithms C1 to C6:
`level` is the prover's message of a level, `pair₁` and `pair₂` are the verifiers' final pairs, and `test` is the final
test. Then come the claims: the proof is complete (`Complete`); with hidden coins it is sound against a cheating prover
that adapts its messages to the points that it has seen (`Sound`, Lemma 6 of proofs/nunatak.md); the same holds level by
level, in the form that a step to Fiat-Shamir uses (`RoundByRound`); each level's message reads the points before it
alone (`LevelReads`); and an honest prover's messages tell a corrupt verifier nothing beyond the outcome of the test
(`HidesFromTwo`, `HidesFromTwoFirst`, `HidesFromOne`, `PairUniform`, Lemma 7), also when the second verifier picks
its tables after seeing the first verifier's pair (`StepsAfter`); and a pair that the first verifier changes fails but for
`1/|E|` (`ChangedPair`, `ShiftExact`).

**Choices of the model, which the specification does not fix.** A stream is a sequence of field elements, the results of
`Draw` in order (`ℕ → E`), and a level's message is its list of values by position, with zeros after the level's count;
byte encodings, `Draw`'s decoding and the checks of lengths and encodings in Table C4 of specs/nunatak.md are left out. The weights and the
points are given as elements: the expansion of the seed into weights and the stream behind `Coin` are the caller's. In
the claims on chance, the weights are uniform and each point is uniform on the elements that are no node, which is the
distribution of `Coin` on a uniform stream. Positions in the tables are numbers, and an entry outside a table reads as zero.

**What is not covered.** The checks of Table C4 other than the final test, the tags on the coins and the Fiat-Shamir form
of the coins are outside this file's claims. A verifier that lies is not covered: soundness takes both verifiers honest,
and in the claims on hiding the corrupt verifier follows the proof and only reads what it is sent. -/
noncomputable section
namespace Nunatak.Engine.Check
open Classical Finset Function Common
open scoped ENNReal

section Functions
variable {E K : Type} [Field E] [CommRing K]

/-! ## Layout of the relations -/

/-- Slot `s` of a lane is product `t` of relation `j` for `s = pr₀ + ⋯ + pr_(j-1) + t`, where `pr` lists the number of
products of each relation. -/
def slot (pr : List ℕ) (j t : ℕ) : ℕ := (pr.take j).sum + t

/-- The relation of slot `s`: relation 0 for the first `pr₀` slots, relation 1 for the next `pr₁`, and so on. -/
def rel : List ℕ → ℕ → ℕ
  | [], _ => 0
  | a :: pr, s => if s < a then 0 else rel pr (s - a) + 1

/-- The relations hold: for each lane `x < 16` and relation `j`, `∑_t u v + l₁ + l₂ = 0` in `K`. The tables are lane-major:
`u` and `v` hold slot `s` of lane `x` at place `x ns + s`, with `ns = pr.sum` slots a lane, and `l₁` and `l₂` hold relation
`j` of lane `x` at place `x nr + j`, with `nr = pr.length` relations a lane. -/
def Holds (pr : List ℕ) (u v l₁ l₂ : ℕ → K) : Prop :=
  ∀ x < 16, ∀ j < pr.length,
    (∑ t ∈ range (pr.getD j 0), u (x * pr.sum + slot pr j t) * v (x * pr.sum + slot pr j t))
      + l₁ (x * pr.length + j) + l₂ (x * pr.length + j) = 0

/-! ## The plan (Algorithm C1)

Levels are counted from 0 here: level `k` is the specification's level `k + 1`, and the point `pts k` closes it. -/

/-- The least `L ≥ 1` with `m ≤ L ^ (e + 1)`. -/
def least (e m : ℕ) : ℕ := sInf {L | 1 ≤ L ∧ m ≤ L ^ (e + 1)}

/-- The value of `m` in Algorithm C1 before the step for level `k`, for `k = 1, …, 4`: `max(ns, 1)` before level 1, and
`⌈m / L⌉` after each step, where `L` is the size that the step picked. -/
def before (ns : ℕ) : ℕ → ℕ
  | 0 => max ns 1
  | k + 1 => if k = 0 then max ns 1 else (before ns k + least (4 - k) (before ns k) - 1) / least (4 - k) (before ns k)

/-- The size `L` of level `k`, for `k = 1, …, 4` (the specification's `L₂, …, L₅`): the least `L ≥ 1` with
`L ^ (5 - k) ≥ m`. -/
def width (ns k : ℕ) : ℕ := least (4 - k) (before ns k)

/-- The count of values that the prover sends at level `k`: 15 at level 0, `2L - 2` at levels 1 to 3 and `2L` at level 4. -/
def count (ns k : ℕ) : ℕ := if k = 0 then 15 else if k = 4 then 2 * width ns 4 else 2 * width ns k - 2

/-- The degree of the polynomial of level `k`: 30 at level 0, `2L - 2` at levels 1 to 3 and `2L` at level 4. -/
def deg (ns k : ℕ) : ℕ := if k = 0 then 30 else if k = 4 then 2 * width ns 4 else 2 * width ns k - 2

/-- The count of draws from `ST₁` before level `k` (Table C3 of specs/nunatak.md). -/
def offset (ns : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => offset ns k + count ns k

/-- The count of all draws from `ST₁`: the shares of levels 0 to 3, then `pu`, then the shares of level 4. -/
def draws (ns : ℕ) : ℕ := offset ns 4 + 1 + count ns 4

/-- The node of the value at position `p` of level `k`'s message, in the order of Table C3 of specs/nunatak.md: nodes 17 to 31 at level 0;
nodes 1 to `L - 1`, then `L + 1` to `2L - 1` at levels 1 to 3; nodes 0 to `L - 1`, then `L + 1` to `2L` at level 4. -/
def nodeAt (ns k p : ℕ) : ℕ :=
  if k = 0 then 17 + p
  else if k = 4 then (if p < width ns 4 then p else p + 1)
  else (if p + 1 < width ns k then p + 1 else p + 2)

/-- The position of node `y` in level `k`'s message: the inverse of `nodeAt` on the nodes that the prover shares. -/
def posOf (ns k y : ℕ) : ℕ :=
  if k = 0 then y - 17
  else if k = 4 then (if y < width ns 4 then y else y - 1)
  else (if y < width ns k then y - 1 else y - 2)

/-- The nodes that the plan uses are nodes: at each level `k` from 1 to 4, `2L < 2^16`. -/
def Fits (ns : ℕ) : Prop := ∀ k ∈ Icc 1 4, 2 * width ns k < 2 ^ 16

/-! ## Interpolation -/

/-- Entry `k` of `Lag_{a,b}(z)`: the product over the other nodes `m` from `a` to `b` of `(z - nd m) / (nd k - nd m)`. -/
def lag (nd : ℕ → E) (a b k : ℕ) (z : E) : E := ∏ m ∈ (Icc a b).erase k, (z - nd m) / (nd k - nd m)

/-- The value at `z` that the values `g a, …, g b` at the nodes `a` to `b` take: `∑_k Lag_{a,b}(z)_k g k`. -/
def takeAt (nd : ℕ → E) (a b : ℕ) (g : ℕ → E) (z : E) : E := ∑ k ∈ Icc a b, lag nd a b k z * g k

/-- An element is a node: `nd k` for some `k < 2^16`. -/
def IsNode (nd : ℕ → E) (z : E) : Prop := ∃ k < 2 ^ 16, nd k = z

/-- The point at position `k` of a list of five, and zero after it. -/
def pt (pts : Fin 5 → E) (k : ℕ) : E := if h : k < 5 then pts ⟨k, h⟩ else 0

/-! ## The folds -/

/-- Slot `s` of a table read at node `y`, for `y` from 1 to 16: the entry of lane `y - 1`, mapped into `E`. -/
def lanes (φ : K →+* E) (ns : ℕ) (tab : ℕ → K) (s y : ℕ) : E := φ (tab ((y - 1) * ns + s))

/-- The fold after level 0 at `z` (Algorithm C3, step 2): entry `s < ns` is `c s` times the value at `z` that slot `s` of
the 16 lanes takes at nodes 1 to 16, and later entries are zero. `V₁` takes `c s` to be the weight of slot `s`'s relation,
and `V₂` takes `c s = 1`. -/
def fold₁ (φ : K →+* E) (nd : ℕ → E) (ns : ℕ) (c : ℕ → E) (tab : ℕ → K) (z : E) : ℕ → E :=
  fun s => if s < ns then c s * takeAt nd 1 16 (lanes φ ns tab s) z else 0

/-- The length of a block when a vector of length `n` is cut into `L` blocks: `⌈max(n, 1) / L⌉`. -/
def blocks (n L : ℕ) : ℕ := (max n 1 + L - 1) / L

/-- Entry `e` of each block, blocks of length `b`: at node `y` (for `y` from 1 to `L`), entry `(y - 1) b + e`. -/
def block (U : ℕ → E) (b e : ℕ) : ℕ → E := fun y => U ((y - 1) * b + e)

/-- The fold of a later level at `z` (Algorithm C3, step 3): entry `e < b` is the value at `z` that entry `e` of the `L`
blocks takes at nodes 1 to `L`, and later entries are zero. Entries of `U` past its length are zero, which is the padding. -/
def fold (nd : ℕ → E) (L b : ℕ) (U : ℕ → E) (z : E) : ℕ → E :=
  fun e => if e < b then takeAt nd 1 L (block U b e) z else 0

/-- The values of the last level's polynomial `U(Z)` at nodes 0 to `L`: `p₀` at node 0, and entry `y - 1` at node `y`. -/
def ext (p₀ : E) (U : ℕ → E) : ℕ → E := fun y => if y = 0 then p₀ else U (y - 1)

/-- A verifier's vector after the fold that closes level `k - 1`, with its length, for `k` from 1 to 4: the vector that
level `k` works on. It reads the points before level `k` alone. -/
def vecAt (φ : K →+* E) (nd : ℕ → E) (pr : List ℕ) (c : ℕ → E) (tab : ℕ → K) (pts : Fin 5 → E) : ℕ → (ℕ → E) × ℕ
  | 0 => (fun _ => 0, 0)
  | 1 => (fold₁ φ nd pr.sum c tab (pt pts 0), pr.sum)
  | k + 2 =>
    let L := width pr.sum (k + 1)
    let b := blocks (vecAt φ nd pr c tab pts (k + 1)).2 L
    (fold nd L b (vecAt φ nd pr c tab pts (k + 1)).1 (pt pts (k + 1)), b)

/-! ## The verifiers' shares -/

/-- A verifier's shares at the nodes of level 0 (Algorithm C2): at node `x + 1` of lane `x`, minus the sum over relations
of the weight times its constant `l`; at nodes 17 to 31, the shares that it was given. -/
def shares₀ (φ : K →+* E) (pr : List ℕ) (l : ℕ → K) (w : ℕ → E) (given : ℕ → E) (y : ℕ) : E :=
  if y ≤ 16 then -∑ j ∈ range pr.length, w j * φ (l ((y - 1) * pr.length + j)) else given y

/-- A verifier's shares at the nodes of a later level of size `L` (Algorithms C4 and C5): at node `L`, its share of the
claim less its given shares at nodes 1 to `L - 1`; at the other nodes, the shares that it was given. -/
def sharesL (L : ℕ) (cl : E) (given : ℕ → E) (y : ℕ) : E :=
  if y = L then cl - ∑ m ∈ Icc 1 (L - 1), given m else given y

/-- A verifier's share of the claim after the fold that closes level `k - 1`, for `k` from 1 to 4 (Algorithm C3, step 1):
the value at that point that its shares at the nodes of that level take. `given k y` is its share at node `y` of level
`k`. -/
def claimAt (φ : K →+* E) (nd : ℕ → E) (pr : List ℕ) (l : ℕ → K) (w : ℕ → E) (given : ℕ → ℕ → E) (pts : Fin 5 → E) :
    ℕ → E
  | 0 => 0
  | 1 => takeAt nd 1 31 (shares₀ φ pr l w (given 0)) (pt pts 0)
  | k + 2 =>
    let L := width pr.sum (k + 1)
    takeAt nd 1 (2 * L - 1) (sharesL L (claimAt φ nd pr l w given pts (k + 1)) (given (k + 1))) (pt pts (k + 1))

/-- A verifier's final pair (Algorithm C6): the value at the last point of its last-level polynomial, with `p₀` at node 0,
and the value there of its shares at nodes 0 to `2L`. -/
def pairOf (φ : K →+* E) (nd : ℕ → E) (pr : List ℕ) (c : ℕ → E) (tab l : ℕ → K) (w : ℕ → E) (given : ℕ → ℕ → E) (p₀ : E)
    (pts : Fin 5 → E) : E × E :=
  let L := width pr.sum 4
  (takeAt nd 0 L (ext p₀ (vecAt φ nd pr c tab pts 4).1) (pts 4),
    takeAt nd 0 (2 * L) (sharesL L (claimAt φ nd pr l w given pts 4) (given 4)) (pts 4))

/-- `V₁`'s share at node `y` of level `k`: its draw from `ST₁` in the order of Table C3 of specs/nunatak.md (after `pu` at level 4). -/
def given₁ (ns : ℕ) (st₁ : ℕ → E) (k y : ℕ) : E := st₁ (offset ns k + (if k = 4 then 1 else 0) + posOf ns k y)

/-- `V₂`'s share at node `y` of level `k`: the value at that node's position in the prover's message of level `k`. -/
def given₂ (ns : ℕ) (msgs : Fin 5 → ℕ → E) (k y : ℕ) : E := if h : k < 5 then msgs ⟨k, h⟩ (posOf ns k y) else 0

/-- `V₁`'s final pair `(û, ĝ₁)`, from `u`, `l₁`, the weights, `ST₁` and the five points. It reads no message of the prover.
Its vector weights slot `s` by the weight of `s`'s relation, and `pu` is its draw from `ST₁` before the shares of level 4. -/
def pair₁ (φ : K →+* E) (nd : ℕ → E) (pr : List ℕ) (u l₁ : ℕ → K) (w st₁ : ℕ → E) (pts : Fin 5 → E) : E × E :=
  pairOf φ nd pr (fun s => w (rel pr s)) u l₁ w (given₁ pr.sum st₁) (st₁ (offset pr.sum 4)) pts

/-- `V₂`'s final pair `(v̂, ĝ₂)`, from `v`, `l₂`, the weights, the prover's five messages, `pv` and the five points. -/
def pair₂ (φ : K →+* E) (nd : ℕ → E) (pr : List ℕ) (v l₂ : ℕ → K) (w : ℕ → E) (msgs : Fin 5 → ℕ → E) (pv : E)
    (pts : Fin 5 → E) : E × E :=
  pairOf φ nd pr (fun _ => 1) v l₂ w (given₂ pr.sum msgs) pv pts

/-- The final test on `V₁`'s pair `a = (û, ĝ₁)` and `V₂`'s pair `b = (v̂, ĝ₂)`: `û v̂ = ĝ₁ + ĝ₂`. -/
def test (a b : E × E) : Prop := a.1 * b.1 = a.2 + b.2

/-! ## The honest prover -/

/-- The value at `y` of the polynomial of level `k`, which the prover computes from both verifiers' vectors: at level 0,
`G₁ = ∑_s wt_{j(s)} u_s v_s` (Algorithm C2); at levels 1 to 3, `∑_e U_e V_e` over the entries of the blocks
(Algorithm C4); at level 4, the product of the polynomials through `pu, U` and `pv, V` (Algorithm C5). -/
def value (φ : K →+* E) (nd : ℕ → E) (pr : List ℕ) (u v : ℕ → K) (w st₁ : ℕ → E) (pv : E) (pts : Fin 5 → E) (k : ℕ)
    (y : E) : E :=
  let ns := pr.sum
  let U := vecAt φ nd pr (fun s => w (rel pr s)) u pts k
  let V := vecAt φ nd pr (fun _ => 1) v pts k
  if k = 0 then ∑ s ∈ range ns, w (rel pr s) * takeAt nd 1 16 (lanes φ ns u s) y * takeAt nd 1 16 (lanes φ ns v s) y
  else if k = 4 then
    takeAt nd 0 (width ns 4) (ext (st₁ (offset ns 4)) U.1) y * takeAt nd 0 (width ns 4) (ext pv V.1) y
  else
    let L := width ns k
    let b := blocks U.2 L
    ∑ e ∈ range b, takeAt nd 1 L (block U.1 b e) y * takeAt nd 1 L (block V.1 b e) y

/-- The prover's message of level `i`: at each position `p` below the level's count, `g⁽²⁾ = g - g⁽¹⁾`, where `g` is the
level's polynomial at the node of that position and `g⁽¹⁾` is `V₁`'s draw from `ST₁` for it; zeros after the count. It
reads the points before level `i` alone, and not `l₁` or `l₂`. -/
def level (φ : K →+* E) (nd : ℕ → E) (pr : List ℕ) (u v _l₁ _l₂ : ℕ → K) (w st₁ : ℕ → E) (pv : E) (pts : Fin 5 → E)
    (i : Fin 5) : ℕ → E := fun p =>
  if p < count pr.sum i then
    value φ nd pr u v w st₁ pv pts i (nd (nodeAt pr.sum i p)) - st₁ (offset pr.sum i + (if (i : ℕ) = 4 then 1 else 0) + p)
  else 0

end Functions

/-! ## Coins and the claims -/

section Claims
variable {E K : Type} [Field E] [Fintype E] [CommRing K]

/-- The distribution of `Coin` on a uniform stream: a uniform element, drawn again until it is no node. -/
def coin (nd : ℕ → E) : PMF E := given (unif E) fun z => ¬ IsNode nd z

/-- The weights as a sequence, from a vector of `n` of them: `wt_j` at `j`, and zeros after. -/
def weights {n : ℕ} (w : Fin n → E) : ℕ → E := fun j => if h : j < n then w ⟨j, h⟩ else 0

/-- A stream whose first `n` draws are `r`, and zeros after. -/
def streamOf {n : ℕ} (r : Fin n → E) : ℕ → E := fun p => if h : p < n then r ⟨p, h⟩ else 0

/-- A cheating prover with hidden coins: its message of level `i` from the weights and the points of the levels before
`i`. Everything else that it has seen (the tables, `ST₁`, `pv`) is fixed in the claim, so it is part of the function. -/
def Prover (E : Type) := (i : Fin 5) → (ℕ → E) → (Fin i → E) → ℕ → E

/-- The messages of a cheating prover on the weights `w` and the points `pts`. -/
def Prover.run (P : Prover E) (w : ℕ → E) (pts : Fin 5 → E) : Fin 5 → ℕ → E :=
  fun i => P i w fun k => pts (Fin.castLE i.isLt.le k)

/-- The chance that `V₂` accepts a cheating prover with hidden coins: the prover's own coins `ω` from `ρ`, uniform weights,
then five points, each drawn by `Coin`. Both verifiers follow the proof, and `V₁` sends its pair to `V₂`. -/
def accepts (φ : K →+* E) (nd : ℕ → E) (pr : List ℕ) (u v l₁ l₂ : ℕ → K) (st₁ : ℕ → E) (pv : E) {Ω : Type} (ρ : PMF Ω)
    (P : Ω → Prover E) : ℝ≥0∞ :=
  mean ρ fun ω => mean (unif (Fin pr.length → E)) fun w => mean (each 5 fun _ => coin nd) fun pts =>
    ind (test (pair₁ φ nd pr u l₁ (weights w) st₁ pts) (pair₂ φ nd pr v l₂ (weights w) ((P ω).run (weights w) pts) pv pts))

/-- The bound of Lemma 6: `1/|E| + (30 + ∑_{k=1}^{3} (2L_k - 2) + 2L_4) / (|E| - 2^16)`. -/
def soundBound (E : Type) [Fintype E] (ns : ℕ) : ℝ≥0∞ :=
  1 / Fintype.card E + (∑ k ∈ range 5, deg ns k : ℕ) / (Fintype.card E - 2 ^ 16 : ℕ)

/-- **Complete.** If every relation holds, the honest prover passes the test, for all weights, streams and points. The
nodes that the plan uses must be distinct. -/
def Complete : Prop :=
  ∀ {E K : Type} [Field E] [CommRing K] (φ : K →+* E) (nd : ℕ → E), Set.InjOn nd (Set.Iio (2 ^ 16)) →
    ∀ (pr : List ℕ), Fits pr.sum → ∀ (u v l₁ l₂ : ℕ → K), Holds pr u v l₁ l₂ →
    ∀ (w st₁ : ℕ → E) (pv : E) (pts : Fin 5 → E),
      test (pair₁ φ nd pr u l₁ w st₁ pts) (pair₂ φ nd pr v l₂ w (level φ nd pr u v l₁ l₂ w st₁ pv pts) pv pts)

/-- **Each level reads the points before it.** The prover's message of level `i` is the same for any two lists of points
that agree before `i`, so the prover can send it before the point of level `i` exists. -/
def LevelReads : Prop :=
  ∀ {E K : Type} [Field E] [CommRing K] (φ : K →+* E) (nd : ℕ → E) (pr : List ℕ) (u v l₁ l₂ : ℕ → K) (w st₁ : ℕ → E)
    (pv : E) (pts pts' : Fin 5 → E) (i : Fin 5), (∀ k : Fin 5, k < i → pts k = pts' k) →
      level φ nd pr u v l₁ l₂ w st₁ pv pts i = level φ nd pr u v l₁ l₂ w st₁ pv pts' i

/-- **Sound, with hidden coins** (Lemma 6). Let some relation be false. Let the small ring map into `E` one to one, let the
`2^16` nodes be distinct, with fewer nodes than elements, and let the plan use nodes alone. Both verifiers follow the proof.
The prover may be any strategy that picks each level's message from the weights and the points before that level, with
coins of its own, and it knows `ST₁` and `pv`. Then `V₂` accepts with chance at most `soundBound`. Left out: a corrupt
`V₁` beside the prover, and coins that the prover can influence. -/
def Sound : Prop :=
  ∀ {E K : Type} [Field E] [Fintype E] [CommRing K] (φ : K →+* E), Injective φ → ∀ (nd : ℕ → E),
    Set.InjOn nd (Set.Iio (2 ^ 16)) → 2 ^ 16 < Fintype.card E →
    ∀ (pr : List ℕ), Fits pr.sum → ∀ (u v l₁ l₂ : ℕ → K), ¬ Holds pr u v l₁ l₂ →
    ∀ (st₁ : ℕ → E) (pv : E) {Ω : Type} (ρ : PMF Ω) (P : Ω → Prover E),
      accepts φ nd pr u v l₁ l₂ st₁ pv ρ P ≤ soundBound E pr.sum

/-- The gap of lane `x`'s claim on the weights `w`: `∑_j w_j (∑_t u v + l₁ + l₂)`, mapped into `E`. It is zero for every
lane if the relations hold. -/
def gap (φ : K →+* E) (pr : List ℕ) (u v l₁ l₂ : ℕ → K) (w : ℕ → E) (x : ℕ) : E :=
  ∑ j ∈ range pr.length, w j * φ ((∑ t ∈ range (pr.getD j 0), u (x * pr.sum + slot pr j t) * v (x * pr.sum + slot pr j t))
    + l₁ (x * pr.length + j) + l₂ (x * pr.length + j))

/-- A *doomed* state: the claim that stands after the first `j` coins is false. After the weights (`j = 0`), some lane's
gap is not zero. After the point that closes level `j - 1` (`j` from 1 to 4), the verifiers' shares of the claim do not
sum to the inner product of their vectors. After the last point (`j = 5`), the test fails. -/
def Doomed (φ : K →+* E) (nd : ℕ → E) (pr : List ℕ) (u v l₁ l₂ : ℕ → K) (w st₁ : ℕ → E) (pv : E) (msgs : Fin 5 → ℕ → E)
    (pts : Fin 5 → E) : ℕ → Prop
  | 0 => ∃ x < 16, gap φ pr u v l₁ l₂ w x ≠ 0
  | 5 => ¬ test (pair₁ φ nd pr u l₁ w st₁ pts) (pair₂ φ nd pr v l₂ w msgs pv pts)
  | j => claimAt φ nd pr l₁ w (given₁ pr.sum st₁) pts j + claimAt φ nd pr l₂ w (given₂ pr.sum msgs) pts j ≠
      ∑ e ∈ range (vecAt φ nd pr (fun s => w (rel pr s)) u pts j).2,
        (vecAt φ nd pr (fun s => w (rel pr s)) u pts j).1 e * (vecAt φ nd pr (fun _ => 1) v pts j).1 e

/-- **Round by round.** With the premises of `Sound`, for every message the prover may send:
1. whether a state is doomed after `j` coins reads the messages and points of the levels before `j` alone;
2. if some relation is false, uniform weights leave no lane's claim false with chance at most `1/|E|`;
3. a state doomed after `j` coins (`j` from 0 to 4) stays doomed after the point that closes level `j`, whatever the message
   of that level, but for chance `deg j / (|E| - 2^16)` over that point;
4. a state doomed after all five points fails the test, which holds by the definition of a doomed state there.
This is the form that a step to Fiat-Shamir uses: each new point is one chance to leave a doomed state. -/
def RoundByRound : Prop :=
  ∀ {E K : Type} [Field E] [Fintype E] [CommRing K] (φ : K →+* E), Injective φ → ∀ (nd : ℕ → E),
    Set.InjOn nd (Set.Iio (2 ^ 16)) → 2 ^ 16 < Fintype.card E →
    ∀ (pr : List ℕ), Fits pr.sum → ∀ (u v l₁ l₂ : ℕ → K) (st₁ : ℕ → E) (pv : E),
      (∀ (w : ℕ → E) (msgs msgs' : Fin 5 → ℕ → E) (pts pts' : Fin 5 → E) (j : ℕ),
        (∀ k : Fin 5, (k : ℕ) < j → msgs k = msgs' k ∧ pts k = pts' k) →
        (Doomed φ nd pr u v l₁ l₂ w st₁ pv msgs pts j ↔ Doomed φ nd pr u v l₁ l₂ w st₁ pv msgs' pts' j)) ∧
      (¬ Holds pr u v l₁ l₂ → ∀ (msgs : Fin 5 → ℕ → E) (pts : Fin 5 → E),
        mean (unif (Fin pr.length → E)) (fun w => ind (¬ Doomed φ nd pr u v l₁ l₂ (weights w) st₁ pv msgs pts 0))
          ≤ 1 / Fintype.card E) ∧
      (∀ (w : ℕ → E) (msgs : Fin 5 → ℕ → E) (pts : Fin 5 → E) (j : Fin 5),
        Doomed φ nd pr u v l₁ l₂ w st₁ pv msgs pts j →
        mean (coin nd) (fun z => ind (¬ Doomed φ nd pr u v l₁ l₂ w st₁ pv msgs (update pts j z) ((j : ℕ) + 1)))
          ≤ deg pr.sum j / (Fintype.card E - 2 ^ 16 : ℕ)) ∧
      (∀ (w : ℕ → E) (msgs : Fin 5 → ℕ → E) (pts : Fin 5 → E),
        Doomed φ nd pr u v l₁ l₂ w st₁ pv msgs pts 5 → ¬ test (pair₁ φ nd pr u l₁ w st₁ pts) (pair₂ φ nd pr v l₂ w msgs pv pts))

/-- What a corrupt `V₂` sees with hidden coins, over a uniform `ST₁`: the prover's five messages and `V₁`'s final pair. -/
def viewTwo (φ : K →+* E) (nd : ℕ → E) (pr : List ℕ) (u v l₁ l₂ : ℕ → K) (w : ℕ → E) (pv : E) (pts : Fin 5 → E) :
    PMF ((Fin 5 → ℕ → E) × (E × E)) :=
  (fun r => (level φ nd pr u v l₁ l₂ w (streamOf r) pv pts, pair₁ φ nd pr u l₁ w (streamOf r) pts))
    <$> unif (Fin (draws pr.sum) → E)

/-- The simulator for a corrupt `V₂`, which reads `V₂`'s inputs alone (`v`, `l₂`, the weights, `pv` and the points): it
draws as many uniform values as `ST₁` gives, reads the five messages and `û` from them in the places of Table C3 of specs/nunatak.md, computes
`V₂`'s pair `(v̂, ĝ₂)` on those messages, and puts `ĝ₁ = û v̂ - ĝ₂`. -/
def simTwo (φ : K →+* E) (nd : ℕ → E) (pr : List ℕ) (v l₂ : ℕ → K) (w : ℕ → E) (pv : E) (pts : Fin 5 → E) :
    PMF ((Fin 5 → ℕ → E) × (E × E)) :=
  (fun r =>
    let msgs : Fin 5 → ℕ → E := fun i p =>
      if p < count pr.sum i then streamOf r (offset pr.sum i + (if (i : ℕ) = 4 then 1 else 0) + p) else 0
    let uh := streamOf r (offset pr.sum 4)
    let b := pair₂ φ nd pr v l₂ w msgs pv pts
    (msgs, (uh, uh * b.1 - b.2))) <$> unif (Fin (draws pr.sum) → E)

/-- **Hides from `V₂`** (Lemma 7, first case). Let the prover be honest and its relations hold, let the nodes that the plan
uses be distinct, and let no point be a node. Over a uniform `ST₁`, what `V₂` sees with hidden coins, the prover's
messages and `V₁`'s pair, has the distribution of uniform values subject to `û v̂ = ĝ₁ + ĝ₂`: that of `simTwo`. -/
def HidesFromTwo : Prop :=
  ∀ {E K : Type} [Field E] [Fintype E] [CommRing K] (φ : K →+* E) (nd : ℕ → E), Set.InjOn nd (Set.Iio (2 ^ 16)) →
    ∀ (pr : List ℕ), Fits pr.sum → ∀ (u v l₁ l₂ : ℕ → K), Holds pr u v l₁ l₂ →
    ∀ (w : ℕ → E) (pv : E) (pts : Fin 5 → E), (∀ k, ¬ IsNode nd (pts k)) →
      viewTwo φ nd pr u v l₁ l₂ w pv pts = simTwo φ nd pr v l₂ w pv pts

/-- The simulator for a corrupt `V₂` that gives `V₁`'s pair first, as when the pair rides in an earlier message: it draws
as many uniform values as `ST₁` gives, takes `û` from the place of `pu` and `ĝ₁` from the place of the first value of
level 4, and reads the five messages from their places in Table C3 of specs/nunatak.md. It then sets the first value of level 4, at node 0,
whose weight in `ĝ₂` is not zero, so that `û v̂ = ĝ₁ + ĝ₂`. It reads `V₂`'s inputs alone, the last point among them, so it
runs in the order of hidden coins, where the points are known before the prover's messages. -/
def simTwoFirst (φ : K →+* E) (nd : ℕ → E) (pr : List ℕ) (v l₂ : ℕ → K) (w : ℕ → E) (pv : E) (pts : Fin 5 → E) :
    PMF ((Fin 5 → ℕ → E) × (E × E)) :=
  (fun r =>
    let uh := streamOf r (offset pr.sum 4)
    let gh := streamOf r (offset pr.sum 4 + 1)
    let raw : Fin 5 → ℕ → E := fun i p =>
      if p < count pr.sum i then streamOf r (offset pr.sum i + (if (i : ℕ) = 4 then 1 else 0) + p) else 0
    let at0 : E → Fin 5 → ℕ → E := fun m i p => if (i : ℕ) = 4 ∧ p = 0 then m else raw i p
    let b := pair₂ φ nd pr v l₂ w (at0 0) pv pts
    let m := (uh * b.1 - gh - b.2) / lag nd 0 (2 * width pr.sum 4) 0 (pts 4)
    (at0 m, (uh, gh))) <$> unif (Fin (draws pr.sum) → E)

/-- **Hides from `V₂`, with the pair first** (Lemma 7, first case, in the order of its proof). With the premises of
`HidesFromTwo`, what `V₂` sees has the distribution of `simTwoFirst`, which draws `V₁`'s pair before the messages. As a
statement it is equivalent to `HidesFromTwo`: only the order in which the simulator draws differs. `v` and `l₂` are fixed
before the draw; `StepsAfter` covers a second verifier that picks its tables after seeing the pair. -/
def HidesFromTwoFirst : Prop :=
  ∀ {E K : Type} [Field E] [Fintype E] [CommRing K] (φ : K →+* E) (nd : ℕ → E), Set.InjOn nd (Set.Iio (2 ^ 16)) →
    ∀ (pr : List ℕ), Fits pr.sum → ∀ (u v l₁ l₂ : ℕ → K), Holds pr u v l₁ l₂ →
    ∀ (w : ℕ → E) (pv : E) (pts : Fin 5 → E), (∀ k, ¬ IsNode nd (pts k)) →
      viewTwo φ nd pr u v l₁ l₂ w pv pts = simTwoFirst φ nd pr v l₂ w pv pts

/-- **A changed pair fails.** Let the prover be honest and its relations hold, let the plan's nodes be distinct, and let no
point be a node. If the pair that `V₂` tests in place of `V₁`'s differs from it by `δ = (δu, δg) ≠ 0`, the test passes with
chance at most `1/|E|` over a uniform `pv`: it passes only if `δu v̂ = δg`, and `v̂` is uniform. This is the case of a
first verifier that changes the pair that it sends. -/
def ChangedPair : Prop :=
  ∀ {E K : Type} [Field E] [Fintype E] [CommRing K] (φ : K →+* E) (nd : ℕ → E), Set.InjOn nd (Set.Iio (2 ^ 16)) →
    ∀ (pr : List ℕ), Fits pr.sum → ∀ (u v l₁ l₂ : ℕ → K), Holds pr u v l₁ l₂ →
    ∀ (w st₁ : ℕ → E) (pts : Fin 5 → E), (∀ k, ¬ IsNode nd (pts k)) → ∀ δ : E × E, δ ≠ 0 →
      mean (unif E) (fun pv => ind (test (pair₁ φ nd pr u l₁ w st₁ pts + δ)
        (pair₂ φ nd pr v l₂ w (level φ nd pr u v l₁ l₂ w st₁ pv pts) pv pts))) ≤ 1 / Fintype.card E

/-- **A changed pair, exactly.** If the relations hold and the plan's nodes are distinct, then for every `pv`,
weights, stream and points, the test on `V₁`'s pair plus `δ = (δu, δg)` against the honest `V₂`'s pair passes exactly when
`δu v̂ = δg`. -/
def ShiftExact : Prop :=
  ∀ {E K : Type} [Field E] [CommRing K] (φ : K →+* E) (nd : ℕ → E), Set.InjOn nd (Set.Iio (2 ^ 16)) →
    ∀ (pr : List ℕ), Fits pr.sum → ∀ (u v l₁ l₂ : ℕ → K), Holds pr u v l₁ l₂ →
    ∀ (w st₁ : ℕ → E) (pv : E) (pts : Fin 5 → E) (δ : E × E),
      test (pair₁ φ nd pr u l₁ w st₁ pts + δ) (pair₂ φ nd pr v l₂ w (level φ nd pr u v l₁ l₂ w st₁ pv pts) pv pts) ↔
        δ.1 * (pair₂ φ nd pr v l₂ w (level φ nd pr u v l₁ l₂ w st₁ pv pts) pv pts).1 = δ.2

/-- The messages that the simulator `simTwoFirst` gives when `V₁`'s pair is `p`: uniform values in the places of Table C3 of specs/nunatak.md,
but for the first value of level 4, which is set so that `p.1 v̂ = p.2 + ĝ₂`. -/
def simLevels (φ : K →+* E) (nd : ℕ → E) (pr : List ℕ) (v l₂ : ℕ → K) (w : ℕ → E) (pv : E) (pts : Fin 5 → E) (p : E × E) :
    PMF (Fin 5 → ℕ → E) :=
  (fun r =>
    let raw : Fin 5 → ℕ → E := fun i q =>
      if q < count pr.sum i then streamOf r (offset pr.sum i + (if (i : ℕ) = 4 then 1 else 0) + q) else 0
    let at0 : E → Fin 5 → ℕ → E := fun m i q => if (i : ℕ) = 4 ∧ q = 0 then m else raw i q
    let b := pair₂ φ nd pr v l₂ w (at0 0) pv pts
    at0 ((p.1 * b.1 - p.2 - b.2) / lag nd 0 (2 * width pr.sum 4) 0 (pts 4))) <$> unif (Fin (draws pr.sum) → E)

/-- **Level by level, with tables chosen after the pair.** Let `V₂`'s tables be any function `f` of `V₁`'s
pair, with the relations true for each. With the plan's nodes distinct and no point a node, `V₁`'s pair over a uniform
`ST₁` and the prover's messages on the tables that the pair selects have this distribution: the pair uniform, and, given
it, levels 0 to 3 and level 4 but its first value uniform, with that first value set by the test (`simLevels`). -/
def StepsAfter : Prop :=
  ∀ {E K : Type} [Field E] [Fintype E] [CommRing K] (φ : K →+* E) (nd : ℕ → E), Set.InjOn nd (Set.Iio (2 ^ 16)) →
    ∀ (pr : List ℕ), Fits pr.sum → ∀ (u l₁ : ℕ → K) (f : E × E → (ℕ → K) × (ℕ → K)),
    (∀ p, Holds pr u (f p).1 l₁ (f p).2) → ∀ (w : ℕ → E) (pv : E) (pts : Fin 5 → E), (∀ k, ¬ IsNode nd (pts k)) →
      (fun r => let p := pair₁ φ nd pr u l₁ w (streamOf r) pts
        (p, level φ nd pr u (f p).1 l₁ (f p).2 w (streamOf r) pv pts)) <$> unif (Fin (draws pr.sum) → E) =
      (unif (E × E)).bind fun p => (simLevels φ nd pr (f p).1 (f p).2 w pv pts p).map fun ms => (p, ms)

/-- What a corrupt `V₁` sees of `V₂` under Fiat-Shamir, over a uniform `pv`: `V₂`'s final pair. -/
def viewOne (φ : K →+* E) (nd : ℕ → E) (pr : List ℕ) (u v l₁ l₂ : ℕ → K) (w st₁ : ℕ → E) (pts : Fin 5 → E) : PMF (E × E) :=
  (fun pv => pair₂ φ nd pr v l₂ w (level φ nd pr u v l₁ l₂ w st₁ pv pts) pv pts) <$> unif E

/-- The simulator for a corrupt `V₁`, which reads `V₁`'s inputs alone (`u`, `l₁`, the weights, `ST₁` and the points): a
uniform `v̂` and `ĝ₂ = û v̂ - ĝ₁`, with `(û, ĝ₁)` `V₁`'s own pair. -/
def simOne (φ : K →+* E) (nd : ℕ → E) (pr : List ℕ) (u l₁ : ℕ → K) (w st₁ : ℕ → E) (pts : Fin 5 → E) : PMF (E × E) :=
  (fun vh => let a := pair₁ φ nd pr u l₁ w st₁ pts; (vh, a.1 * vh - a.2)) <$> unif E

/-- **Hides from `V₁`** (Lemma 7, second case). With the premises of `HidesFromTwo` and any `ST₁`, `V₂`'s pair over a
uniform `pv` has the distribution of `simOne`: `v̂` uniform and `ĝ₂ = û v̂ - ĝ₁`. The points are fixed here, so they do not depend
on `pv`. Under Fiat-Shamir the last point hashes a level whose values read `pv`, and `V₁` also receives the digests
`g₀, …, g₅`; neither is modelled here, and there the hiding also rests on the digests' salt, which `V₁` lacks. -/
def HidesFromOne : Prop :=
  ∀ {E K : Type} [Field E] [Fintype E] [CommRing K] (φ : K →+* E) (nd : ℕ → E), Set.InjOn nd (Set.Iio (2 ^ 16)) →
    ∀ (pr : List ℕ), Fits pr.sum → ∀ (u v l₁ l₂ : ℕ → K), Holds pr u v l₁ l₂ →
    ∀ (w st₁ : ℕ → E) (pts : Fin 5 → E), (∀ k, ¬ IsNode nd (pts k)) →
      viewOne φ nd pr u v l₁ l₂ w st₁ pts = simOne φ nd pr u l₁ w st₁ pts

/-- **`V₁`'s pair is uniform.** Whatever the tables and the weights, if no point is a node and the plan's nodes are distinct,
`V₁`'s pair `(û, ĝ₁)` over a uniform `ST₁` is uniform on `E × E`: `pu` enters `û`, and `V₁`'s share at node 0 of level 4
enters `ĝ₁`, each with a weight that is not zero. So the pair alone says nothing of the tables. It does not hide
alone what the test ties it to: with `V₂`'s view the pair meets `û v̂ = ĝ₁ + ĝ₂`, as `HidesFromTwo` states. -/
def PairUniform : Prop :=
  ∀ {E K : Type} [Field E] [Fintype E] [CommRing K] (φ : K →+* E) (nd : ℕ → E), Set.InjOn nd (Set.Iio (2 ^ 16)) →
    ∀ (pr : List ℕ), Fits pr.sum → ∀ (u l₁ : ℕ → K) (w : ℕ → E) (pts : Fin 5 → E), (∀ k, ¬ IsNode nd (pts k)) →
      (fun r => pair₁ φ nd pr u l₁ w (streamOf r) pts) <$> unif (Fin (draws pr.sum) → E) = unif (E × E)

end Claims
end Nunatak.Engine.Check
