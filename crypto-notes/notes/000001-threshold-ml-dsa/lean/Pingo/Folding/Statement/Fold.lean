import Pingo.Statement.Basic
import Common.Tools.Mean

/-! # Pingo: the folding

A prover shows that `m` quadratic equations hold among values that are shared among the signers. Random weights turn the
equations into one claim `⟨X, Y⟩ = Z` on vectors of `2^n` places (`m = 37` and `n = 9` in the design). Each of `n` levels
cuts the vectors into halves and puts `G(s) = ⟨X₀ + s (X₁ - X₀), Y₀ + s (Y₁ - Y₀)⟩`. The prover sends `G(0)` and `G(2)`, each
less a mask that it knows, and `G(1)` is taken as `Z - G(0)`. A coin `s` then turns the claim into
`⟨X(s), Y(s)⟩ = G(s)`. At the end the prover sends `x = X`, a last coin `γ` is drawn, and the *check value* is
`Δ = γ (X - x) + x Y - Z`. All of this is affine in the shared values, so each signer computes its point of `Δ` alone.

**What is modelled.** `fold` is the prover's algorithm Fold and `point` is the checker's algorithm Point of the
specification, over any field. A vector is a sequence of which only the first `2^n` places are read. The prover is a
program that sends a pair of values and gets a coin back, so any source of coins can answer it. The hash that gives the coins
is in `Statement.FiatShamir`, and the field of the design is in `Statement.Field`.

**Claims.** A true claim gives `Δ = 0` (`Complete`). A false equation survives the weights, a false claim survives a level
and the last coin, each with its count of bad coins and its chance (`Weights`, `Level`, `Last`). Points of degree `d` go to
points of degree `d` (`Affine`, `AffineTotal`). The values that an honest prover sends are uniform (`Hides`, `HidesNear`).

**Departures and premises.** The equations enter through a `System`, and `Statement.Design` shows that the relation of the design
gives one. Completeness and soundness ask that 2 is not zero in the field. In the claims on hiding, the place `p` of the value `x_*` is any place below
`2^n`, and the distribution of the masks and of `x_*` given all else is a premise, as a distance from uniform. -/
noncomputable section
namespace Pingo.Folding
open Finset Function Classical Common
open scoped ENNReal

/-! ## The prover -/
section Prover
variable {R : Type} [CommRing R]

/-- The inner product of the first `k` places. -/
def dot (k : ℕ) (X Y : ℕ → R) : R := ∑ i ∈ range k, X i * Y i

/-- `X₀ + s (X₁ - X₀)`, for the lower half `X₀` and the upper half `X₁` of a vector of `2k` places. -/
def halve (k : ℕ) (s : R) (X : ℕ → R) : ℕ → R := fun i => X i + s * (X (k + i) - X i)

/-- The two values of a level on vectors of `2k` places (Fold, line 1): `⟨X₀, Y₀⟩` and `⟨2 X₁ - X₀, 2 Y₁ - Y₀⟩`, each less
its mask. -/
def sent (k : ℕ) (X Y : ℕ → R) (μ : R × R) : R × R :=
  (dot k X Y - μ.1, dot k (fun i => 2 * X (k + i) - X i) (fun i => 2 * Y (k + i) - Y i) - μ.2)

/-- What a folding of `n` levels shows: the pair of values `v l` and the coin `s l` of each level, and the last value `x`. -/
structure Shown (R : Type) (n : ℕ) where
  v : Fin n → R × R
  s : Fin n → R
  x : R

/-- One more level in front of a folding. -/
def Shown.cons {R : Type} {n : ℕ} (v : R × R) (s : R) (t : Shown R n) : Shown R (n + 1) :=
  ⟨Fin.cons v t.v, Fin.cons s t.s, t.x⟩

/-- **Fold**, the prover, on vectors of `2^n` places with a pair of masks for each level. Each call sends the two values of
a level and returns the coin of that level. -/
def fold : (n : ℕ) → (X Y : ℕ → R) → (Fin n → R × R) → Prog (R × R) (fun _ => R) (Shown R n)
  | 0, X, _, _ => pure ⟨Fin.elim0, Fin.elim0, X 0⟩
  | n + 1, X, Y, μ => do
    let v := sent (2 ^ n) X Y (μ 0)
    let s ← call v
    let t ← fold n (halve (2 ^ n) s X) (halve (2 ^ n) s Y) (Fin.tail μ)
    pure (t.cons v s)

/-- A claim `⟨X, Y⟩ = Z`, or the points that one signer holds of its parts. -/
structure Triple (R : Type) where
  X : ℕ → R
  Y : ℕ → R
  Z : R

/-- The claim is true on its first `k` places. -/
def Triple.Holds (k : ℕ) (c : Triple R) : Prop := dot k c.X c.Y = c.Z

/-- What fixes one proof: `m` equations, the claim that each list of weights makes of them, and the prover's masks. `gap j`
is the difference of the two sides of equation `j`, with either sign, and the claim misses by the weighted sum of the gaps. -/
structure System (R : Type) [CommRing R] (m n : ℕ) where
  gap : Fin m → R
  claim : (Fin m → R) → Triple R
  weighs : ∀ w, dot (2 ^ n) (claim w).X (claim w).Y - (claim w).Z = ∑ j, w j * gap j
  mask : Fin n → R × R

/-- All equations hold. -/
def System.Holds {m n : ℕ} (E : System R m n) : Prop := ∀ j, E.gap j = 0

/-- The check value of a view: the sum of the values `Δ p` of its proofs under the weights `γ p`. -/
def total {k : ℕ} (γ Δ : Fin k → R) : R := ∑ p, γ p * Δ p
end Prover

/-! ## The checker -/
section Checker
variable {F : Type} [Field F]

/-- One level of Point (lines 1 and 2) on vectors of `2k` places, with the coin `s`, the sent pair `v` and the masks `μ`: the
vectors fold, and `Z` becomes the value at `s` of the polynomial of degree 2 through `G(0)`, `Z - G(0)` and `G(2)`. -/
def step (k : ℕ) (s : F) (v μ : F × F) (c : Triple F) : Triple F :=
  let G₀ := v.1 + μ.1
  let G₂ := v.2 + μ.2
  ⟨halve k s c.X, halve k s c.Y, (s - 1) * (s - 2) * G₀ / 2 - s * (s - 2) * (c.Z - G₀) + s * (s - 1) * G₂ / 2⟩

/-- The end of Point (line 3), with the sent value `x` and the last coin `γ`. -/
def close (x γ : F) (c : Triple F) : F := γ * (c.X 0 - x) + x * c.Y 0 - c.Z

/-- **Point**, the checker, on the pairs `v`, the coins `s`, the last value `x` and the last coin `γ`, which are public. On the
points `μ` and `c` of one signer it gives this signer's point of `Δ`, and on the values themselves it gives `Δ`. -/
def point : (n : ℕ) → (v : Fin n → F × F) → (s : Fin n → F) → (x γ : F) → (μ : Fin n → F × F) → Triple F → F
  | 0, _, _, x, γ, _, c => close x γ c
  | n + 1, v, s, x, γ, μ, c => point n (Fin.tail v) (Fin.tail s) x γ (Fin.tail μ) (step (2 ^ n) (s 0) (v 0) (μ 0) c)
end Checker

/-! ## Completeness and soundness -/

/-- **A true claim gives `Δ = 0`**, whatever the coins and masks are. -/
def Complete : Prop :=
  ∀ {F : Type} [Field F], (2 : F) ≠ 0 → ∀ (n : ℕ) (c : Triple F) (μ : Fin n → F × F), c.Holds (2 ^ n) →
    Leaves (fun t => ∀ γ, point n t.v t.s t.x γ μ c = 0) (fold n c.X c.Y μ)

/-- **The weights.** If all equations hold, the claim is true under all weights. If equation `j` is false, then whatever
the other weights are, at most one value of weight `j` makes the claim true. So independent weights of largest mass `ε` make
it true with chance at most `ε`. -/
def Weights : Prop :=
  ∀ {F : Type} [Field F] {m n : ℕ} (E : System F m n),
    (E.Holds → ∀ w, (E.claim w).Holds (2 ^ n)) ∧
    (∀ j, E.gap j ≠ 0 → ∀ w, {a | (E.claim (update w j a)).Holds (2 ^ n)}.encard ≤ 1) ∧
    (¬ E.Holds → ∀ (ν : PMF F) (ε : ℝ≥0∞), (∀ a, ν a ≤ ε) →
      mean (each m fun _ => ν) (fun w => ind ((E.claim w).Holds (2 ^ n))) ≤ ε)

/-- **A level.** A false claim on `2k` places becomes true at two coins at most, whatever the prover sends. So a coin of
largest mass `ε` makes it true with chance at most `2ε`. -/
def Level : Prop :=
  ∀ {F : Type} [Field F], (2 : F) ≠ 0 → ∀ (k : ℕ) (c : Triple F), ¬ c.Holds (2 * k) → ∀ v μ : F × F,
    {s | (step k s v μ c).Holds k}.encard ≤ 2 ∧
    ∀ (ν : PMF F) (ε : ℝ≥0∞), (∀ a, ν a ≤ ε) → mean ν (fun s => ind ((step k s v μ c).Holds k)) ≤ 2 * ε

/-- **The last coin.** A false claim on one place gives `Δ = 0` at one coin at most, whatever value `x` the prover sends. -/
def Last : Prop :=
  ∀ {F : Type} [Field F] (c : Triple F), ¬ c.Holds 1 → ∀ x : F,
    {γ | close x γ c = 0}.encard ≤ 1 ∧
    ∀ (ν : PMF F) (ε : ℝ≥0∞), (∀ a, ν a ≤ ε) → mean ν (fun γ => ind (close x γ c = 0)) ≤ ε

/-! ## Points -/

/-- **Point is affine.** Let the signers of `S` hold points of degree `d` of each place of `X` and `Y`, of `Z` and of each
mask. Then the values that they compute by `point`, on the same public values, are points of degree `d` of `Δ`. -/
def Affine : Prop :=
  ∀ {F : Type} [Field F] {T : ℕ} (π : Places T F) (S : Finset (Fin T)) (d n : ℕ) (v : Fin n → F × F) (s : Fin n → F)
    (x γ : F) (μ : Fin n → F × F) (c : Triple F) (μ' : Fin T → Fin n → F × F) (c' : Fin T → Triple F),
    (∀ i < 2 ^ n, π.Shares S d (fun j => (c' j).X i) (c.X i)) → (∀ i < 2 ^ n, π.Shares S d (fun j => (c' j).Y i) (c.Y i)) →
    π.Shares S d (fun j => (c' j).Z) c.Z →
    (∀ l, π.Shares S d (fun j => (μ' j l).1) (μ l).1 ∧ π.Shares S d (fun j => (μ' j l).2) (μ l).2) →
      π.Shares S d (fun j => point n v s x γ (μ' j) (c' j)) (point n v s x γ μ c)

/-- The same for the check value of a view, under public weights. -/
def AffineTotal : Prop :=
  ∀ {F : Type} [Field F] {T : ℕ} (π : Places T F) (S : Finset (Fin T)) (d k : ℕ) (γ Δ : Fin k → F) (Δ' : Fin T → Fin k → F),
    (∀ p, π.Shares S d (fun j => Δ' j p) (Δ p)) → π.Shares S d (fun j => total γ (Δ' j)) (total γ Δ)

/-! ## Hiding -/
section Hiding
variable {F : Type} [Field F]

/-- An honest folding. The masks and the value `x_*` at the place `p` of `X` are drawn from `M`, and all else is fixed. -/
def real (n : ℕ) (X Y : ℕ → F) (p : ℕ) (M : PMF ((Fin n → F × F) × F)) : Prog (F × F) (fun _ => F) (Shown F n) := do
  let a ← sample M
  fold n (update X p a.2) Y a.1

/-- A folding that reads no secret: each pair and the last value are uniform, and the coins come as in `fold`. -/
def ideal [Fintype F] : (n : ℕ) → Prog (F × F) (fun _ => F) (Shown F n)
  | 0 => do
    let x ← sample (unif F)
    pure ⟨Fin.elim0, Fin.elim0, x⟩
  | n + 1 => do
    let v ← sample (unif (F × F))
    let s ← call v
    let t ← ideal n
    pure (t.cons v s)
end Hiding

/-- **The sent values are uniform.** Let the masks and `x_*` be uniform. Let the coins come from any host `h`, which sees
each pair before it gives the coin of that level, keeps any state, may know `X` and `Y`, and never gives 0 or 1. Then the
`2n` masked values, `x`, the coins and the host's last state have the same joint distribution as under `ideal`. A host that
reads a fixed list gives the case of fixed coins. The claim need not be true. -/
def Hides : Prop :=
  ∀ {F : Type} [Field F] [Fintype F] (n : ℕ) (X Y : ℕ → F) (p : ℕ), p < 2 ^ n →
    ∀ {σ : Type} (h : F × F → σ → PMF (F × σ)), (∀ v a, ∀ r ∈ (h v a).support, r.1 ≠ 0 ∧ r.1 ≠ 1) →
      ∀ a, lawWith h (real n X Y p (unif _)) a = lawWith h (ideal n) a

/-- **The same for any masks and coins.** The distance from `ideal` is at most the distance of the masks and `x_*` from
uniform, plus the chance under `ideal` that some coin is 0 or 1. -/
def HidesNear : Prop :=
  ∀ {F : Type} [Field F] [Fintype F] (n : ℕ) (X Y : ℕ → F) (p : ℕ), p < 2 ^ n → ∀ (M : PMF ((Fin n → F × F) × F))
    {σ : Type} (h : F × F → σ → PMF (F × σ)) (a : σ),
      ENNReal.ofReal (statDist (lawWith h (real n X Y p M) a) (lawWith h (ideal n) a)) ≤
        ENNReal.ofReal (statDist M (unif _)) + mean (lawWith h (ideal n) a) fun r => ind (∃ l, r.1.s l = 0 ∨ r.1.s l = 1)

end Pingo.Folding
