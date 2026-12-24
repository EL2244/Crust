import SeedEngine.Statement.Points
import Common.Tools.Mean

/-! # The engine on seeds: the check of one ring

The check starts from a claim `Σ_s ⟨X_s, Y_s⟩ = Σ_s Z_s`, with a part for each slot. A *level* cuts the vectors into blocks, reads
them as the values of polynomials at the first nodes, keeps the inner product of these polynomials at further nodes, and folds
the claim at a random point. *Open* shows `X_s`. This file holds these steps as functions over a commutative ring. A party runs
them on its points, and the claims below read them on values in a finite local ring `Λ`, such as a finite field or a Galois
ring. The number `k` is the size of its residue field. With one slot this is section 4 of `proofs/seed-engine.md`. A *kept* value
is a mask plus a reply. In the last round, *Verdict*, each tested wire is multiplied by a shared uniform *blind*.

The chances in this file are counts on fixed values, and no game here puts a coin or a blind after the values that it tests. The
tested wires here are those of the folds. The wire `Δ_tie` of the link is one more index in `Blinds` and `VerdictTerms`. -/
noncomputable section
namespace SeedEngine
open Finset Function Classical Common
open scoped Polynomial ENNReal

/-- A claim `Σ_s ⟨X_s, Y_s⟩ = Σ_s Z_s`. -/
structure Triple (σ Λ : Type) where
  X : σ → ℕ → Λ
  Y : σ → ℕ → Λ
  Z : σ → Λ

section Steps
variable {σ Λ : Type} [CommRing Λ]

/-- The inner product of the first `n` entries. -/
def inner (n : ℕ) (X Y : ℕ → Λ) : Λ := ∑ i ∈ range n, X i * Y i

/-- The weight of node `m` in interpolation at `z` from the first `b` nodes. -/
def lag (ν : ℕ → Λ) (b m : ℕ) (z : Λ) : Λ := ∏ k ∈ (range b).erase m, (z - ν k) * Ring.inverse (ν m - ν k)

/-- `X(z)`, for the polynomial of degree under `b` whose value at node `m` is block `m`, of length `B`. -/
def fold (ν : ℕ → Λ) (b B : ℕ) (X : ℕ → Λ) (z : Λ) : ℕ → Λ := fun k => ∑ m ∈ range b, lag ν b m z * X (m * B + k)

/-- The part of slot `s` in `G(z) = Σ_s ⟨X_s(z), Y_s(z)⟩`. -/
def Triple.part (c : Triple σ Λ) (ν : ℕ → Λ) (b B : ℕ) (z : Λ) (s : σ) : Λ :=
  inner B (fold ν b B (c.X s) z) (fold ν b B (c.Y s) z)

/-- The claim after a level with the kept values `g m = G'(ν m)` for `1 ≤ m ≤ 2b - 2`, which stand in the slot `s₀`, and the coin
`z`. The value `G'(ν 0)` is `Z` less the kept values at the nodes 1 to `b - 1`, and the new `Z` is `G'(z)`. -/
def Triple.next (c : Triple σ Λ) (ν : ℕ → Λ) (b B : ℕ) (s₀ : σ) (g : ℕ → Λ) (z : Λ) : Triple σ Λ where
  X s := fold ν b B (c.X s) z
  Y s := fold ν b B (c.Y s) z
  Z s := lag ν (2 * b - 1) 0 z * c.Z s + if s = s₀ then
    ∑ m ∈ Ico 1 (2 * b - 1), lag ν (2 * b - 1) m z * g m - lag ν (2 * b - 1) 0 z * ∑ m ∈ Ico 1 b, g m else 0

/-- The *error* `D` of a claim on vectors of length `n`. -/
def Triple.error [Fintype σ] (c : Triple σ Λ) (n : ℕ) : Λ := ∑ s, (inner n (c.X s) (c.Y s) - c.Z s)

/-- The tested wires after Open with the replies `x`, by their parts in the slots: `X_t - x_t` for each slot `t`, and
`Σ_s (x_s Y_s - Z_s)`. -/
def Triple.tested (c : Triple σ Λ) (x : σ → Λ) : Option σ → σ → Λ
  | some t, s => if s = t then c.X s 0 - x s else 0
  | none, s => x s * c.Y s 0 - c.Z s

/-- The first fifteen nodes have unit differences. -/
def Nodes (ν : ℕ → Λ) : Prop := ∀ m < 15, ∀ m' < 15, m ≠ m' → IsUnit (ν m - ν m')

/-- The coin meets a node in the residue field. A preparer stops at such a coin. -/
def Meets (ν : ℕ → Λ) (z : Λ) : Prop := ∃ m < 15, ¬ IsUnit (z - ν m)

/-- The claim after levels with the block counts `bs`, where step `i` holds the kept values and the coin of level `i`. -/
def Triple.levels (ν : ℕ → Λ) (s₀ : σ) : (bs : List ℕ) → Triple σ Λ → (ℕ → (ℕ → Λ) × Λ) → Triple σ Λ
  | [], c, _ => c
  | b :: bs, c, step => levels ν s₀ bs (c.next ν b bs.prod s₀ (step 0).1 (step 0).2) fun i => step (i + 1)
end Steps

/-- **Ideals are large.** An ideal other than zero of a finite local ring has at least `k` elements. -/
def IdealSize : Prop := ∀ (Λ : Type) [CommRing Λ] [IsLocalRing Λ] [Fintype Λ] (I : Ideal Λ), I ≠ ⊥ → residues Λ ≤ Nat.card I

/-- **Few roots.** A polynomial other than zero of degree at most `d` vanishes at a uniform point with chance at most `d / k`. -/
def FewRoots : Prop := ∀ (Λ : Type) [CommRing Λ] [IsLocalRing Λ] [Fintype Λ] (g : Λ[X]) (d : ℕ), g ≠ 0 → g.natDegree ≤ d →
  mean (unif Λ) (fun z => ind (g.eval z = 0)) ≤ d / residues Λ

/-- **Weights.** Rows that are numbered by distinct pairs `(a, b)` take the weights `α_a α'_b`. If a row is not zero, the weighted
sum is zero with chance at most `2 / k`. With one uniform weight for each row the chance is at most `1 / k`. `Groups` in
`Statement.Rows` covers one weight for a group of rows along a basis. -/
def Weights : Prop := ∀ (Λ A B R : Type) [CommRing Λ] [IsLocalRing Λ] [Fintype Λ] [Fintype A] [Fintype B] [Fintype R]
  (row : R → Λ), row ≠ 0 →
    (∀ pair : R ↪ A × B, mean (unif ((A → Λ) × (B → Λ)))
      (fun α => ind (∑ p, α.1 (pair p).1 * α.2 (pair p).2 * row p = 0)) ≤ 2 / residues Λ) ∧
    mean (unif (R → Λ)) (fun α => ind (∑ p, α p * row p = 0)) ≤ 1 / residues Λ

/-- **How the error moves at a level.** Let `δ m = G(ν m) - G'(ν m)` at the kept nodes. The new error is the value at `z` of the
polynomial with these values, and with `D` less those of the nodes 1 to `b - 1` at node 0. So true kept values keep an error of
zero, and known differences give a known error. -/
def LevelError : Prop := ∀ (σ Λ : Type) [Fintype σ] [CommRing Λ] (ν : ℕ → Λ), Nodes ν → ∀ (b B : ℕ), 1 ≤ b → b ≤ 8 →
  ∀ (c : Triple σ Λ) (s₀ : σ) (g : ℕ → Λ) (z : Λ),
    let δ : ℕ → Λ := fun m => ∑ s, c.part ν b B (ν m) s - g m
    (c.next ν b B s₀ g z).error B = lag ν (2 * b - 1) 0 z * (c.error (b * B) - ∑ m ∈ Ico 1 b, δ m) +
      ∑ m ∈ Ico 1 (2 * b - 1), lag ν (2 * b - 1) m z * δ m

/-- **A level is sound.** If the error is not zero or a kept value is false, a uniform coin leaves the error zero with chance at
most `14 / k`. -/
def LevelSound : Prop := ∀ (σ Λ : Type) [Fintype σ] [CommRing Λ] [IsLocalRing Λ] [Fintype Λ] (ν : ℕ → Λ), Nodes ν →
  ∀ (b B : ℕ), 1 ≤ b → b ≤ 8 → ∀ (c : Triple σ Λ) (s₀ : σ) (g : ℕ → Λ),
    (c.error (b * B) ≠ 0 ∨ ∃ m ∈ Ico 1 (2 * b - 1), g m ≠ ∑ s, c.part ν b B (ν m) s) →
      mean (unif Λ) (fun z => ind ((c.next ν b B s₀ g z).error B = 0)) ≤ 14 / residues Λ

/-- **After Open** the tested wires generate the ideal of the error and of all `X_s - x_s`. -/
def OpenIdeal : Prop := ∀ (σ Λ : Type) [Fintype σ] [CommRing Λ] (c : Triple σ Λ) (x : σ → Λ),
  Ideal.span (Set.range fun i => ∑ s, c.tested x i s) =
    Ideal.span (insert (c.error 1) (Set.range fun s => c.X s 0 - x s))

/-- **The last mask.** Let entry `n` of `X_s` change by `u s`, with `n` below the product of the block counts. If no coin meets a
node, the last `X_s` changes by `u s` times a unit, which reads the coins only, and `Y` does not change. -/
def LastMask : Prop := ∀ (σ Λ : Type) [CommRing Λ] (ν : ℕ → Λ), Nodes ν → ∀ (s₀ : σ) (bs : List ℕ), (∀ b ∈ bs, 1 ≤ b ∧ b ≤ 8) →
  ∀ n < bs.prod, ∀ z : ℕ → Λ, (∀ i < bs.length, ¬ Meets ν (z i)) → ∃ w : Λˣ,
    ∀ (c : Triple σ Λ) (u : σ → Λ) (g g' : ℕ → ℕ → Λ) (Z' : σ → Λ),
      let c' : Triple σ Λ := ⟨fun s => update (c.X s) n (c.X s n + u s), c.Y, Z'⟩
      let d := Triple.levels ν s₀ bs c fun i => (g i, z i)
      let d' := Triple.levels ν s₀ bs c' fun i => (g' i, z i)
      (∀ s, d'.X s 0 = d.X s 0 + w * u s) ∧ d'.Y = d.Y

/-- **The blinds.** For uniform blinds `b_i`, the sum `Σ b_i Δ_i` is uniform on the ideal of the tested values. So it takes each
value with chance at most `1 / k` if a tested value is not zero. -/
def Blinds : Prop := ∀ (Λ I : Type) [CommRing Λ] [IsLocalRing Λ] [Fintype Λ] [Fintype I] (Δ : I → Λ),
  (unif (I → Λ)).map (fun b => ∑ i, b i * Δ i) = given (unif Λ) (· ∈ Ideal.span (Set.range Δ)) ∧
  (Δ ≠ 0 → ∀ y, mean (unif (I → Λ)) (fun b => ind (∑ i, b i * Δ i = y)) ≤ 1 / residues Λ)

/-- **The terms of Verdict.** Let each blind be shared with degree `f` in each slot, and each part of a tested wire with degree
`d`. Over more than `f + d` preparers the weighted terms sum to `Σ b_i Δ_i`. With folds `d = f`, and `2f + 1` preparers serve. With
no fold a party tests `⟨X(j), Y(j)⟩ - Z(j)`, so `d = 2f`, and `3f + 1` preparers serve. The blind of `X_s - x_s` is held in slot `s`
only. The other parts of this wire are zero, so any sharing of the blind serves there, such as the constant one. -/
def VerdictTerms : Prop := ∀ (H σ I Λ : Type) [Fintype σ] [Fintype I] [CommRing Λ] (π : Points H Λ) (a : σ → Λ) (f d : ℕ)
  (M : Finset H) (b : I → σ → H → Λ) (b₀ : I → Λ) (Δ : I → σ → H → Λ) (Δ₀ : I → σ → Λ), f + d < #M →
  (∀ i s, π.Shares (a s) M f (b i s) (b₀ i)) → (∀ i s, π.Shares (a s) M d (Δ i s) (Δ₀ i s)) →
    ∑ j ∈ M, ∑ s, π.weight (a s) M j * ∑ i, b i s j * Δ i s j = ∑ i, b₀ i * ∑ s, Δ₀ i s

/-- **No fold.** If all entries are shared with degree `f`, each part of the error is shared with degree `2f`. -/
def NoFold : Prop := ∀ (H σ Λ : Type) [CommRing Λ] (π : Points H Λ) (a : σ → Λ) (f n : ℕ) (M : Set H)
  (c : H → Triple σ Λ) (c₀ : Triple σ Λ) (s : σ), (∀ i, π.Shares (a s) M f (fun j => (c j).X s i) (c₀.X s i)) →
  (∀ i, π.Shares (a s) M f (fun j => (c j).Y s i) (c₀.Y s i)) → π.Shares (a s) M f (fun j => (c j).Z s) (c₀.Z s) →
    π.Shares (a s) M (2 * f) (fun j => inner n ((c j).X s) ((c j).Y s) - (c j).Z s) (inner n (c₀.X s) (c₀.Y s) - c₀.Z s)

end SeedEngine
