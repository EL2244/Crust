import Common.Hardness
/-! # Exact tests on a tile

A secret point `x` is uniform on a finite set `P`, the tile. On a pass the parties release `z = x - c s`. If a simulation with
no key is exact, each released point must be possible under every key, so the tile loses a strip along its faces. A
product of sets loses at least `2β` values in each coefficient, as a box does. For other tiles, volume alone proves only a small
loss: a rate of at most 0.991 on the first block, where the cube gives 0.62. The test may be public or secret. The claims
hold for one challenge, and the mean over challenges follows for a challenge drawn apart from `x`.

Limits. The simulation reads neither the key nor `t`, and it has no error. A negligible error allows a margin below `β`. A
nonce that is not uniform on its tile lies outside, and can lose less. On the second block `x` stands for a masked value. -/
set_option maxRecDepth 4000
noncomputable section
namespace LowerBounds.Nonce.Tiles
open Common Classical Finset
open scoped ENNReal
variable {n : ℕ}

/-- One attempt under the challenge `c`. Given the key `s` and the point `x`, it passes with chance `pass s x`. -/
structure Test (n : ℕ) where
  tile : Finset (Vec n ℤ)
  c : Fin 256 → ℤ
  pass : Vec n ℤ → Vec n ℤ → ℝ≥0∞
  pass_le : ∀ s x, pass s x ≤ 1
variable (T : Test n)
/-- The chance of a pass under the key `s`. -/
def Test.rate (s : Vec n ℤ) : ℝ≥0∞ := (∑ x ∈ T.tile, T.pass s x) / #T.tile
/-- The chance that the attempt passes and releases `z`. -/
def Test.shown (s z : Vec n ℤ) : ℝ≥0∞ :=
  if z + scale T.c s ∈ T.tile then T.pass s (z + scale T.c s) / #T.tile else 0
/-- The released measure is the same for all keys with coefficients in `[-4, 4]`. -/
def Test.KeyFree : Prop := ∀ s s', size s ≤ 4 → size s' ≤ 4 → T.shown s = T.shown s'
/-- The points that every key lifts into the tile. -/
def core (P : Finset (Vec n ℤ)) (c : Fin 256 → ℤ) : Finset (Vec n ℤ) := {z ∈ P | ∀ s, size s ≤ 4 → z + scale c s ∈ P}

/-- **The shared mass.** An exact test passes with chance at most the share of the core in the tile. -/
def SharedMass : Prop := ∀ n (T : Test n) s, T.KeyFree → size s ≤ 4 → T.rate s ≤ #(core T.tile T.c) / #T.tile

/-- **Product tiles.** For a challenge with 49 coefficients `±1`, a product of sets of sizes `W_i` has a core of at most
`∏ (W_i - 2β)` points, with `β = 196`. -/
def ProductTiles : Prop :=
  ∀ n (S : Fin (n * 256) → Finset ℤ), ∀ c ∈ Ball, #(core (Fintype.piFinset S) c) ≤ ∏ i, (#(S i) - 392)

/-- **Uniform boxes.** On a box of side `w`, an exact test passes with chance at most `(1 - 2β/w)^m`, for `m` coefficients. On
the first block, 19 secret bits per coefficient give a rate under 0.385. -/
def UniformBox : Prop :=
  ∀ n (T : Test n) (a : Vec n ℤ) (w : ℕ) s, T.c ∈ Ball → T.tile = Fintype.piFinset (fun i => Ico (a i) (a i + w)) →
    T.KeyFree → size s ≤ 4 →
    T.rate s ≤ ((w - 392 : ℕ) / w : ℝ≥0∞) ^ (n * 256) ∧ (n = 5 → w = 2 ^ 19 → T.rate s ≤ 385 / 1000)

/-- **Any tile.** Let `c ≠ 0`, and let each coset of the lattice of multiples of `c` hold at most `ρ^m` points of the tile, for
`m` coefficients. Then the core holds a share of at most `(1 - 8/ρ)^m`. A tile of `W^m` points may take `ρ = W`. If the tile
spreads evenly over the cosets, `ρ^m` is `W^m` over their number. -/
def AnyTile : Prop :=
  ∀ n (P : Finset (Vec n ℤ)) (c : Fin 256 → ℤ) (ρ : ℝ), c ≠ 0 → 0 < ρ →
    (∀ x₀ : Vec n ℤ, (#{x ∈ P | ∃ y, x = x₀ + scale c y} : ℝ) ≤ ρ ^ (n * 256)) →
    (#(core P c) : ℝ) ≤ #P * max (1 - 8 / ρ) 0 ^ (n * 256)

end LowerBounds.Nonce.Tiles
