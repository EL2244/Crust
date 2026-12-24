import RangeKeys.Statement.Full
import ShortLived.Statement.Rows
import ShortLived.Draw
/-! # Range keys: the specification's sampler in the game with seeds

`RangeKeys.Statement.Full` takes any sampler `X.shape` with the right law, and its forger in the first game draws uniform bits
among those that give a shown lot's vector. Its claims count the calls of that forger and not its work, so they bear on a
sampler for which this draw is fast. This file names the specification's sampler and gives that draw.

A lot reads blocks of 16 bytes from `G_draw`. A coefficient with the weights `u₁, .., u_r` reads `r` blocks, one base draw
each (`ShortLived.Draw`), and is `Σ u_k x_k`. The stream of the specification holds the same blocks in another order, polynomial
by polynomial and weight by weight, so the two are one uniform string up to a fixed permutation. Here a coefficient has five
blocks in the first part and four in the second, and reads as many as it has weights. The opening follows in the stream as
17 values of 23 bits, with values of `q` or more dropped. The game reads the opening as a uniform value, so setting
`G_draw` on bytes also needs such values and dropped ones between them.

The draw back, for a vector `x`, is one draw for each coefficient: the base values from the first weight to the last, each
with weights read from the table of the base draw and the table of the sum of the weights after it, and then for each base
value a uniform block among those that give it, which is an interval of integers for the value 0 and else a set of one parity in such an interval. -/
noncomputable section
namespace RangeKeys.Sampler
open Common ShortLived ShortLived.Draw Classical Finset Function

abbrev Block := Fin 16 → Fin 256
/-- The blocks of a lot: five for each coefficient of the first part and four for each of the second. -/
abbrev Blocks := (Fin (5 * 256) → Fin 5 → Block) × (Fin (6 * 256) → Fin 4 → Block)
/-- A coefficient with the weights `ws` on the blocks `u`: blocks past the weights are not read. -/
def coef (ws : List ℕ) {k : ℕ} (u : Fin k → Block) : ℤ := ∑ j : Fin k, (ws.getD j 0 : ℤ) * signed (num (u j))
/-- A share or a nonce from its blocks. -/
def shapeOf (ws ws' : List ℕ) (b : Blocks) : Pair := (fun i => coef ws (b.1 i), fun i => coef ws' (b.2 i))
/-- The dealing of the row `r`, with `n` repeats of the test of degree. Key lots read the weights of a share and nonce lots those
of a nonce. -/
def dealing (G : Setting) (r : Row) (n : ℕ) : Full.Dealing G :=
  ⟨n, Blocks, fun a b => if a.val < G.ks then shapeOf r.s1 r.s2 b else shapeOf r.y1 r.y2 b⟩
/-- **The sampler has the law of the first game** at each row, where coefficients have at most five and four weights. -/
def Fits : Prop := ∀ (G : Setting) r, G.OnRow r → ∀ n, (dealing G r n).Fit

/-! ## The draw back -/
/-- The threshold `c_k` of the specification, for `1 ≤ k ≤ 143`, and 0 past them. -/
def thr (k : ℕ) : ℕ := thresholds.getD (k - 1) 0
/-- The weights of a coefficient as a function on its blocks, 0 past the list. -/
def weights (k : ℕ) (ws : List ℕ) : Fin k → ℕ := fun j => ws.getD j 0
/-- The weighted sum of base values. -/
def total {k : ℕ} (w : Fin k → ℕ) (zs : Fin k → ℤ) : ℤ := ∑ j, (w j : ℤ) * zs j
/-- The base values of a coefficient with value `v`, drawn from the first weight to the last. The first is drawn with its base
chance times the chance that the weights after it sum to the rest, read from the table `value` of those weights. -/
def chain : (k : ℕ) → (Fin k → ℕ) → ℤ → PMF (Fin k → ℤ)
  | 0, _, _ => pure Fin.elim0
  | k + 1, w, v => do
    let zs ← given (do let z ← base; let s ← value (List.ofFn (Fin.tail w)); pure (z, s)) fun x => w 0 * x.1 + x.2 = v
    let rest ← chain k (Fin.tail w) zs.2
    pure (Fin.cons zs.1 rest)
/-- A uniform block that gives the base value `z`. -/
def blockFor (z : ℤ) : PMF Block := given (unif Block) fun u => signed (num u) = z
/-- The blocks of one coefficient with the value `v`: its base values by the chain, then a block for each. -/
def backCoef (ws : List ℕ) (k : ℕ) (v : ℤ) : PMF (Fin k → Block) := do
  let zs ← chain k (weights k ws) v
  each k fun j => blockFor (zs j)
/-- The blocks of a lot with the vector `x`, drawn back coefficient by coefficient. -/
def back (ws ws' : List ℕ) (x : Pair) : PMF Blocks := do
  pure (← each _ fun i => backCoef ws 5 (x.1 i), ← each _ fun i => backCoef ws' 4 (x.2 i))
/-- **The draw back is uniform on the preimage.** For each vector in the sampler's range, `back` draws uniform blocks among those
that give it. The chain has the law of independent base draws given their weighted sum, and the blocks that give a base value
other than 0 are those of one parity whose other 127 bits lie between two thresholds. The value 0 takes both parities, from the first threshold up. -/
def Back : Prop := (∀ (ws ws' : List ℕ) (x : Pair), ws.length ≤ 5 → ws'.length ≤ 4 → (∃ b, shapeOf ws ws' b = x) →
    back ws ws' x = given (unif Blocks) (shapeOf ws ws' · = x)) ∧
  (∀ (k : ℕ) (w : Fin k → ℕ) (v : ℤ), value (List.ofFn w) v ≠ 0 →
    chain k w v = given (each k fun _ => base) (total w · = v)) ∧
  ∀ z : ℤ, ∀ x : ℕ, signed x = z ↔
    (z = 0 ∧ thr 1 ≤ x / 2) ∨ (0 < z ∧ x % 2 = 0 ∧ thr (z.toNat + 1) ≤ x / 2 ∧ x / 2 < thr z.toNat) ∨
      (z < 0 ∧ x % 2 = 1 ∧ thr ((-z).toNat + 1) ≤ x / 2 ∧ x / 2 < thr (-z).toNat)
/-- The tables that the draw reads are small: a sum with the weights `ws` lies within `143 Σ ws`, so the table of the weights
after the first has at most `2 · 143 · Σ + 1` entries, under 400,000 on every row. -/
def Tables : Prop := (∀ ws : List ℕ, ∀ v ∈ (value ws).support, v.natAbs ≤ 143 * ws.sum) ∧
  ∀ r ∈ rows, ∀ ws ∈ [r.s1, r.s2, r.y1, r.y2], 2 * 143 * ws.tail.sum + 1 < 400000
/-- The claim of `Full.AtRows` at the specification's sampler. -/
def AtRows : Prop := ∀ (G : Setting) E w, G.Fit E w → ∀ r, G.OnRow r → G.U ≤ 2 ^ 40 → G.Λ ≤ 2 ^ 13 → ∀ n,
  ∀ (𝒜 : Full.Adversary G (dealing G r n)) (k m' m : ℕ), Full.Asks 𝒜 m' m → (∀ i, Law.Calls Full.Move.isHash (𝒜 i) k) →
  2 * k + G.extra w m' m ≤ 2 ^ 130 →
  Full.chance 𝒜 Ending.Forged ≤ outer (Full.toBase E 𝒜) m + 1.004 * stock E (Full.toBase E 𝒜) r.widths + 1 / 2 ^ 249
/-- The claim of `Full.AtRowsQuantum` at the specification's sampler. -/
def AtRowsQuantum : Prop := ∀ (G : Setting) E w, G.Fit E w → ∀ r, G.OnRow r → G.U ≤ 2 ^ 40 → G.Λ ≤ 2 ^ 13 → ∀ n,
  ∀ (𝒜 : Quantum.Attacker ((Rho × Mat) × Keys G) (Full.Move G (dealing G r n)) Full.Move.Reply (Forgery G)) (k d h m' m c : ℕ),
  𝒜.Caps Full.Move.isHash 1 k d h → Full.Asks 𝒜.shadow m' m → k + h + G.extra w m' m ≤ c → d ≤ k → c ≤ 2 ^ 256 →
  Full.chance 𝒜.shadow Ending.Forged ≤ 1.001 * outer (Full.toBase E 𝒜.shadow) m + 1.007 * stock E (Full.toBase E 𝒜.shadow) r.widths +
    (c ^ 3 / 2 ^ 503 + (d + 1) * c / 2 ^ 377 + 1 / 2 ^ 269)
end RangeKeys.Sampler
