import RangeKeys.Statement.HashedPlain
import RangeKeys.Statement.HashedShapes
/-! # Digests, shapes and plain encodings together

The four bounds with numbers for the game of `RangeKeys.Statement.HashedShapes`, at the encodings of `RangeKeys.Statement.HashedPlain`, the
specification's sampler and the forger that reads its two random functions on demand. The setting `G` has the largest shape, and all
sessions have its number of key lots. The other limits of both files stay. -/
noncomputable section
namespace RangeKeys.Hashed.Plain
open Common ShortLived RangeKeys.Lists Classical Finset Function

/-- The specification's sampler, by kinds of lots. -/
abbrev kinds (row : Row) (repeats : ℕ) : Shapes.Kinds :=
  ⟨repeats, Sampler.Blocks, Sampler.shapeOf row.s1 row.s2, Sampler.shapeOf row.y1 row.y2⟩
/-- **The two bounds for classical adversaries.** -/
def ShapedAtRows : Prop := ∀ (G : Setting) w (s : Sized G w) row, G.OnRow row → ∀ (size most repeats : ℕ) (pre : Bytes),
  most ≤ 2 ^ 40 → let B := book G size most pre
  ∀ (𝒜 : HashedShapes.Adversary B (kinds row repeats)) (k n m t : ℕ), HashedShapes.Asks 𝒜 n m →
  (∀ i, Law.Calls HashedShapes.Move.isHash (𝒜 i) k) → 2 * k + B.more w n m ≤ t → t ≤ 2 ^ 130 → let ℬ := HashedShapes.toHashed 𝒜
  HashedShapes.chance 𝒜 ≤ forged ℬ + s.msis ℬ m + 1.004 * s.each ℬ row.widths + (1 / 2 ^ 249 + t ^ 2 * 2 ^ G.N / 2 ^ 511) ∧
  HashedShapes.chance 𝒜 ≤ forged ℬ + s.msis ℬ m + (1 + 1 / 2 ^ 23) * s.once ℬ row.widths + (1 / 2 ^ 149 + t ^ 2 * 2 ^ G.N / 2 ^ 511)
/-- **The two bounds for quantum adversaries**, at the classical shadow. -/
def ShapedAtRowsQuantum : Prop := ∀ (G : Setting) w (s : Sized G w) row, G.OnRow row → ∀ (size most repeats : ℕ) (pre : Bytes),
  most ≤ 2 ^ 40 → let B := book G size most pre
  ∀ (𝒜 : Quantum.Attacker ((Rho × Mat) × (Fin B.n → G.Γ.PK)) (HashedShapes.Move B (kinds row repeats)) HashedShapes.Move.Reply
    (Forgery B)) (k d h n m t : ℕ), 𝒜.Caps HashedShapes.Move.isHash 1 k d h → HashedShapes.Asks 𝒜.shadow n m →
  k + h + B.more w n m + 30000 * (most + 1) ≤ t → d ≤ k → t ≤ 2 ^ 256 → let ℬ := HashedShapes.toHashed 𝒜.shadow
  HashedShapes.chance 𝒜.shadow ≤ forged ℬ + 1.001 * s.msis ℬ m + 1.007 * s.each ℬ row.widths +
    (t ^ 3 / 2 ^ 503 + (d + 1) * t / 2 ^ 377 + 1 / 2 ^ 269 + t ^ 3 * 2 ^ G.N / 2 ^ 506 + t ^ 3 / 2 ^ 508) ∧
  HashedShapes.chance 𝒜.shadow ≤ forged ℬ + 1.001 * s.msis ℬ m + 1.003 * s.once ℬ row.widths +
    (t ^ 3 / 2 ^ 502 + (d + 1) * t / 2 ^ 377 + 1 / 2 ^ 149 + t ^ 3 * 2 ^ G.N / 2 ^ 506 + t ^ 3 / 2 ^ 508)
end RangeKeys.Hashed.Plain
