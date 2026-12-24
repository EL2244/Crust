import ExactSeeds.Prep.Statement.Passes
/-! # The calls of an honest batch, by kind

The counts of `Statement.Passes` take one number for hashes, steps, salts and tests. Here each kind has a number of its own. The
environment is that of `SeedEngine.Statement.Honest`, which runs the first batch of the game.

The figure for `2⁶⁴` signatures is arithmetic on these counts. No run of many batches is played. Calls of an adversary, of runs after
the message and of key generation come on top. -/
noncomputable section
namespace ExactSeeds.Prep.Design
open SeedEngine.Setting (Counts)

/-- The calls of one honest batch among `n` holders. The coordinator hashes the name and keeps the view, and it runs the trees of corrupt
holders. Each holder takes one step for the start, for Join and for each round, draws one salt, and tests Join and Verdict. -/
def apart {G : SeedEngine.Setting} (p : G.Plan) : Counts :=
  let n := Fintype.card G.H
  { hashes := 1 + (p.prog.last + 1) * ((n + 1) * (2 + n * SeedEngine.parts G.deep))
    steps := n * (p.prog.last + 2), salts := n, tests := 2 * n, names := 1 }
/-- The counts of `m` such batches. -/
def repeated (m : ℕ) (c : Counts) : Counts := ⟨m * c.hashes, m * c.steps, m * c.salts, m * c.tests, m * c.names⟩
/-- The batches for `2⁶⁴` signatures, at 5.14 attempts for each signature and 32 attempts in a batch. This is about `2^61.4`. -/
def batches : ℕ := 514 * 2 ^ 64 / 3200 + 1

/-- **An honest batch keeps to these counts,** if its program has the sizes and layouts that the engine asks for. -/
def Apart : Prop := ∀ (G : SeedEngine.Setting) [G.Chosen] (X : G.Profile) (p : G.Plan), p.prog.Shape X → (apart p).Bound (p.run X)
/-- **The caps hold the batches for `2⁶⁴` signatures.** Among nine holders, with at most 151 rounds before Verdict and trees of at most 28
layers, a batch makes at most 18 tests, and the counts of all batches stay within `2¹²⁷` hashes, `2¹⁰⁰` steps, `2¹²⁸` salts, `2⁸⁰` tests and
`2⁶⁴` names. -/
def ManyBatches : Prop := ∀ (G : SeedEngine.Setting) (p : G.Plan), Fintype.card G.H = 9 → p.prog.last ≤ 151 → G.deep ≤ 28 →
  let c := repeated batches (apart p)
  (apart p).tests = 18 ∧ 514 * 2 ^ 64 ≤ 100 * (32 * batches) ∧
    c.hashes ≤ 2 ^ 127 ∧ c.steps ≤ 2 ^ 100 ∧ c.salts ≤ 2 ^ 128 ∧ c.tests ≤ 2 ^ 80 ∧ c.names ≤ 2 ^ 64
end ExactSeeds.Prep.Design
