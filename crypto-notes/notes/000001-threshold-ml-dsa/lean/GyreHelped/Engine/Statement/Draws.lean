import GyreHelped.Engine.Statement.Lazy
/-! # The bits that the engine's simulator draws

Counts of calls do not see draws. This file counts them by size: a draw among at most `2^b` values costs `b` bits (`Draws`). The
count takes in the adversary's own draws, since the simulator runs it.

**Claims.** `Counted`: let the adversary draw at most `d` bits, call the coin hash at most `Q_c` times, and make at most `a` moves other
than calls of the two hashes, of which at most `b` start a batch and `r` a key generation. Then the simulator on cells draws at most
`d + 23 (b · batchSize + r · runSize) + 368 Q_c + a · perMove` bits. Here `perMove` pays for the entries of the private oracles and
the seed of round 3: a move needs at most `70 N + M + 3` of them, since a hand-off has at most 70 groups. It is charged for each
move, refused ones too. `Whole` is the control: the
simulator on the whole table needs at least 22 bits for each place of it.

**Figures.** With the design's lock field (`c = 11` coordinates), `perMove` is under `2^32` at `M = N = 25`, `2^38` at 128 and `2^45` at 1,024. Take
`2^64` batches and `2^32` key generations, each started at every party, and `2^72 M` moves. That is 256 moves for each start of a batch,
where a count by hand gives 72 to 82 steps, so that `2^69` signed attempts fit at any threshold.
Cells and moves then cost under `2^115`, `2^122` and `2^131` bits. A call of the coin hash costs 368
bits, the size of its answer, so the engine's `Q_c = 2^128` calls cost under `2^137` (`Figures`).

**Limits.** The count reads the number of values that a draw can take, not the work to draw it. The simulator's own draws are
uniform, or uniform with a fixed sum (`Cell.law`, `Oracle.law`). `GyreHelped.Engine.Statement.Solvers` adds the layers above
the simulator. Work is not counted. -/
noncomputable section
namespace GyreHelped.Engine.Lazy
open Classical Finset Function Common

/-- On every path the program draws at most `n` bits: a draw among at most `2^b` values costs `b`. -/
def Draws {Q α : Type} {R : Q → Type} : Prog Q R α → ℕ → Prop
  | .ret _, _ => True
  | .draw μ k, n => ∃ b ≤ n, μ.support.encard ≤ 2 ^ b ∧ ∀ x, Draws (k x) (n - b)
  | .ask _ k, n => ∀ r, Draws (k r) n
/-- The bits that one move draws beside cells, at most, for a lock field with `c` coordinates: `70 N + M + 3` entries of at most
`(N + 1)(3764 + N c) + c` field elements. -/
def perMove (M N c : ℕ) : ℕ := (70 * N + M + 3) * (23 * ((N + 1) * (3764 + N * c) + c))

/-- **The simulator on cells draws few bits.** -/
def Counted : Prop := ∀ (p : Setup) (L : Layer.LockField) (sl : Key.Slots L) (H : Bytes → Out) (expandA : Rho → Mat)
    (𝒜 : Adversary p L) (g n d Qc a b r : ℕ), L.ℓ * sl.d ≤ 3124 → Draws 𝒜 d → 𝒜.Calls (fun mv => mv matches .coin _) Qc →
    𝒜.Calls acts a → 𝒜.Calls (fun mv => mv matches .start ..) b → 𝒜.Calls (fun mv => mv matches .keygen ..) r → ∀ pk,
  Draws (toBare H expandA sl g n 𝒜 pk) (d + 23 * (b * batchSize p.M + r * runSize p.M p.N) + 368 * Qc + a * perMove p.M p.N sl.d)
/-- **The simulator on the whole table does not.** It draws at least 22 bits for each place of the table of streams. -/
def Whole : Prop := ∀ (p : Setup) (L : Layer.LockField) (sl : Key.Slots L) (H : Bytes → Out) (expandA : Rho → Mat)
    (𝒜 : Adversary p L) (g n m : ℕ) pk, Draws (Engine.toBare H expandA sl g n 𝒜 pk) m → 22 * Fintype.card (Slot p) ≤ m
/-- **The figures above.** -/
def Figures : Prop := (∀ x ∈ [(25, 32, 115), (128, 38, 122), (1024, 45, 131)], perMove x.1 x.1 11 < 2 ^ x.2.1 ∧
  23 * (2 ^ 64 * x.1 * batchSize x.1 + 2 ^ 32 * (2 * x.1) * runSize x.1 x.1) + 2 ^ 72 * x.1 * perMove x.1 x.1 11 < 2 ^ x.2.2) ∧
  368 * 2 ^ 128 < 2 ^ 137
end GyreHelped.Engine.Lazy
