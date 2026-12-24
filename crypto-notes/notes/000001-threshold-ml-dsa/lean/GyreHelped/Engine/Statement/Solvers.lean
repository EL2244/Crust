import GyreHelped.Engine.Statement.Draws
/-! # The bits that each solver of the engine's bounds draws

`GyreHelped.Engine.Statement.Draws` counts the bits that the simulator on cells draws. This file adds the layers above it, so that
the count covers each forger and distinguisher in `Lazy.Unforgeable` and `Lazy.Unforgeable65` whole.

**The claims.** `Solvers`: beside the simulator's count, a solver draws `atStart` bits once (a key, a widening and `N` shares of a key),
14,720 bits for each call of `G`, and `perRound` bits for each other move. Most of `perRound` is the coin that decides whether an attempt
asks the signer (`Gyre.Online.asks`): for a signer with `P` passes, a loop of `208 P` turns with up to `P` simulated passes each. This is
the loop's cap, and it is charged for each move, whether or not the move starts an attempt. No witness reaches it. The adversary's
bits, its moves and its starts at all parties are no premise of either bound on forgery.

**What the layers draw.** Uniform vectors, views and shares, values uniform in a box (keys, masks, nonces and the widening), a
uniform index for each turn of the coin's loop, one biased coin for each attempt, and samples of three short programs: an attempt, its view, and the fit to a signature. `Solvers`
charges such a sample by the values that it can take, and `Short` counts the draws of the programs themselves, which `perRound`
already covers.

**Figures** (`SolverFigures`). With the design's lock field and `P = 814`, `atStart` is under `2^37` and `perRound` under `2^44` for `N` up to
1,024. The `2^72 M` moves of that file add under `2^120`, `2^123` and `2^126` bits at `M = N = 25`,
128 and 1,024. A call of `G` costs the size of its answer. With `2^128` calls of each hash, `2^64` batches and `2^32` key generations started
at every party, and `2^93` moves, the whole count is under `2^142` bits beside the adversary's own. Calls of `G` lead it. By a hand count,
`2^64` full batches with every lane signed need under `2^91` moves at any threshold.

**Limits.** As in that file, the count reads the number of values that a draw can take. It does not count fair bits (a coin of any
chance costs one), and it does not say that a draw is easy to make: that rests on the list above, which is read off the programs.
Links are ideal, and work is not counted. -/
noncomputable section
namespace GyreHelped.Engine.Lazy
open Classical Finset Function Common

/-- The bits that the layers draw once, at most, for a lock field with `c` coordinates: a key, a widening, and `N` shares of a key. -/
def atStart (N c : ℕ) : ℕ := 23 * (2 * 2816 + N * (1280 + N * 256 * c))
/-- The bits that the layers draw for one round of signing, at most, for a signer with `P` passes. -/
def perRound (P N c : ℕ) : ℕ := 208 * P * (P * (23 * 2816 + 1)) + 1 + 23 * (1280 * P + 5632 + 128 * 4352 + (N + 1) * (3764 + N * c))

/-- **Each solver draws few bits.** Let the adversary draw at most `d` bits, call the coin hash and `G` at most `Q_c` and `Q_G` times, and make
at most `a` other moves, `b` of them starts of batches and `r` of key generations. Then the forger of the stock signer and the three
distinguishers of each attempt `τ`, widened or not, draw at most `bits`. -/
def Solvers : Prop := ∀ (p : Setup) (lock : Layer.LockField) (sl : Key.Slots lock) (H : Bytes → Out) (expandA : Rho → Mat)
    (𝒜 : Adversary p lock) (g n d Qc QG a b r passes : ℕ), lock.ℓ * sl.d ≤ 3124 → Draws 𝒜 d →
    𝒜.Calls (fun mv => mv matches .coin _) Qc → 𝒜.Calls (fun mv => mv matches .oracle _) QG → 𝒜.Calls acts a →
    𝒜.Calls (fun mv => mv matches .start ..) b → 𝒜.Calls (fun mv => mv matches .keygen ..) r →
  let B₁ := Layer.toOnline H expandA p.T (Bare.toLayer H expandA lock p.Cs (toBare H expandA sl g n 𝒜))
  let B₂ := Online.toWrapped H expandA B₁
  let bits := d + 23 * (b * batchSize p.M + r * runSize p.M p.N) + 368 * Qc + a * perMove p.M p.N sl.d +
    14720 * QG + a * perRound passes p.N sl.d + atStart p.N sl.d
  (∀ pk, Draws (prep.toStock H expandA passes B₂ pk) bits) ∧
  ∀ τ A y, (∀ fromView, Draws (Online.lieTest H expandA fromView B₁ τ A y) bits ∧
      Draws (Ladder.widenM widening (Online.lieTest H expandA fromView B₁ τ) A y) bits) ∧
    Draws (prep.test H expandA passes B₂ τ A y) bits ∧ Draws (Ladder.widenM widening (prep.test H expandA passes B₂ τ) A y) bits
/-- **The three short programs draw few bits themselves.** -/
def Short : Prop := ∀ (H : Bytes → Out) A s b t d mu σ, Draws (view (LowerBounds.Exact.fixedHash H) A s b d mu) (23 * 2816) ∧
  Draws (attempt (LowerBounds.Exact.fixedHash H) A s d mu) (23 * 5632) ∧ Draws (fit (LowerBounds.Exact.fixedHash H) A t d σ) (23 * 5632)
/-- **The figures above.** -/
def SolverFigures : Prop := (∀ N ≤ 1024, atStart N 11 < 2 ^ 37 ∧ perRound 814 N 11 < 2 ^ 44) ∧
  (∀ x ∈ [(25, 120), (128, 123), (1024, 126)], 2 ^ 72 * x.1 * perRound 814 x.1 11 + atStart x.1 11 < 2 ^ x.2) ∧
  ∀ M ∈ [25, 128, 1024], 23 * (2 ^ 64 * M * batchSize M + 2 ^ 32 * (2 * M) * runSize M M) + 368 * 2 ^ 128 + 2 ^ 93 * perMove M M 11 +
    14720 * 2 ^ 128 + 2 ^ 93 * perRound 814 M 11 + atStart M 11 < 2 ^ 142
end GyreHelped.Engine.Lazy
