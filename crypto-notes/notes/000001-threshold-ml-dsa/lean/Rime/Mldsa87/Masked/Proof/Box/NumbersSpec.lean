import Rime.Mldsa87.Masked.Proof.Figures.Defs
import Rime.Mldsa87.Proof.Dealt
import Rime.Mldsa87.Proof.Forge
/-! # The masked form at ML-DSA-87: the facts on laws that the boxes take

Figures holds real numbers and two predicates. Figures.Common and Figures.HoldsMasked list what the proofs on the
ideal box and on the box of attempts read of them. Rime.Mldsa87.Masked.Proof.Figures.Spec gives the values for a row.
A moment of order a of p against q is the sum of p^a q^(1 - a), which is exp((a - 1) R) for the Rényi divergence R. A
cost is a bound on such a moment, less 1. -/
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Core
open Classical Finset Function Shared.Games Common Rime.Mldsa87.MaskedForm.Constants
open scoped ENNReal
/-- Good marks the matrices that smooth the nonces, and Even the tables of the hash at 64 bytes that give nearly uniform
challenges. dA and dE bound the chances that A is not good and that the table is not even. a is the order of the step
to ideal rejection. e is the factor within which the image of a nonce is uniform. p0 is a lower bound on the chance
that an attempt has a pick, and cell an upper bound on the chance that a given w₁ is among its eight strings. nonce
and piece bound the divergences of the samplers from the exact laws. fF bounds the cost of one flag, and mean the mean
cost of one accepted nonce. -/
structure Figures where
  (Good : Mat → Prop) (Even : Table → Prop) (a e dA dE p0 cell nonce piece fF mean : ℝ)
variable (φ : Figures)
/-- The facts that both boxes read, for t signers, the steering parameter hidden (hid in the specification), the law of
pieces and the variances V of nonces in widths. -/
structure Figures.Common (t hidden : ℕ) (dist : PieceDist) (widths : Set ℕ) : Prop where
  order : 2 ≤ φ.a
  e : 1 ≤ φ.e ∧ φ.e ≤ 2
  half : 1 / 2 ≤ φ.p0 ∧ φ.p0 ≤ 1
  signs : 0 ≤ φ.dA ∧ 0 ≤ φ.dE ∧ 0 ≤ φ.cell ∧ 0 ≤ φ.nonce ∧ 0 ≤ φ.piece ∧ 0 ≤ φ.fF ∧ 0 ≤ φ.mean
  good : chance (unif Mat) (¬ φ.Good ·) ≤ .ofReal φ.dA
  even : chance (unif Table) (¬ φ.Even ·) ≤ .ofReal φ.dE
  /-- Under a good A, the image of a discrete Gaussian with the variances of a sum of h nonces, at any centre, is uniform
  within the factor e at each point. -/
  flat : ∀ A, φ.Good A → ∀ V ∈ widths, ∀ h, 1 ≤ h → ∀ m, Within (.ofReal φ.e) ((wide h V m).map (image A)) (unif _)
  /-- Under an even table, eight fresh values give a pick with a chance of at least p0. -/
  rate : ∀ g, φ.Even g → ∀ key C, .ofReal φ.p0 ≤ chance (pickLaw g hidden key C) (·.isSome)
  /-- For a uniform image of the last signer's nonce, a given w₁ is among the eight strings with a chance of at most cell. -/
  cell : ∀ A (off : Wrap 1) w1,
    chance (unif (Vec 8 Fq)) (fun w => ∃ j, (cells A hidden (openSum t (off + (cellOf w).wrap))).w1 j = w1) ≤ .ofReal φ.cell
  /-- The sampler of nonces, given that it does not fail, has a Rényi divergence of order 16,384 from the exact law of at
  most nonce. -/
  nonce : ∀ V ∈ widths, moment 16384 (sampLaw (32 * V, 1) (V, 1)) (wide 1 V 0) ≤ .ofReal (Real.exp (16383 * φ.nonce))
  /-- The draw of a piece, given that it does not fail, has a Rényi divergence of order 16,384 from the exact law of at
  most piece. -/
  piece : moment 16384 dist.given dist.exact ≤ .ofReal (Real.exp (16383 * φ.piece))

/-- The row's M = exp(lnMZ / Z). A signer accepts an attempt with a chance close to 1/M. -/
def rowM (ρ : Row) : ℝ := Real.exp (ρ.lnMZ / ρ.Z)
/-- The facts at a row: the common ones, and those on the accept test and on sums of nonces. y bounds M times the chance
of a set flag, less 1, and top bounds the cost of one accepted nonce at each challenge. -/
structure Figures.HoldsMasked (ρ : Row) (y top : ℝ) : Prop where
  common : φ.Common ρ.t ρ.hidden ρ.dist {ρ.V}
  above : 1 < rowM ρ ∧ 0 ≤ y ∧ 0 ≤ top
  /-- Each number of signers that can hold a piece divides L of the specification, and L is a unit mod q. -/
  weights : (∀ k, 1 ≤ k → k ≤ min ρ.t (ρ.n - ρ.t + 1) → k ∣ ρ.L) ∧ (ρ.L : Fq) ≠ 0
  /-- On a share that passes the key check, a challenge that can be picked and a nonce that the sampler can give, the cut
  changes no accept test. The cut makes the test fail once its integer reaches 2^58. -/
  cut : ∀ N, keyCheck ρ.nb ρ.nom ρ.tilt ρ.off N → ∀ c, Picked c → ∀ x ∈ (sampLaw (32 * ρ.V, 1) (ρ.V, 1)).support, ∀ u,
    acceptCut ρ c N x u = accept ρ.Z ρ.L ρ.lnMZ c N x u
  /-- Take a share s that passes the key check, a good A, a challenge c that can be picked, and an exact nonce on the
  coset of its image. The flag is close to a coin of chance 1/M, at the cost fF. An accepted nonce is close to the
  Gaussian around -c s on the same coset, at a cost charge c. Under an even table, the mean of the charge at the pick
  is at most mean. -/
  step : ∀ N, keyCheck ρ.nb ρ.nom ρ.tilt ρ.off N → ∃ charge : Challenge → ℝ, (∀ c, 0 ≤ charge c ∧ charge c ≤ top) ∧
    (∀ A, φ.Good A → ∀ c, Picked c → ∀ w, let x := onCoset A (wide 1 ρ.V 0) w
      moment φ.a (x.bind (flagLaw ρ c N)) (coin (1 / rowM ρ)) ≤ .ofReal (1 + φ.fF) ∧
      x.bind (flagLaw ρ c N) true ≠ 0 ∧ x.bind (flagLaw ρ c N) true ≤ .ofReal ((1 + y) / rowM ρ) ∧
      moment φ.a (after x (flagLaw ρ c N) (· = true)) (onCoset A (wide 1 ρ.V (centre ρ.L c N)) w) ≤ .ofReal (1 + charge c)) ∧
    ∀ g, φ.Even g → ∀ key C, avg (pickLaw g ρ.hidden key C) (·.elim 0 fun c => .ofReal (charge c)) ≤ .ofReal φ.mean
  /-- Under a good A, the sum of h nonces, each on its own coset, has at each point at most e^h times the mass of one
  wider draw on the coset of the sum. -/
  peel : ∀ A, φ.Good A → ∀ h : ℕ, 1 ≤ h → ∀ (m : Fin h → RealPair) (w : Fin h → Vec 8 Fq) x,
    ((each h fun i => onCoset A (wide 1 ρ.V (m i)) (w i)).map fun r => ∑ i, r i) x ≤
      .ofReal φ.e ^ h * onCoset A (wide h ρ.V (∑ i, m i)) (∑ i, w i) x
end Rime.Mldsa87.MaskedForm.Core
