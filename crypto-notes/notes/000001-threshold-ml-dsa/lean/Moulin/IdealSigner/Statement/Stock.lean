import Moulin.IdealSigner.Statement
/-! # The first ending, carried to EUF-CMA of the stock signer on drawn keys, nonces and matrix

Key-only forgery with `t` in full and key recovery both reduce to EUF-CMA of the stock ML-DSA-65 signer with the stock public
key. Each of the two forgers asks for `N` signatures on random messages, solves a linear program for the low part of `t`, and
runs the adversary once. The term `cone N` vanishes from `N = 2^38` on. The second forger signs with the key that it found, in up to
`2^17` passes of its own, and fails with chance at most `2^-171` (`KeyOnly.Fails`).
`Cheap` counts the calls of the inner solvers and `Quantum/LowBits` those of `reduce`. Their composition is not counted here. -/
noncomputable section
namespace Moulin.IdealSigner
open Common LowBits

/-- The sum of the two forgers' advantages against a stock signer that makes at most `L` attempts, with the losses. -/
def toStock (C : Caps) (A : Adversary) (pre : Bytes) (S : Solver) (N L : ℕ) : ℝ :=
  World.rom.euf65 false L (LowBits.reduce .rom pre S N (silent .rom ((forger C).run A))) +
  World.rom.euf65 false L (LowBits.reduce .rom pre S N (silent .rom (KeyOnly.signWith .rom pre (2 ^ 17) ((finder C).run A)))) +
  2 * (1 / 2 ^ 200 + cone N + N / 2 ^ 512) + 1 / 2 ^ 171
def ToStock : Prop := ∀ C A pre S N L, 814 ≤ L → L ≤ 2 ^ 64 → toForgery C A ≤ toStock C A pre S N L
/-- **The bound at the standard's game**, for quantum adversaries and so for classical ones (`n = d = 0`). -/
def AtStock : Prop := ∀ C α (A : Quantum.Attacker Unit Call Call.Reply Output) n d h M pre S N L, Range C α →
  A.Caps Call.isOracle 1 n d h → Sends Call.isOracle A.shadow M → n + h + M ≤ 2 ^ 256 → 814 ≤ L → L ≤ 2 ^ 64 →
  (game C .mu).chance A.shadow ≤ bound C.resharings C.attempts α
    (toStock C A.shadow pre S N L + (Gains.quantum n d h).search 1 (64 * (M + 2)) (1 / 2 ^ 512))
end Moulin.IdealSigner
