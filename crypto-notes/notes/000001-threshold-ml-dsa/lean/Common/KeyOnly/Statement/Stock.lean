import Common.KeyOnly.Statement
import Common.LowBits.Statement
/-! # The classical bound, ending in the standard's own game

For an adversary with `q` classical calls of the hash and a key of ML-DSA-65's distribution, the bound ends in EUF-CMA of
the stock signer with `t₁` alone public. The forger asks for `M` signatures on random messages, solves a linear program for
`t₀`, and runs the adversary once beside the simulator. The term `cone M` is under `2^-256` at `M = 2^38` (`LowBits.Count`). -/
noncomputable section
namespace Common.KeyOnly
open LowBits
/-- The letters are those of `Ordinary`, with the gains written out for `q` classical calls. The end is EUF-CMA of the internal
functions on all byte strings, with keys and nonces drawn. -/
def ToStock : Prop := ∀ (F : Signer) (C : Caps) good (stages : List Stage) (κ y : ℝ) (A : Forger F) (q N w L M : ℕ) pre
  (S : Solver), (∀ s ∈ stages, s.Ok) → Close F C good (chain stages) → 0 ≤ κ → RatioLe (.ofReal κ) F.key (ideal Stock.key) →
  0 ≤ C.ε → Light F w → Sends Sum.isLeft (fun _ : Unit => A) N → Law.Calls Sum.isLeft A q → 814 ≤ L → L ≤ 2 ^ 64 → 0 < y →
  let n : ℝ := q + (N * (4 * w) + 3 : ℕ); let n' : ℝ := q + (((C.m + 2) * w + 7) * (N + 2) : ℕ)
  κ * (World.rom.euf65 false L (reduce .rom pre S M (silent .rom (toNma F A))) + (1 / 2 ^ 200 + cone M + M / 2 ^ 512) +
    n * (n - 1) / 2 / 2 ^ 512 + 1 / 2 ^ 512) ≤ y →
  Pr (game F C A) ≤ chain stages y + spoilt F good + n' * C.Q * C.ε
end Common.KeyOnly
