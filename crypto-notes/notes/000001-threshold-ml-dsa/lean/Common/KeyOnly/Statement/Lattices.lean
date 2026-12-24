import Common.KeyOnly.Statement
import Common.Ladder.Statement.Counts
/-! # The same bound, ending in lattice problems

The key-only term of `Ordinary` is at most MLWE at the key's distribution plus ML-DSA-65's SelfTargetMSIS. If the key is
a stock key plus an independent value, both terms are ML-DSA-65's own instances. For a Gaussian key they are so up to a
factor, which is under 2 from width 6.2 on (`KeySizes`) and above `2^128` at width 4. The reduction draws the added value
itself, so rung 2 can be read only where `ν` is cheap to draw and the simulator is fast, which the claim does not test.
The draw is exact, and the error of a real sampler is left out. The matrix is uniform and apart from its seed, as in
`World.rom`. -/
noncomputable section
namespace Common.KeyOnly
open Ladder
/-- Three bounds on key-only forgery by the program `B` under a key drawn from `χ`. -/
inductive Ending (B : KeyOnly .rom) : PMF Pair → ℝ → Prop
  /-- Rung 3: MLWE at the key's own distribution. -/
  | own (χ) : Ending B χ (World.rom.mlwe χ (toMlwe .rom true 55 B) + World.rom.stmsis65 (toStmsis .rom true B))
  /-- Rung 2, exactly: the key is a stock key plus a value drawn from `ν`. -/
  | sum (ν) : Ending B (conv Stock.key ν)
      (World.rom.mlwe65 (widenM ν (toMlwe .rom true 55 B)) + World.rom.stmsis65 (toStmsis .rom true B))
  /-- Rung 2, up to a factor: the key is Gaussian. -/
  | gaussian (a1 a2 u) : 2 ≤ a1 → 2 ≤ a2 → Ending B (gaussAt a1 a2 u) (Real.exp (1280 * slack a1 + 1536 * slack a2) *
      (World.rom.mlwe65 (widenM (restAt a1 a2 u) (toMlwe .rom true 55 B)) + World.rom.stmsis65 (toStmsis .rom true B)))
/-- **Forgery reduces to the lattice problems,** for classical and for quantum adversaries. The letters are those of
`Ordinary`, and `e` is one of the three bounds. An instance supplies the stages that bring its signer near the simulator,
the ratio `κ` of its key to `χ`, the counts of calls and messages, and the adversary's gains on oracles. -/
def ToLattices : Prop := ∀ (F : Signer) (C : Caps) (χ : PMF Pair) good (stages : List Stage) (κ y e : ℝ) (A : Forger F)
  (v : Gains) (N w : ℕ), (∀ s ∈ stages, s.Ok) → Close F C good (chain stages) → 0 ≤ κ → RatioLe (.ofReal κ) F.key (ideal χ) →
  0 ≤ C.ε → Light F w → Sends Sum.isLeft (fun _ : Unit => A) N → v.Bounds Sum.isLeft (fun _ : Unit => A) → 0 < y →
  Ending (toNma F A) χ e → κ * (e + v.collide 1 (N * (4 * w) + 3) (1 / 2 ^ 512) + 1 / 2 ^ 512) ≤ y →
  let n := ((C.m + 2) * w + 7) * (N + 2)
  Near (Pr (game F C A)) (chain stages y + spoilt F good) (v.freshX 1 n C.Q C.ε) (v.freshE 1 n C.Q C.ε)
end Common.KeyOnly
