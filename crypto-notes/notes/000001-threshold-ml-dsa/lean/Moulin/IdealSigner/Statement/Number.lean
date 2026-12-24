import Moulin.IdealSigner.Statement.Strong
/-! # The three figures at one price

Each `Figure` bounds a win by a power of the sum `Y` of the solvers' advantages. `Priced` also reads from right to left: `Y` is at least a fixed share of any win
above `2^-126`. One adversary fixes the challenge, `z = 0` and the hints, and varies the message, as under a stock key. The figures bound its win too, so they lie above
the chance of this search among the challenges on a kept key, and its `Y` above that share of it. The chance is an estimate outside Lean, and
`MoulinTracked.Signer.Number.Searched` has its arithmetic at the same cap of `2^180` calls. -/
noncomputable section
namespace Moulin.IdealSigner.Number
open Common

/-- **The signer costs 0.33 bit at most** against the sum `Y`, and 1.68 bits in the late and in the strong game, down to `Y = 2^-128`, under the premises of `Figure`. -/
def Priced : Prop := ∀ C n d h M, Range C 4096 → C.resharings ≤ 2 ^ 22 → d ≤ n → n + h + 64 * (M + 2) ≤ 2 ^ 180 →
  (∀ A : Quantum.Attacker Unit Call Call.Reply Output, A.Caps Call.isOracle 1 n d h → Sends Call.isOracle A.shadow M →
    (∀ Y ∈ [toForgery C A.shadow, toLattices C A.shadow], (game C .mu).chance A.shadow ≤ 1.25 * max Y (1 / 2 ^ 128)) ∧
    ∀ Y ∈ [Released.toForgery C A.shadow, Released.toLattices C A.shadow],
      (Released.game C .mu).chance A.shadow ≤ 3.2 * max Y (1 / 2 ^ 128)) ∧
  ∀ A : Quantum.Attacker Unit Call Call.Reply (Output × Sig), A.Caps Call.isOracle 1 n d h → Sends Call.isOracle A.shadow M →
    ∀ Y ∈ [Strong.toForgery C A.shadow, Strong.toLattices C A.shadow], (Strong.game C .mu).chance A.shadow ≤ 3.2 * max Y (1 / 2 ^ 128)
end Moulin.IdealSigner.Number
