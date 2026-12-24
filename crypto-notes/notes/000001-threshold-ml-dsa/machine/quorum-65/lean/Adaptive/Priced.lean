import Adaptive.Stmt
/-! The bound on forgeries under adaptive corruption with all small terms as one term in the work. -/
namespace Threshold.Moulin
open Skel
open E2E (advMLWE succSTM)
open E2E.AK (advOpen)

/-- SecureA for small γ and at most 2^24 ciphertexts. Each committee that fits has at most 2^127 sets. -/
def PricedA (code : Entry → Lang.Proc) (red : (Num → Com) → AdvA (Cmd XQ) Forgery → Size → RedA) : Prop :=
  ∀ W A z γ, Within some W A z (2 ^ 127) γ → z.all 0 ≤ 2 ^ 252 → z.u ≤ z.n → z.k + z.r ≤ z.n → z.k * z.r ≤ 2 ^ 24 →
    (z.k * z.r : Nat) * γ ≤ 1 / 2 ^ 232 → γ ≤ 1 / 2 ^ 253 → let B := red W A z
    chance (stepA (codeMachine code)) (W, start _, ()) (fun o s => won (codeMachine code) s.1 s.2.1 Fips.verify o) A ≤
      21 / 20 * (z.g * (153 / 100 * (advMLWE B.dist + succSTM B.solve)) + advOpen mlkem z.k z.r B.kem) + (z.g / 2 ^ 194 + z.all 0 * (1 / 2 ^ 252 + z.g / 2 ^ 259))
end Threshold.Moulin
