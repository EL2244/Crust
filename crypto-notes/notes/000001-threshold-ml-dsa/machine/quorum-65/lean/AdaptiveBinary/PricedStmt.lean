import AdaptiveBinary.Stmt
/-! The bound on forgeries under adaptive corruption against the work, for machine code. -/
namespace Threshold.Moulin
open Skel Processor
open E2E (advMLWE succSTM)
open E2E.AK (advOpen)

/-- As PricedA, on the binaries B. -/
def PricedOnA {ι : Type} (B : ι → Binary Entry) (code : Entry → Lang.Proc) (red : (Num → Com) → AdvA (CmdOn ι) Forgery → Size → RedA) : Prop :=
  ∀ W A z γ, Within (some ·.1) W A z (2 ^ 127) γ → A.Budget (·.cost (off B code) 0) 0 → z.all 0 ≤ 2 ^ 252 → z.u ≤ z.n → z.k + z.r ≤ z.n →
    z.k * z.r ≤ 2 ^ 24 → (z.k * z.r : Nat) * γ ≤ 1 / 2 ^ 232 → γ ≤ 1 / 2 ^ 253 → let R := red W A z
    chance (stepOnA B code) (W, start _, ()) (fun o s => won (codeMachine code) s.1 s.2.1 Fips.verify o) A ≤
      21 / 20 * (z.g * (153 / 100 * (advMLWE R.dist + succSTM R.solve)) + advOpen mlkem z.k z.r R.kem) + (z.g / 2 ^ 194 + z.all 0 * (1 / 2 ^ 252 + z.g / 2 ^ 259))
end Threshold.Moulin
