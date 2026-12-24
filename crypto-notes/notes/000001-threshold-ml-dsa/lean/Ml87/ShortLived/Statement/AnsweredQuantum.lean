import Ml87.ShortLived.Statement.Answered
import Ml87.ShortLived.Statement.Quantum
-- A copy of `ShortLived.Statement.AnsweredQuantum` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # Sessions count once asked for, or deciding: quantum adversaries

The claims of `ShortLived.Statement.Quantum` for the game of `ShortLived.Statement.Answered`. The guess `skip i` passes each call of `H`
on and changes only classical moves, and the last test reads the table of set points at classical points, so the
reductions keep the counts of `ShortLived.Solvers`. -/
noncomputable section
namespace ShortLived.Answered
open Common ShortLived

/-- The game answers a call of `H` by that one call. The cut changes nothing below an adversary that outputs at most `w`
signatures, and for each guess `i` both reductions are solvers. -/
def Solvers : Prop := ∀ (S : Signer) (W : Widths) (w i : ℕ),
  (∀ a, Law.Pointwise Move.isHash (fun _ => true) 1 (step S a)) ∧
  (∀ 𝒜 : Adversary S, (∀ a, Leaves (fun r => r.2.length ≤ w) (𝒜 a)) → cut w (skip i 𝒜) = skip i 𝒜) ∧
  Solves (fun (𝒜 : Adversary S) (x : (Rho × Mat) × Vec 8 Fq) => toKey W (cut w (skip i 𝒜)) x.1 x.2) S.cap (S.cap + 7 * w + 2) ∧
  Solves (fun (𝒜 : Adversary S) (x : (Rho × Mat) × Vec 8 Fq) => toSis W (cut w (skip i 𝒜)) x.1 x.2) S.cap (S.cap + 3 * w + 2)
/-- **The bound against a quantum adversary** with at most `q` quantum calls of `H` in `d` layers, `h` classical calls and `w`
signatures in its output. -/
def BoundQuantum : Prop := ∀ (S : Signer) (W : Widths) (eS μ : ℝ), S.Fit W eS μ →
  ∀ (𝒜 : Quantum.Attacker (Rho × Mat) (Move S.X S.Off) Move.Reply (Bytes × List Sig)) (q d h w : ℕ),
  𝒜.Caps Move.isHash 1 q d h → (∀ a, Leaves (fun r => r.2.length ≤ w) (𝒜.shadow a)) →
  chance S 𝒜.shadow ≤ side S W eS μ ((Rules.quantum q d h).set 1 (4 * S.cap + 8 * w + 6) S.cap (S.cap * μ)) 𝒜.shadow
end ShortLived.Answered
