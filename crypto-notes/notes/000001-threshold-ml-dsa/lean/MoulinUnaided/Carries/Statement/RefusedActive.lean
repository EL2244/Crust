import MoulinUnaided.Carries.Statement.Active
import MoulinUnaided.Refused.Active.Statement
/-! # `MoulinUnaided.Refused.Active.Statement`, read on the engine with carries

Each definition is the one of that file without the last letter `C`. Its model, ideal parts and limits are stated there, and those
of carries in `MoulinUnaided.Carries.Statement`. A name in a comment means the copy where there is one. Only the claims below are
repeated. `ToSchemeC` is a step of the proof and has no top. -/
noncomputable section
section
namespace MoulinUnaided.Active
open Common Common.Threshold Common.Channels Moulin Classical Function MoulinUnaided.Joined
open OneKey (Tools Early Late Stream Hashed PairKey keyFor seat closedC AtCaps isWhole isSmall)
open Moulin.Engine (Crs Top Piece)
open EngineWire (Limits Read naming compileParts)
open JoinedWhole (Want isBase)
open IdealSigner (Oracle)
variable (Q : Caps) {Z : Members} {C : Finset ℕ} {R : ℕ} (T : Tools (Z.setup C R)) (L : Limits) (n : ℕ) {α K₀ X : Type}
variable (κ : Capsule K₀) (σ : Slots)
variable {Q T L n κ σ}
variable [AddCommGroup (Octets 32)] [Fintype K₀] [Inhabited K₀] (party : Fin σ.U → Fin Z.n)
  (F₀ : K₀ → Half κ σ (KeyChain.Context (plan T) κ σ X) → Octets 32) (Ψ : MadeKeys.Storing T)
variable (A : PlayerC Q T L n κ σ X (Forgery τ))
namespace Refused
/-- **The chance of a forgery on real messages under an active network.** -/
def forgeryC : ℝ := chanceC party F₀ Ψ ((boardC Q T L n).bearing.unanswered 4) A
/-- What the keys cost: faults of the KEM, and the advantages against the KEM and the PRF. -/
def keyTermsC : ℝ := Crossed.faults κ σ + Crossed.terms party F₀ Ψ.prf (flat T) (gameC ((boardC Q T L n).bearing.unanswered 4) A) (.random Oracle.law)
/-- The solver against the hash. It runs the game on a random function and looks among the hashes of two inputs that clash. -/
def toHashC : Prog Oracle Oracle.Answer (Hashed (Z.setup C R) × Hashed (Z.setup C R)) :=
  (fun x => if h : ∃ y : _ × _, Hashes T y.1 x.1 ∧ Hashes T y.2 x.2 ∧ y.1 ≠ y.2 ∧ T.hash y.1 = T.hash y.2 then h.choose
    else (.inr (.inr (default, .inl .go)), .inr (.inr (default, .inl .go)))) <$>
  Crossed.toClash (flat T) (Crossed.apart (Crossed.judged party F₀ (gameC ((boardC Q T L n).bearing.unanswered 4) A)))
    (.inr (.pad, 0, 0, (⟨0, .keygen ⟨0, ∅, 0⟩, none, []⟩, ∅), []))
def collisionsC : ℝ := collision (.random Oracle.law) (fun y => pure (T.hash y)) (toHashC party F₀ A)
/-- The bound, if `x` bounds the chance in the scheme's game, for `s` steps, `m` messages and `q` calls of `G` in the engine. -/
def totalC (s m q : ℕ) (x : ℝ) : ℝ := let ν := naming L (Z.setup C R); let B := compileParts L (plainlyC party F₀ A)
  Engine.Shared.trapdoorTermsC ν (rules n) (Refused.drawn Q Z C R) B + Engine.soundnessError n +
    Engine.factor n * (Engine.Shared.hidingTermsC ν (rules n) (Refused.drawn Q Z C R) B + x) +
    EngineWire.guesses T.engine m q + 1 / 2 ^ 149 + (s + 256 * m) / 2 ^ 256 + collisionsC party F₀ A + keyTermsC party F₀ Ψ A
/-- The advantages against the engine's LWE problems alone. -/
def latticesC : ℝ := let ν := naming L (Z.setup C R); let B := compileParts L (plainlyC party F₀ A)
  (Engine.Shared.trapdoorTermsC ν (rules n) (Refused.drawn Q Z C R) B - 128 * ν.cover.card / 2 ^ 294) +
    Engine.factor n * (Engine.Shared.hidingTermsC ν (rules n) (Refused.drawn Q Z C R) B - n * 2 ^ (-135 : ℝ))
/-- **A forger under an active network is a forger against the scheme**, but for the terms of the keys, one term for the hash, the
engine's terms and the guesses. -/
def ToSchemeC : Prop := AlwaysC fun Q Z C _ _ _ _ _ _ _ _ _ _ _ party F₀ Ψ A _ s m w p _ => Z.Ok C → Injective party →
  forgeryC party F₀ Ψ A ≤ totalC party F₀ Ψ A s m (w + p) (MoulinUnaided.Refused.forgery Q C (reduceC party F₀ A))
/-- **And so solvers for the KEM, the PRF, the hash, the engine's LWE problems and ML-DSA-65's own problems.** -/
def SecureC : Prop := AlwaysC fun Q Z C _ _ _ _ _ _ _ _ _ _ _ party F₀ Ψ A k s m w p _ => ∀ α, Z.Ok C → Injective party → Q.names = 1 →
  IdealSigner.Range Q.signer α → k + 558 * (5 * s + 2 * m) ≤ 2 ^ 256 → let D := reduction Q C (reduceC party F₀ A); let M := 5 * s + 2 * m
  let bound (signer : ℝ) := totalC party F₀ Ψ A s m (w + p) (signer + Q.extra k M)
  forgeryC party F₀ Ψ A ≤ bound (IdealSigner.bound Q.resharings Q.attempts α (IdealSigner.toLattices Q.signer D)) ∧
  forgeryC party F₀ Ψ A ≤ bound (IdealSigner.bound Q.resharings Q.attempts α (IdealSigner.toForgery Q.signer D + hashed k M / 2 ^ 512))
/-- **In numbers**, at the caps of `OneKey.Figure` and `2^38` encapsulations, for a KEM that fails with a chance below `2^-174` and gives no secret with
a chance above `2^-240`. Here `ε` bounds each advantage against the KEM, and `ε'` each advantage against the PRF under one key, of solvers
with the calls of `Solvers`. The term `lattices` sums `2^93` advantages at most. -/
def FigureC : Prop := AlwaysC fun Q Z C R T L n _ _ κ σ _ _ _ party F₀ Ψ A k _ m w p _ => ∀ ε ε', Z.Ok C → Injective party →
  AtCaps Q Z L n k m w p → σ.n ≤ 2 ^ 38 → κ.failure ≤ 1 / 2 ^ 174 → Crossed.Spread κ (1 / 2 ^ 240) → 0 ≤ ε → 0 ≤ ε' →
  Crossed.Hard party F₀ Ψ.prf (flat T) (gameC ((boardC Q T L n).bearing.unanswered 4) A) (.random Oracle.law) ε ε' →
  let D := reduction Q C (reduceC party F₀ A); let rest := 2 ^ 38 * (ε + 3 * ε') + latticesC party F₀ A + collisionsC party F₀ A + 1 / 2 ^ 68
  let ν := naming L (Z.setup C R); 32 * ν.N.n + 2 * n * ((Finset.univ \ ν.N.C).card + 3) ≤ 2 ^ 93 ∧
  forgeryC party F₀ Ψ A ≤ rest + 1.03 * (IdealSigner.toLattices Q.signer D + 1 / 2 ^ 4000) ^ (0.9978 : ℝ) ∧
  forgeryC party F₀ Ψ A ≤ rest + 1.03 * (IdealSigner.toForgery Q.signer D + 1 / 2 ^ 300) ^ (0.9978 : ℝ)
end Refused
end MoulinUnaided.Active
end
