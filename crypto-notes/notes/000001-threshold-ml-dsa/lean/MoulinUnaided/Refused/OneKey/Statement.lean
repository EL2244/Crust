import MoulinUnaided.Statement.OneKey
import MoulinUnaided.Statement.MadeKeys
import MoulinUnaided.Refused.Real.Statement
/-! # Unaided Moulin under one key for each pair, for the win that commands to reshare do not void

The claims of MoulinUnaided/OneKey, for the win in which a forgery counts under each key that an honest party generated,
whatever commands were given (see MoulinUnaided/Refused/Statement). Each definition is that of the file
Statement/OneKey or MadeKeys
with the same name, with the goal of Model.bearing in place of the goal of the model. The games on the engine end with
the last step of Refused/Engine/Last. Their moves and answers are the same. The solvers for ML-DSA-65's problems are the
same. The other solvers run the same code, and judge the run by the larger win where they read it.

The engine runs sessions only on the committees of a list that is fixed before the game, each with fewer than T corrupt
parties (Members.Ok). This list is the guard. It is a premise on the deployment, which parties can keep but cannot check
for fitness, and which the specification does not make. Under it the test of the ideal preprocessing on the corrupt set,
which stands at the hand-over after the final check, refuses no task for its corrupt parties (Refused/Solvers, Blind). No game plays
a move off the list. In the protocol a true move to a committee with T corrupt parties or more hands over the key, and
this win counts the forgery, unless an honest new party ends the move with the key. A holding of the line with T corrupt
parties still excuses each message (Bearing). By reading, the list keeps the line fit, which no claim states. No control
shows that the list is needed, and no witness here reshares.

Only the claims below are restated. The steps that the proofs pass through are stated here and have no top. The plays of
OneKey/Played read the original win and have no twin here. Under made keys a read under a missing key still
voids the win, and one message on the network can cause it.
The ties to code, secrecy, robustness and blame keep the loss by commands unless another folder Refused restates them.
The counts of calls, the sizes of the added terms and the witnesses are not restated. The last claim compares the chances
with the original ones. No witness shows that a new chance is strictly larger. The comments of the definitions are the original ones. A name in
them means the definition here or in Refused/Solvers where there is one, and else the original one. The last step of rest is not read. -/
noncomputable section
section
namespace MoulinUnaided.OneKey
open Common Common.Threshold Common.Channels Moulin Classical Function MoulinUnaided.Joined
open Moulin.Engine (Crs Top Piece)
open EngineWire (Limits Handle naming compileParts drawingParts)
open JoinedWhole (Want isBase Attacker)
open IdealSigner (Oracle)
variable (Q : Caps) {Z : Members} {C : Finset ℕ} {R : ℕ} (T : Tools (Z.setup C R)) (L : Limits) (n : ℕ) {α : Type}
variable {Q T L n}
variable (A : Player Q T L n (Forgery τ))
namespace Refused
/-- **The chance of a forgery on real messages in all rounds**, and the same with a random function in place of the PRF. -/
def forgery : ℝ := chance ((board Q T L n).bearing.unanswered 4) A
def random : ℝ := (Env.random Oracle.law).Pr (aside (fun _ => unif Stream) (game ((board Q T L n).bearing.unanswered 4) A))
/-- Two solvers against the hash: on the inputs of the engine's rounds, and on those of the later rounds. -/
def toHash : Prog Oracle Oracle.Answer (Hashed (Z.setup C R) × Hashed (Z.setup C R)) := Prod.map .inl .inl <$>
  EngineWire.toHash (Refused.after Q Z C R) (EngineWire.openParts (rules n) L (Refused.after Q Z C R) (drawingParts T.wider (lower A)))
def toHash' : Prog Oracle Oracle.Answer (Hashed (Z.setup C R) × Hashed (Z.setup C R)) :=
  (fun p => Prod.map .inr .inr (parting T.later.hash (readView p.1).1 (readView p.2).1 (readView p.1).2 (readView p.2).2)) <$>
    aside (fun _ => unif _) (toCollision (τ := τ) (Γ := T.suite)
      (openGame (board Q T L n) C (logged ((board Q T L n).bearing.unanswered 4)) (lifted A)) ((⟨0, .keygen ⟨0, ∅, 0⟩, none, []⟩, ∅), []))
def collisions : ℝ := collision (.random Oracle.law) (fun y => pure (T.hash y)) (toHash A) +
  collision (.random Oracle.law) (fun y => pure (T.hash y)) (toHash' A)
/-- The bound on a random function, if `x` bounds the chance in the scheme's game, for `m` messages and `q` calls of `G` in the engine. -/
def total (m q : ℕ) (x : ℝ) : ℝ := let ν := naming L (Z.setup C R); let B := compileParts L (drawingParts T.wider (lower A))
  Engine.Shared.trapdoorTerms ν (rules n) (Refused.drawn Q Z C R) B + Engine.soundnessError n +
    Engine.factor n * (Engine.Shared.hidingTerms ν (rules n) (Refused.drawn Q Z C R) B + x) +
    collisions A + EngineWire.guesses T.engine m q + 1 / 2 ^ 149
/-- The advantages against the engine's LWE problems alone. -/
def lattices : ℝ := let ν := naming L (Z.setup C R); let B := compileParts L (drawingParts T.wider (lower A))
  (Engine.Shared.trapdoorTerms ν (rules n) (Refused.drawn Q Z C R) B - 128 * ν.cover.card / 2 ^ 294) +
    Engine.factor n * (Engine.Shared.hidingTerms ν (rules n) (Refused.drawn Q Z C R) B - n * 2 ^ (-135 : ℝ))
/-- The term for the PRF, under all keys of honest pairs in all rounds. -/
def prfTerm : ℝ := prfMany (.random Oracle.law) T.prf (game ((board Q T L n).bearing.unanswered 4) A)
/-- **On a random function, a forger on real messages is a forger against the scheme**, but for two terms for the hash, the engine's
terms and the guesses. By definition `forgery A` is `random A + prfTerm A`. -/
def ToScheme : Prop := Always fun Q Z C _ _ _ _ A _ _ m w p => Z.Ok C → random A ≤ total A m (w + p) (MoulinUnaided.Refused.forgery Q C (reduce A))
/-- **And so solvers for the PRF, the hash, the engine's LWE problems and ML-DSA-65's own problems.** -/
def Secure : Prop := Always fun Q Z C _ _ _ _ A k s m w p => ∀ α, Z.Ok C → Q.names = 1 → IdealSigner.Range Q.signer α →
  k + 558 * (5 * s + 2 * m) ≤ 2 ^ 256 → let D := reduction Q C (reduce A); let M := 5 * s + 2 * m
  let bound (signer : ℝ) := total A m (w + p) (signer + Q.extra k M) + prfTerm A
  forgery A ≤ bound (IdealSigner.bound Q.resharings Q.attempts α (IdealSigner.toLattices Q.signer D)) ∧
  forgery A ≤ bound (IdealSigner.bound Q.resharings Q.attempts α (IdealSigner.toForgery Q.signer D + hashed k M / 2 ^ 512))
/-- **In numbers**, on a random function and at the order `2^12`. All terms that are no advantages, the ideal signer's own among them,
stay below `2^-68`, and `lattices` sums `2^93` advantages at most. -/
def Figure : Prop := Always fun Q Z C R _ L n A k _ m w p => Z.Ok C → AtCaps Q Z L n k m w p → let D := reduction Q C (reduce A)
  let ν := naming L (Z.setup C R); 32 * ν.N.n + 2 * n * ((Finset.univ \ ν.N.C).card + 3) ≤ 2 ^ 93 ∧
  random A ≤ lattices A + collisions A + 1.03 * (IdealSigner.toLattices Q.signer D + 1 / 2 ^ 4000) ^ (0.9978 : ℝ) + 1 / 2 ^ 68 ∧
  random A ≤ lattices A + collisions A + 1.03 * (IdealSigner.toForgery Q.signer D + 1 / 2 ^ 300) ^ (0.9978 : ℝ) + 1 / 2 ^ 68
end Refused
end MoulinUnaided.OneKey
end

section
namespace MoulinUnaided.MadeKeys
open Common Common.Threshold Common.Channels Moulin Classical Function MoulinUnaided.Joined MoulinUnaided.OneKey
open Moulin.Engine (Piece)
open EngineWire (Limits)
open IdealSigner (Oracle)
variable {Q : Caps} {Z : Members} {C : Finset ℕ} {R : ℕ} (T : Tools (Z.setup C R)) {L : Limits} {n : ℕ} {α K₀ X : Type}
variable (Q L n) (κ : Capsule K₀) (σ : Slots)
variable {Q T L n κ σ}
variable [AddCommGroup (Octets 32)] [Fintype K₀] [Inhabited K₀] (party : Fin σ.U → Fin Z.n)
  (F₀ : K₀ → Half κ σ (KeyChain.Context (plan T) κ σ X) → Octets 32) (Ψ : Storing T)
variable (A : Starting Q T L n κ σ X (Forgery τ))
namespace Refused
/-- **The chance of a forgery on real messages under made keys**, and what the keys cost. -/
def forgery : ℝ := chance party F₀ Ψ ((board Q T L n).bearing.unanswered 4) A
def keyTerms : ℝ := KeyChain.faults κ σ + KeyChain.terms party F₀ Ψ.prf (game ((board Q T L n).bearing.unanswered 4) A) (.random Oracle.law)
abbrev Always (p : ∀ (Q : Caps) (Z : Members) (C : Finset ℕ) (R : ℕ) (T : Tools (Z.setup C R)) (L : Limits) (n : ℕ),
    (forgery keyTerms : ℝ) → (alone : Player Q T L n (Forgery τ)) → Prop) : Prop :=
  ∀ Q Z C R T L n (K₀ X : Type) (κ : Capsule K₀) (σ : Slots) [AddCommGroup (Octets 32)] [Fintype K₀] [Inhabited K₀] party F₀ Ψ
    (A : Starting Q T L n κ σ X (Forgery τ)), p Q Z C R T L n (forgery party F₀ Ψ A) (keyTerms party F₀ Ψ A) (alone F₀ A)
/-- **A forger under made keys gives one in the game of `OneKey` on a random function.** -/
def ToRandom : Prop := Always fun _ _ _ _ _ _ _ forgery keyTerms B => forgery ≤ Refused.random B + keyTerms
/-- **And so solvers for the KEM, the PRF, the hash, the engine's LWE problems and ML-DSA-65's own problems.** -/
def Secure : Prop := Always fun Q Z C _ _ _ _ forgery keyTerms B => ∀ k s m w p α, OneKey.Bounded B k s m w p → Z.Ok C → Q.names = 1 →
  IdealSigner.Range Q.signer α → k + 558 * (5 * s + 2 * m) ≤ 2 ^ 256 → let D := reduction Q C (reduce B); let M := 5 * s + 2 * m
  let bound (signer : ℝ) := OneKey.Refused.total B m (w + p) (signer + Q.extra k M) + keyTerms
  forgery ≤ bound (IdealSigner.bound Q.resharings Q.attempts α (IdealSigner.toLattices Q.signer D)) ∧
  forgery ≤ bound (IdealSigner.bound Q.resharings Q.attempts α (IdealSigner.toForgery Q.signer D + hashed k M / 2 ^ 512))
/-- **In numbers**, at the caps of `OneKey.Figure`. The terms of the keys stay outside the figure. -/
def Figure : Prop := Always fun Q Z C _ _ L n forgery keyTerms B => ∀ k s m w p, OneKey.Bounded B k s m w p → Z.Ok C →
  AtCaps Q Z L n k m w p → let D := reduction Q C (reduce B)
  forgery ≤ keyTerms + Refused.lattices B + Refused.collisions B + 1.03 * (IdealSigner.toLattices Q.signer D + 1 / 2 ^ 4000) ^ (0.9978 : ℝ) + 1 / 2 ^ 68 ∧
  forgery ≤ keyTerms + Refused.lattices B + Refused.collisions B + 1.03 * (IdealSigner.toForgery Q.signer D + 1 / 2 ^ 300) ^ (0.9978 : ℝ) + 1 / 2 ^ 68
end Refused
end MoulinUnaided.MadeKeys
end

namespace MoulinUnaided.Refused
set_option synthInstance.maxSize 2048 in
/-- For each argument, the chances are at least those of the games as they stand. -/
def OneKeyLarger : Prop :=
  @OneKey.forgery ≤ @OneKey.Refused.forgery ∧ @OneKey.random ≤ @OneKey.Refused.random ∧
  @MadeKeys.forgery ≤ @MadeKeys.Refused.forgery
end MoulinUnaided.Refused
