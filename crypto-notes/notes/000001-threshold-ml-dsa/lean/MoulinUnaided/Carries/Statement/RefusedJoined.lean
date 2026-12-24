import MoulinUnaided.Carries.Statement.JoinedMany
/-! # `MoulinUnaided.Refused.Joined.Statement`, read on the engine with carries

Each definition is the one of that file without the last letter `C`. Its model, ideal parts and limits are stated there, and those
of carries in `MoulinUnaided.Carries.Statement`. A name in a comment means the copy where there is one. Only the claims below are
repeated. -/
noncomputable section

section
namespace MoulinUnaided.Joined.Quantum
open Classical Common Common.Threshold Moulin _root_.Quantum
open Moulin.Engine (Crs Trapdoor World Tossed Mid)
open IdealSigner (Oracle)
variable (Q : Caps) (Z : Members) (C : Finset ℕ) (R n : ℕ)
namespace Refused
/-- The real game as code around the adversary. -/
def gameC : Code (Start Q Z C R) (Engine.Move.Reply (F := (rest Q Z C R).face)) (Forgery τ) Unit Oracle.Answer Prop where
  σ := Crs (Z.setup C R) × World (Z.setup C R) × (Refused.after Q Z C R).σ
  first _ := do let s ← Engine.draws Engine.crs; let y ← (Refused.after Q Z C R).init; pure ((y.1, s), s, ⟨[], [], [], []⟩, y.2)
  host x t := (fun r => (r.1.1, t.1, r.1.2, r.2)) <$>
    (ofCoins (Engine.answerC (rules n) t.1 (Engine.realC (rules n) t.1) x t.2.1)).serve (Refused.after Q Z C R).around t.2.2
  last f t := (model Q).bearing.unanswered 4 f t.2.2.1.1
end Refused
end MoulinUnaided.Joined.Quantum
end

section
namespace MoulinUnaided.Joined.Quantum
open Classical Common Common.Threshold Moulin _root_.Quantum
open Moulin.Engine (Crs Trapdoor World Tossed Mid)
open IdealSigner (Oracle)
variable (Q : Caps) (Z : Members) (C : Finset ℕ) (R n : ℕ)
variable {Q Z C R} (𝒜 : Forger Q Z C R)
namespace Refused
/-- **The chance of the shadow is the chance by Born's rule**, on tables that are drawn whole. -/
def PlayedC : Prop := ∀ Q Z C R n, (∀ A, Refused.forgeryC Q n A = (Env.random Oracle.law).Pr ((gameC Q Z C R n).run A ())) ∧
  Law.Pointwise (isOracle Q) (fun _ => true) 1 (gameC Q Z C R n).host ∧
  ∀ (𝒜 : Forger Q Z C R) q d h (T : Mixture (.random Oracle.law) fun _ => true), 𝒜.Caps (isOracle Q) 1 q d h →
    Refused.forgeryC Q n 𝒜.shadow = (∫⁻ ω, ∑' s, (T.part ω).start s * ((𝒜.inside (gameC Q Z C R n)).tree ()).form (T.part ω).answer
      (value (T.part ω).answer) (fun r => if r.1 then 1 else 0) 𝒜.start s ∂T.μ).toReal
/-- **A quantum forger on the engine** gives quantum solvers for the engine's LWE problems, and for MLWE and SelfTargetMSIS, or
a key-only forger against ML-DSA-65 with `t` in full or a finder of its key. `MoulinUnaided.Quantum.Solvers` names the last ones, around `liftedC`. -/
def SecureC : Prop := ∀ Q Z C R n (𝒜 : Forger Q Z C R) α q d h M, Z.Ok C → Q.names = 1 → IdealSigner.Range Q.signer α →
  Counts 𝒜 q d h M → q + h + 558 * M ≤ 2 ^ 256 → let B := (MoulinUnaided.Quantum.circuit Q C (liftedC n 𝒜 h) h M).shadow
  Refused.forgeryC Q n 𝒜.shadow ≤ Refused.totalC Q n 𝒜.shadow (IdealSigner.bound Q.resharings Q.attempts α (IdealSigner.toLattices Q.signer B) +
    MoulinUnaided.Quantum.added Q q d h M) ∧
  Refused.forgeryC Q n 𝒜.shadow ≤ Refused.totalC Q n 𝒜.shadow (IdealSigner.bound Q.resharings Q.attempts α
    (IdealSigner.toForgery Q.signer B + MoulinUnaided.Quantum.searched q d h M) + MoulinUnaided.Quantum.added Q q d h M)
/-- **In numbers**, at `2^22` resharings, `2^55` batches, `2^60` attempts, `2^140` calls and `2^128` moves. `Joined.Small` bounds the
terms of `total` that are no advantages, with this `2^-71`, by `2^-68`, for up to `2^62 + 2^55` runs and `2^40` memberships. -/
def FigureC : Prop := ∀ Q Z C R n (𝒜 : Forger Q Z C R) q d h M, Z.Ok C → MoulinUnaided.Quantum.Sized Q q d h M → Counts 𝒜 q d h M →
  let B := (MoulinUnaided.Quantum.circuit Q C (liftedC n 𝒜 h) h M).shadow
  Refused.forgeryC Q n 𝒜.shadow ≤ Refused.totalC Q n 𝒜.shadow (1.02 * (IdealSigner.toForgery Q.signer B + 1 / 2 ^ 148) ^ (0.9978 : ℝ) + 1 / 2 ^ 71) ∧
  Refused.forgeryC Q n 𝒜.shadow ≤ Refused.totalC Q n 𝒜.shadow (1.02 * (IdealSigner.toLattices Q.signer B + 1 / 2 ^ 4000) ^ (0.9978 : ℝ) + 1 / 2 ^ 71)
end Refused
end MoulinUnaided.Joined.Quantum
end

section
namespace MoulinUnaided.Joined.Many
open Common Common.Threshold Moulin Finset Classical Function
open Moulin.Engine (Tossed)
open MoulinUnaided.Layout (unlisted)
open IdealSigner (Oracle)
variable (G : ℕ) (Q : Caps) (Z : Members) (C : Finset ℕ) (R : ℕ)
variable {Q Z C R} (n : ℕ) (A : Attacker Q Z C R)
namespace Refused
/-- The chance of a forgery under any key, for at most `n` runs of the engine. -/
def forgeryC : ℝ := ((later G Q Z C R).realC (rules n)).chance A
/-- The bound, if `x` bounds the chance in the scheme's game. -/
def totalC (x : ℝ) : ℝ := (later G Q Z C R).trapdoorTermsC (rules n) A + Engine.soundnessError n +
  Engine.factor n * ((later G Q Z C R).hidingTermsC (rules n) A + x)
/-- **Down to the engine's LWE problems, and to MLWE and SelfTargetMSIS or key-only forgery for each guess.** The adversary
makes `k` calls of the oracles and `M` other moves. -/
def SecureC : Prop := ∀ (G : ℕ) (Q : Caps) (Z : Members) (C : Finset ℕ) (R n : ℕ) (A : Attacker Q Z C R) α k M, Z.Ok C →
  Q.names = 1 → IdealSigner.Range Q.signer α → (∀ i, Law.Calls (isOracle Q) (A i) k) → Sends (isOracle Q) A M →
  k + 1155 * M ≤ 2 ^ 256 → let B g := reduction Q C (atKey g C (reduceC G n A)); let bound := IdealSigner.bound Q.resharings Q.attempts α
  forgeryC G n A ≤ totalC G n A (∑ g ∈ range G, bound (IdealSigner.toLattices Q.signer (B g)) + G * Q.extra (k + 39 * M) (2 * M)) ∧
  forgeryC G n A ≤ totalC G n A (∑ g ∈ range G, bound (IdealSigner.toForgery Q.signer (B g) + hashed (k + 39 * M) (2 * M) / 2 ^ 512) +
    G * Q.extra (k + 39 * M) (2 * M))
end Refused
end MoulinUnaided.Joined.Many
end

section
namespace MoulinUnaided.Joined.Many
open Common Common.Threshold Moulin Finset Classical Function
open Moulin.Engine (Tossed)
open MoulinUnaided.Layout (unlisted)
open IdealSigner (Oracle)
variable (G : ℕ) (Q : Caps) (Z : Members) (C : Finset ℕ) (R : ℕ)
variable {Q Z C R} (n : ℕ) (A : Attacker Q Z C R)
open _root_.Quantum Joined.Quantum
namespace Refused
/-- **A quantum forger under any key.** The reduction and the engine's solvers are quantum programs with the adversary's quantum
calls and layers, and the scheme's terms are paid once for each guess. -/
def QuantumSecureC : Prop := ∀ G Q Z C R n (𝒜 : Forger Q Z C R) f α q d h M, Z.Ok C → Q.names = 1 → IdealSigner.Range Q.signer α →
  Counts 𝒜 q d h M → q + h + 1155 * M ≤ 2 ^ 256 → let B := liftedC G n 𝒜 f h; let K := later G Q Z C R
  (B.Caps Move.isOracle 1 q d h ∧ Sends Move.isOracle B.shadow M ∧ ∀ i, Same (reduceC G n 𝒜.shadow i) (B.shadow i)) ∧
  ((∀ r, Runs 𝒜 (K.forTrapdoorC (rules n) r) q d h M) ∧ ∀ i back, Runs 𝒜 (K.solvingC (rules n) i back Engine.forCkC) q d h M ∧
    (∀ j, Runs 𝒜 (K.solvingC (rules n) i back (Engine.forRkC j)) q d h M) ∧ Runs 𝒜 (K.solvingC (rules n) i back Engine.forUkC) q d h M ∧
    Runs 𝒜 (K.solvingC (rules n) i back Engine.forSkC) q d h M) ∧
  forgeryC G n 𝒜.shadow ≤ totalC G n 𝒜.shadow (∑ g ∈ range G, IdealSigner.bound Q.resharings Q.attempts α (IdealSigner.toLattices Q.signer
    (MoulinUnaided.Quantum.circuit Q C (MoulinUnaided.Quantum.guessing g C B f h M) (h + 39 * M) (2 * M)).shadow) +
      G * MoulinUnaided.Quantum.added Q q d (h + 39 * M) (2 * M))
end Refused
end MoulinUnaided.Joined.Many
end
