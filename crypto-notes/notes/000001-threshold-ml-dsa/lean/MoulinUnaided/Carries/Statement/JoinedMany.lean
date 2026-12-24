import MoulinUnaided.Carries.Statement.JoinedQuantum
/-! # `MoulinUnaided.Statement.JoinedMany`, read on the engine with carries

Each definition is the one of that file without the last letter `C`. Its model, ideal parts and limits are stated there, and those
of carries in `MoulinUnaided.Carries.Statement`. A name in a comment means the copy where there is one. Only the claims below are
repeated. -/
noncomputable section
namespace MoulinUnaided.Joined.Many
open Common Common.Threshold Moulin Finset Classical Function
open Moulin.Engine (Tossed)
open MoulinUnaided.Layout (unlisted)
open IdealSigner (Oracle)
variable (G : ℕ) (Q : Caps) (Z : Members) (C : Finset ℕ) (R : ℕ)

variable {Q Z C R} (n : ℕ) (A : Attacker Q Z C R)
def reduceC : Adversary (many G Q) (Forgery τ) :=
  translate G (Z := Z) (C := C) (R := R) ((Engine.simulatorC (F := (rest Q Z C R).face) (rules n)).run A)
/-- The chance of a forgery under any key, for at most `n` runs of the engine. -/
def forgeryC : ℝ := ((later G Q Z C R).realC (rules n)).chance A
/-- The bound, if `x` bounds the chance in the scheme's game. -/
def totalC (x : ℝ) : ℝ := (later G Q Z C R).trapdoorTermsC (rules n) A + Engine.soundnessError n +
  Engine.factor n * ((later G Q Z C R).hidingTermsC (rules n) A + x)

/-- **With one key generation this is the game of `Joined`.** -/
def OneKeyC : Prop := ∀ (Q : Caps) (Z : Members) (C : Finset ℕ) (R n : ℕ) (A : Attacker Q Z C R), Z.Ok C →
  forgeryC 1 n A = Joined.forgeryC Q n A
/-- **Down to the engine's LWE problems, and to MLWE and SelfTargetMSIS or key-only forgery for each guess.** The adversary
makes `k` calls of the oracles and `M` other moves. -/
def SecureC : Prop := ∀ (G : ℕ) (Q : Caps) (Z : Members) (C : Finset ℕ) (R n : ℕ) (A : Attacker Q Z C R) α k M, Z.Ok C →
  Q.names = 1 → IdealSigner.Range Q.signer α → (∀ i, Law.Calls (isOracle Q) (A i) k) → Sends (isOracle Q) A M →
  k + 1155 * M ≤ 2 ^ 256 → let B g := reduction Q C (atKey g C (reduceC G n A)); let bound := IdealSigner.bound Q.resharings Q.attempts α
  forgeryC G n A ≤ totalC G n A (∑ g ∈ range G, bound (IdealSigner.toLattices Q.signer (B g)) + G * Q.extra (k + 39 * M) (2 * M)) ∧
  forgeryC G n A ≤ totalC G n A (∑ g ∈ range G, bound (IdealSigner.toForgery Q.signer (B g) + hashed (k + 39 * M) (2 * M) / 2 ^ 512) +
    G * Q.extra (k + 39 * M) (2 * M))

section
open _root_.Quantum Joined.Quantum
variable (Q Z C R) in
/-- The reduction to the scheme with many keys as code. -/
def codeC : Code (Start Q Z C R) (Engine.Move.Reply (F := (rest Q Z C R).face)) (Forgery τ) MoulinUnaided.Quantum.Start
    (Move.Reply (S := many G Q)) (Forgery τ) where
  σ := (Joined.Quantum.codeC Q Z C R n).σ
  first i := ((fun r => (r.1.1, r.1.2, r.2)) <$> (calling Q Z C R do
    let s ← Engine.crs; let π ← Engine.trapdoor; pure ((i, s.withTrapdoor π), (s.withTrapdoor π, π), ⟨[], [], [], []⟩)).serve
      (translator G Q Z C R) (fun _ _ => False, [], .empty)).via toMany
  host x u := ((fun r => (r.1.1, r.1.2, r.2)) <$> (calling Q Z C R ((fun r => (r.1, u.1.1, r.2)) <$>
    Engine.answerC (rules n) u.1.1.1 (Engine.hybridC (rules n) u.1.1.1 u.1.1.2 n) x u.1.2)).serve (translator G Q Z C R) u.2).via toMany
  last f _ := pure f
/-- The quantum forger against the scheme with many keys. It stops with `f` on branches of weight 0. -/
def liftedC (𝒜 : Forger Q Z C R) (f : Forgery τ) (h : ℕ) : MoulinUnaided.Quantum.ManyForger G Q :=
  (𝒜.inside (codeC G Q Z C R n)).trimmed Move.isOracle f h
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
end
end MoulinUnaided.Joined.Many
