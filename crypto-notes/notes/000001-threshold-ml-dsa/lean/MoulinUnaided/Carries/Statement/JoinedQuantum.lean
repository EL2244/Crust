import MoulinUnaided.Carries.Statement
/-! # `MoulinUnaided.Statement.JoinedQuantum`, read on the engine with carries

Each definition is the one of that file without the last letter `C`. Its model, ideal parts and limits are stated there, and those
of carries in `MoulinUnaided.Carries.Statement`. A name in a comment means the copy where there is one. Only the claims below are
repeated. -/
noncomputable section
namespace MoulinUnaided.Joined.Quantum
open Classical Common Common.Threshold Moulin _root_.Quantum
open Moulin.Engine (Crs Trapdoor World Tossed Mid)
open IdealSigner (Oracle)
variable (Q : Caps) (Z : Members) (C : Finset ℕ) (R n : ℕ)

/-- The real game as code around the adversary. -/
def gameC : Code (Start Q Z C R) (Engine.Move.Reply (F := (rest Q Z C R).face)) (Forgery τ) Unit Oracle.Answer Prop where
  σ := Crs (Z.setup C R) × World (Z.setup C R) × (after Q Z C R).σ
  first _ := do let s ← Engine.draws Engine.crs; let y ← (after Q Z C R).init; pure ((y.1, s), s, ⟨[], [], [], []⟩, y.2)
  host x t := (fun r => (r.1.1, t.1, r.1.2, r.2)) <$>
    (ofCoins (Engine.answerC (rules n) t.1 (Engine.realC (rules n) t.1) x t.2.1)).serve (after Q Z C R).around t.2.2
  last f t := (model Q).unanswered 4 f t.2.2.1.1
/-- The reduction to the scheme as one code: the engine's simulator, served by the translator. -/
def codeC : Code (Start Q Z C R) (Engine.Move.Reply (F := (rest Q Z C R).face)) (Forgery τ) MoulinUnaided.Quantum.Start
    (Move.Reply (S := scheme Q)) (Forgery τ) where
  σ := ((Crs (Z.setup C R) × Trapdoor (Z.setup C R)) × World (Z.setup C R)) × Lives × Tossed (Z.setup C R) × Prep
  first i := (fun r => (r.1.1, r.1.2, r.2)) <$> (calling Q Z C R do
    let s ← Engine.crs; let π ← Engine.trapdoor; pure ((i, s.withTrapdoor π), (s.withTrapdoor π, π), ⟨[], [], [], []⟩)).serve
      (translator Q Z C R) (fun _ _ => False, [], .empty)
  host x u := (fun r => (r.1.1, r.1.2, r.2)) <$> (calling Q Z C R ((fun r => (r.1, u.1.1, r.2)) <$>
    Engine.answerC (rules n) u.1.1.1 (Engine.hybridC (rules n) u.1.1.1 u.1.1.2 n) x u.1.2)).serve (translator Q Z C R) u.2
  last f _ := pure f
variable {Q Z C R} (𝒜 : Forger Q Z C R)
/-- The quantum forger against the scheme. It stops before a classical call past `h`, which only branches of weight 0 reach. -/
def liftedC (h : ℕ) : MoulinUnaided.Quantum.Forger Q :=
  (𝒜.inside (codeC Q Z C R n)).trimmed Move.isOracle ⟨⟨default, 0, ∅, 0⟩, [], [], 0, fun _ => false⟩ h

/-- **The chance of the shadow is the chance by Born's rule**, on tables that are drawn whole. -/
def PlayedC : Prop := ∀ Q Z C R n, (∀ A, forgeryC Q n A = (Env.random Oracle.law).Pr ((gameC Q Z C R n).run A ())) ∧
  Law.Pointwise (isOracle Q) (fun _ => true) 1 (gameC Q Z C R n).host ∧
  ∀ (𝒜 : Forger Q Z C R) q d h (T : Mixture (.random Oracle.law) fun _ => true), 𝒜.Caps (isOracle Q) 1 q d h →
    forgeryC Q n 𝒜.shadow = (∫⁻ ω, ∑' s, (T.part ω).start s * ((𝒜.inside (gameC Q Z C R n)).tree ()).form (T.part ω).answer
      (value (T.part ω).answer) (fun r => if r.1 then 1 else 0) 𝒜.start s ∂T.μ).toReal
/-- **The reduction to the scheme is a quantum program with the adversary's counts.** If each slot of the adversary adds a fixed
code of one answer, as in the usual model, so does each slot of this program. -/
def LiftedC : Prop := ∀ Q Z C R n, (∀ A, reduceC Q n A = (codeC Q Z C R n).run A) ∧ ∀ (𝒜 : Forger Q Z C R) q d h M, Counts 𝒜 q d h M →
  (∀ i, Same (reduceC Q n 𝒜.shadow i) ((liftedC n 𝒜 h).shadow i)) ∧ MoulinUnaided.Quantum.Counts Q (liftedC n 𝒜 h) q d h M ∧
  ∀ enc : (β : Type) → β → 𝒜.S.V, 𝒜.Usual (isOracle Q) (fun x => enc x.Reply) q d h →
    (liftedC n 𝒜 h).Usual Move.isOracle (fun y r => enc (Option y.Reply) (some r)) q d h
/-- **So is each solver in the engine's terms.** The claim counts calls alone. The solvers' own work is that of the written
layers, on which `Joined` and `Engine` remark. -/
def SolversC : Prop := ∀ Q Z C R n (𝒜 : Forger Q Z C R) q d h M, Counts 𝒜 q d h M → let K := drawn Q Z C R
  (∀ r, Runs 𝒜 (K.forTrapdoorC (rules n) r) q d h M) ∧ ∀ i back, Runs 𝒜 (K.solvingC (rules n) i back Engine.forCkC) q d h M ∧
    (∀ j, Runs 𝒜 (K.solvingC (rules n) i back (Engine.forRkC j)) q d h M) ∧ Runs 𝒜 (K.solvingC (rules n) i back Engine.forUkC) q d h M ∧
    Runs 𝒜 (K.solvingC (rules n) i back Engine.forSkC) q d h M
/-- **A quantum forger on the engine** gives quantum solvers for the engine's LWE problems, and for MLWE and SelfTargetMSIS, or
a key-only forger against ML-DSA-65 with `t` in full or a finder of its key. `MoulinUnaided.Quantum.Solvers` names the last ones, around `liftedC`. -/
def SecureC : Prop := ∀ Q Z C R n (𝒜 : Forger Q Z C R) α q d h M, Z.Ok C → Q.names = 1 → IdealSigner.Range Q.signer α →
  Counts 𝒜 q d h M → q + h + 558 * M ≤ 2 ^ 256 → let B := (MoulinUnaided.Quantum.circuit Q C (liftedC n 𝒜 h) h M).shadow
  forgeryC Q n 𝒜.shadow ≤ totalC Q n 𝒜.shadow (IdealSigner.bound Q.resharings Q.attempts α (IdealSigner.toLattices Q.signer B) +
    MoulinUnaided.Quantum.added Q q d h M) ∧
  forgeryC Q n 𝒜.shadow ≤ totalC Q n 𝒜.shadow (IdealSigner.bound Q.resharings Q.attempts α
    (IdealSigner.toForgery Q.signer B + MoulinUnaided.Quantum.searched q d h M) + MoulinUnaided.Quantum.added Q q d h M)
/-- **In numbers**, at `2^22` resharings, `2^55` batches, `2^60` attempts, `2^140` calls and `2^128` moves. `Joined.Small` bounds the
terms of `total` that are no advantages, with this `2^-71`, by `2^-68`, for up to `2^62 + 2^55` runs and `2^40` memberships. -/
def FigureC : Prop := ∀ Q Z C R n (𝒜 : Forger Q Z C R) q d h M, Z.Ok C → MoulinUnaided.Quantum.Sized Q q d h M → Counts 𝒜 q d h M →
  let B := (MoulinUnaided.Quantum.circuit Q C (liftedC n 𝒜 h) h M).shadow
  forgeryC Q n 𝒜.shadow ≤ totalC Q n 𝒜.shadow (1.02 * (IdealSigner.toForgery Q.signer B + 1 / 2 ^ 148) ^ (0.9978 : ℝ) + 1 / 2 ^ 71) ∧
  forgeryC Q n 𝒜.shadow ≤ totalC Q n 𝒜.shadow (1.02 * (IdealSigner.toLattices Q.signer B + 1 / 2 ^ 4000) ^ (0.9978 : ℝ) + 1 / 2 ^ 71)
end MoulinUnaided.Joined.Quantum
