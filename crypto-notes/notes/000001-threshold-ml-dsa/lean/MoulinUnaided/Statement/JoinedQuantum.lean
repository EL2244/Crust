import MoulinUnaided.Statement.Joined
import MoulinUnaided.Statement.Quantum
/-! # Unaided Moulin on the lattice engine, against quantum adversaries

The adversary of `Joined` now calls `H`, ExpandA and the hash of the weights in superposition. Its other moves are classical:
all moves in the engine, the steps that it starts and its looks at the board. It makes `q` quantum calls in `d` layers, `h`
classical calls of the oracles and `M` other moves. The steps for which the specified engine calls a hash (digests, tosses,
matrices, coins and pads) are ideal in the model, so the engine's half calls no oracle and its terms do not grow with `q`.

Each quantum program below is named: it has the adversary's own registers, operations and layers, with classical code
between them. The game, the reduction and the engine's solvers answer an oracle call by the same call and keep their state.
The solvers for the engine's LWE problems hold the three oracles as private random functions, and no term pays for that.
So LWE is assumed hard for quantum solvers with advice in their first vector and a random function of their own. Without
one, each solver adds a term for a PRF that is secure against quantum calls. Or it uses a hash family of independence
`2 q + h + 39 M + 5`, with a time near the square of that, after a cut on the length of inputs, since such a family needs finitely many points
(proofs/quantum-lift.md, section 3). The cut is a premise of this price, and no claim states it.
The solvers for ML-DSA-65's problems hold ExpandA and the weights as private random functions too. Calls are counted, and gates, time and memory are not. The
goal is TS-UF-4. What is ideal and what is left out is as in `Joined`, and the board is ideal. The
added terms are cubic in the calls and pass 1 near `2^170` calls (classical, or of free depth) or `2^158` moves, so the classical bound of `Joined` reaches further. -/
noncomputable section
namespace MoulinUnaided.Joined.Quantum
open Classical Common Common.Threshold Moulin _root_.Quantum
open Moulin.Engine (Crs Trapdoor World Tossed Mid)
open IdealSigner (Oracle)
variable (Q : Caps) (Z : Members) (C : Finset ℕ) (R n : ℕ)

/-- The states of the corrupt parties and the reference string. -/
abbrev Start := (rest Q Z C R).I × Crs (Z.setup C R)
abbrev Forger := _root_.Quantum.Attacker (Start Q Z C R) (Engine.Move (rest Q Z C R).face) Engine.Move.Reply (Forgery τ)
/-- The real game as code around the adversary. -/
def game : Code (Start Q Z C R) (Engine.Move.Reply (F := (rest Q Z C R).face)) (Forgery τ) Unit Oracle.Answer Prop where
  σ := Crs (Z.setup C R) × World (Z.setup C R) × (after Q Z C R).σ
  first _ := do let s ← Engine.draws Engine.crs; let y ← (after Q Z C R).init; pure ((y.1, s), s, ⟨[], [], [], []⟩, y.2)
  host x t := (fun r => (r.1.1, t.1, r.1.2, r.2)) <$>
    (ofCoins (Engine.answer (rules n) t.1 (Engine.real (rules n) t.1) x t.2.1)).serve (after Q Z C R).around t.2.2
  last f t := (model Q).unanswered 4 f t.2.2.1.1
/-- The simulator's steps, with its calls of the ideal game. -/
def calling {β : Type} (p : Mid (rest Q Z C R).face β) : Prog (rest Q Z C R).Call (rest Q Z C R).Reply β := (ofCoins p).via fun
  | .base x => call x | .draw exact l => sample (l.pmf exact) | .enter .. => pure none
/-- The reduction to the scheme as one code: the engine's simulator, served by the translator. -/
def code : Code (Start Q Z C R) (Engine.Move.Reply (F := (rest Q Z C R).face)) (Forgery τ) MoulinUnaided.Quantum.Start
    (Move.Reply (S := scheme Q)) (Forgery τ) where
  σ := ((Crs (Z.setup C R) × Trapdoor (Z.setup C R)) × World (Z.setup C R)) × Lives × Tossed (Z.setup C R) × Prep
  first i := (fun r => (r.1.1, r.1.2, r.2)) <$> (calling Q Z C R do
    let s ← Engine.crs; let π ← Engine.trapdoor; pure ((i, s.withTrapdoor π), (s.withTrapdoor π, π), ⟨[], [], [], []⟩)).serve
      (translator Q Z C R) (fun _ _ => False, [], .empty)
  host x u := (fun r => (r.1.1, r.1.2, r.2)) <$> (calling Q Z C R ((fun r => (r.1, u.1.1, r.2)) <$>
    Engine.answer (rules n) u.1.1.1 (Engine.hybrid (rules n) u.1.1.1 u.1.1.2 n) x u.1.2)).serve (translator Q Z C R) u.2
  last f _ := pure f
variable {Q Z C R} (𝒜 : Forger Q Z C R)
/-- The quantum forger against the scheme. It stops before a classical call past `h`, which only branches of weight 0 reach. -/
def lifted (h : ℕ) : MoulinUnaided.Quantum.Forger Q :=
  (𝒜.inside (code Q Z C R n)).trimmed Move.isOracle ⟨⟨default, 0, ∅, 0⟩, [], [], 0, fun _ => false⟩ h
/-- The adversary's counts. -/
def Counts (q d h M : ℕ) : Prop := 𝒜.Caps (isOracle Q) 1 q d h ∧ Sends (isOracle Q) 𝒜.shadow M
/-- The layer `L` around the adversary is a quantum program with the adversary's quantum calls and layers. It adds 39
classical calls for a step of a party and 5 to verify. -/
def Runs {ι : Type} (L : Layer (Start Q Z C R) (Engine.Move.Reply (F := (rest Q Z C R).face)) (Forgery τ) ι Nothing Bool) (q d h M : ℕ) : Prop :=
  (∀ i, Same (L.run 𝒜.shadow i) (aside L.ν ((𝒜.through L).shadow i))) ∧
  (𝒜.through L).Within (fun _ => true) (Law.Plain (fun _ => true) · 1) q d (h + 39 * M + 5)

/-- **The chance of the shadow is the chance by Born's rule**, on tables that are drawn whole. -/
def Played : Prop := ∀ Q Z C R n, (∀ A, forgery Q n A = (Env.random Oracle.law).Pr ((game Q Z C R n).run A ())) ∧
  Law.Pointwise (isOracle Q) (fun _ => true) 1 (game Q Z C R n).host ∧
  ∀ (𝒜 : Forger Q Z C R) q d h (T : Mixture (.random Oracle.law) fun _ => true), 𝒜.Caps (isOracle Q) 1 q d h →
    forgery Q n 𝒜.shadow = (∫⁻ ω, ∑' s, (T.part ω).start s * ((𝒜.inside (game Q Z C R n)).tree ()).form (T.part ω).answer
      (value (T.part ω).answer) (fun r => if r.1 then 1 else 0) 𝒜.start s ∂T.μ).toReal
/-- Each classical adversary is a quantum one with no quantum call. -/
def Covers : Prop := ∀ Q Z C R (A : Attacker Q Z C R) h M, (∀ i, Law.Calls (isOracle Q) (A i) h) → Sends (isOracle Q) A M →
  ∃ 𝒜 : Forger Q Z C R, 𝒜.shadow = A ∧ Counts 𝒜 0 0 h M
/-- **The reduction to the scheme is a quantum program with the adversary's counts.** If each slot of the adversary adds a fixed
code of one answer, as in the usual model, so does each slot of this program. -/
def Lifted : Prop := ∀ Q Z C R n, (∀ A, reduce Q n A = (code Q Z C R n).run A) ∧ ∀ (𝒜 : Forger Q Z C R) q d h M, Counts 𝒜 q d h M →
  (∀ i, Same (reduce Q n 𝒜.shadow i) ((lifted n 𝒜 h).shadow i)) ∧ MoulinUnaided.Quantum.Counts Q (lifted n 𝒜 h) q d h M ∧
  ∀ enc : (β : Type) → β → 𝒜.S.V, 𝒜.Usual (isOracle Q) (fun x => enc x.Reply) q d h →
    (lifted n 𝒜 h).Usual Move.isOracle (fun y r => enc (Option y.Reply) (some r)) q d h
/-- **So is each solver in the engine's terms.** The claim counts calls alone. The solvers' own work is that of the written
layers, on which `Joined` and `Engine` remark. -/
def Solvers : Prop := ∀ Q Z C R n (𝒜 : Forger Q Z C R) q d h M, Counts 𝒜 q d h M → let K := drawn Q Z C R
  (∀ r, Runs 𝒜 (K.forTrapdoor (rules n) r) q d h M) ∧ ∀ i back, Runs 𝒜 (K.solving (rules n) i back Engine.forCk) q d h M ∧
    (∀ j, Runs 𝒜 (K.solving (rules n) i back (Engine.forRk j)) q d h M) ∧ Runs 𝒜 (K.solving (rules n) i back Engine.forUk) q d h M ∧
    Runs 𝒜 (K.solving (rules n) i back Engine.forSk) q d h M
/-- **A quantum forger on the engine** gives quantum solvers for the engine's LWE problems, and for MLWE and SelfTargetMSIS, or
a key-only forger against ML-DSA-65 with `t` in full or a finder of its key. `MoulinUnaided.Quantum.Solvers` names the last ones, around `lifted`. -/
def Secure : Prop := ∀ Q Z C R n (𝒜 : Forger Q Z C R) α q d h M, Z.Ok C → Q.names = 1 → IdealSigner.Range Q.signer α →
  Counts 𝒜 q d h M → q + h + 558 * M ≤ 2 ^ 256 → let B := (MoulinUnaided.Quantum.circuit Q C (lifted n 𝒜 h) h M).shadow
  forgery Q n 𝒜.shadow ≤ total Q n 𝒜.shadow (IdealSigner.bound Q.resharings Q.attempts α (IdealSigner.toLattices Q.signer B) +
    MoulinUnaided.Quantum.added Q q d h M) ∧
  forgery Q n 𝒜.shadow ≤ total Q n 𝒜.shadow (IdealSigner.bound Q.resharings Q.attempts α
    (IdealSigner.toForgery Q.signer B + MoulinUnaided.Quantum.searched q d h M) + MoulinUnaided.Quantum.added Q q d h M)
/-- **The same, ending in EUF-CMA of the stock signer** with the stock public key. It covers classical forgers (`Covers`) at the cubic term.
`MoulinUnaided.Quantum.Carries` names the forgers, and `Common.LowBits` says which `N` and `L` make the added terms small. -/
def AtStock : Prop := ∀ Q Z C R n (𝒜 : Forger Q Z C R) α q d h M pre S N L, Z.Ok C → Q.names = 1 → IdealSigner.Range Q.signer α →
  Counts 𝒜 q d h M → q + h + 558 * M ≤ 2 ^ 256 → 814 ≤ L → L ≤ 2 ^ 64 →
  forgery Q n 𝒜.shadow ≤ total Q n 𝒜.shadow (IdealSigner.bound Q.resharings Q.attempts α
    (IdealSigner.toStock Q.signer (MoulinUnaided.Quantum.circuit Q C (lifted n 𝒜 h) h M).shadow pre S N L + MoulinUnaided.Quantum.searched q d h M) +
    MoulinUnaided.Quantum.added Q q d h M)
/-- **In numbers**, at `2^22` resharings, `2^55` batches, `2^60` attempts, `2^140` calls and `2^128` moves. `Joined.Small` bounds the
terms of `total` that are no advantages, with this `2^-71`, by `2^-68`, for up to `2^62 + 2^55` runs and `2^40` memberships. -/
def Figure : Prop := ∀ Q Z C R n (𝒜 : Forger Q Z C R) q d h M, Z.Ok C → MoulinUnaided.Quantum.Sized Q q d h M → Counts 𝒜 q d h M →
  let B := (MoulinUnaided.Quantum.circuit Q C (lifted n 𝒜 h) h M).shadow
  forgery Q n 𝒜.shadow ≤ total Q n 𝒜.shadow (1.02 * (IdealSigner.toForgery Q.signer B + 1 / 2 ^ 148) ^ (0.9978 : ℝ) + 1 / 2 ^ 71) ∧
  forgery Q n 𝒜.shadow ≤ total Q n 𝒜.shadow (1.02 * (IdealSigner.toLattices Q.signer B + 1 / 2 ^ 4000) ^ (0.9978 : ℝ) + 1 / 2 ^ 71)
end MoulinUnaided.Joined.Quantum
