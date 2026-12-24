import MoulinUnaided.Statement.Released
import MoulinUnaided.Statement.ReleasedQuantum
import MoulinUnaided.Statement.Strong
import MoulinUnaided.Statement.StrongQuantum
import MoulinUnaided.Statement.Lists
import MoulinUnaided.Statement.ListsQuantum
import Common.Threshold.Refused.Statement.Bearing
/-! # Unaided Moulin: the release, the strong form and lists, for the win that commands to reshare do not void

The claims of MoulinUnaided/Released, MoulinUnaided/Strong and MoulinUnaided/Lists, for the wins in which a forgery counts under each key
that an honest party generated, whatever commands were given (see MoulinUnaided/Refused/Statement). Each definition is that of
the file Statement/Released, ReleasedQuantum, Strong, StrongQuantum, Lists or ListsQuantum with the same name, with the
goal of Model.bearing in place of the goal of the model. The reductions and the bounds are the same.

The resource refuses each session on a committee with T corrupt parties or more, key generations and batches among them
(Prep.name). No real party can make this
test, since it reads the corrupt set. It stands for a premise on the deployment: no honest holder deals toward such a
committee, and no honest party runs another session on one, as with a list of fit committees that is fixed ahead
(Members.Ok in MoulinUnaided/Statement/Outputs). No claim derives the test from this premise. The resource also deals nothing to
corrupt receivers, which is sound only below T of them, so no run of these games is a true move to such a
committee. In the protocol a true
move to such a committee hands over the key, and this win counts the forgery, unless an honest new party ends the move
with the key. A holding of the line with T corrupt parties still excuses each message (Bearing). By reading, the same test
keeps the line fit, which no claim states. So this test alone bounds the corrupt parties here.

These claims read the original win and have no twin here: Strong.Stronger and the forms Composes. The release on real messages
and on the engine (ReleasedJoin), the ties to code, secrecy, robustness and blame keep the loss by commands unless another
folder Refused restates them. The counts of calls, the
sizes of the added terms and the witnesses are not restated, and no witness shows that a new chance is strictly larger.
The three steps ToCore are stated here since the proofs pass through them, and have no top. The comments of the
definitions are the original ones, and the names in them mean the definitions here. -/
noncomputable section
section
namespace MoulinUnaided.Released
open Common Common.Threshold Moulin Classical Function
open IdealSigner (Oracle)
namespace Refused
/-- The chance of a forgery on a message that is not released. -/
def forgery (Q : Caps) (C : Finset ℕ) (A : Adversary (scheme Q) (Forgery τ)) : ℝ :=
  (model Q).adv (.random Oracle.law) C ((model Q).bearing.unreleased 4) A
end Refused
end MoulinUnaided.Released
end

section
namespace MoulinUnaided.Released
open Common Common.Threshold Moulin Classical Function
open IdealSigner (Oracle)
variable (Q : Caps) (C : Finset ℕ) (A : Adversary (scheme Q) (Forgery τ))
namespace Refused
/-- **The scheme shows no more than the core.** -/
def ToCore : Prop := ∀ Q C A, Q.names = 1 → forgery Q C A ≤ (core Q).chance (toCore Q C A)
/-- **A forger against the scheme wins against the ideal signer** in the game that counts released responses. -/
def Online : Prop := ∀ Q C A, Q.names = 1 →
  forgery Q C A ≤ (IdealSigner.Released.game Q.signer .message).chance (reduction Q C A) + Q.checks
open IdealSigner.Released (late toLattices toForgery) in
/-- **A classical forger** gives solvers for MLWE and SelfTargetMSIS at the parameters of ML-DSA-65, and also a key-only forger
with `t` in full or a finder of the key. The added terms are those of `MoulinUnaided.Secure`. -/
def Secure : Prop := ∀ Q C A α n M, Within Q A α n M →
  forgery Q C A ≤ IdealSigner.bound Q.resharings Q.attempts α (late (toLattices Q.signer (reduction Q C A))) + Q.extra n M ∧
  forgery Q C A ≤ IdealSigner.bound Q.resharings Q.attempts α
    (late (toForgery Q.signer (reduction Q C A) + hashed n M / 2 ^ 512)) + Q.extra n M
end Refused
end MoulinUnaided.Released
end

section
namespace MoulinUnaided.Released.Quantum
open Classical Common Common.Threshold Moulin _root_.Quantum
open IdealSigner (Oracle)
open IdealSigner.Released (late toLattices toForgery toStock)
open MoulinUnaided.Quantum (Start calls carry searched added Sized)
variable (Q : Caps) (C : Finset ℕ) (𝒜 : Forger Q)
namespace Refused
/-- The game of `forgery` as code around the adversary. -/
def game : Code Start (Move.Reply (S := scheme Q)) (Forgery τ) Unit Oracle.Answer Prop where
  σ := Config (scheme Q)
  first _ := (fun r => (((), fun i => if i ∈ C then some (r.2.1 i) else none), ⟨⟨(), C.toList.map .corrupt⟩, r.2.1, r.2.2⟩)) <$>
    (scheme Q).setup
  host := (model Q).answer
  last := (model Q).bearing.unreleased 4
/-- **The chance of the shadow is the chance by Born's rule.** -/
def Played : Prop := ∀ Q C, (∀ A, Refused.forgery Q C A = (Env.random Oracle.law).Pr ((game Q C).run A ())) ∧
  Law.Pointwise Move.isOracle (fun _ => true) 1 (game Q C).host ∧ Tabled (.random Oracle.law) (fun _ => true) ∧
  ∀ (𝒜 : Forger Q) q d h (T : Mixture (.random Oracle.law) fun _ => true), 𝒜.Caps Move.isOracle 1 q d h →
    Refused.forgery Q C 𝒜.shadow = (∫⁻ ω, ∑' s, (T.part ω).start s * ((𝒜.inside (game Q C)).tree ()).form (T.part ω).answer
      (value (T.part ω).answer) (fun r => if r.1 then 1 else 0) 𝒜.start s ∂T.μ).toReal
/-- **A quantum forger** gives quantum solvers for MLWE and SelfTargetMSIS at the parameters of ML-DSA-65, and also a key-only
forger with `t` in full or a finder of the key. -/
def Secure : Prop := ∀ Q C 𝒜 α q d h M, Inside Q 𝒜 α q d h M → let B := (circuit Q C 𝒜 h M).shadow
  Refused.forgery Q C 𝒜.shadow ≤ IdealSigner.bound Q.resharings Q.attempts α (late (toLattices Q.signer B)) + added Q q d h M ∧
  Refused.forgery Q C 𝒜.shadow ≤ IdealSigner.bound Q.resharings Q.attempts α
    (late (toForgery Q.signer B + searched q d h M)) + added Q q d h M
/-- **The same, ending in EUF-CMA of the stock signer** with the stock public key. It says nothing below about `N = 2^38`, the
signatures that the forgers ask for. Their work to solve for `t₀` is not counted. -/
def AtStock : Prop := ∀ Q C 𝒜 α q d h M pre S N L, Inside Q 𝒜 α q d h M → 814 ≤ L → L ≤ 2 ^ 64 →
  Refused.forgery Q C 𝒜.shadow ≤ IdealSigner.bound Q.resharings Q.attempts α
    (late (toStock Q.signer (circuit Q C 𝒜 h M).shadow pre S N L + searched q d h M)) + added Q q d h M
/-- **In numbers**, at the sizes of `MoulinUnaided.Quantum.Figure`, whose factor 1.02 becomes 2.6. -/
def Figure : Prop := ∀ Q C 𝒜 q d h M, Sized Q q d h M → Counts Q 𝒜 q d h M → let B := (circuit Q C 𝒜 h M).shadow
  Refused.forgery Q C 𝒜.shadow ≤ 2.6 * (toForgery Q.signer B + 1 / 2 ^ 148) ^ (0.9978 : ℝ) + 1 / 2 ^ 71 ∧
  Refused.forgery Q C 𝒜.shadow ≤ 2.6 * (toLattices Q.signer B + 1 / 2 ^ 199) ^ (0.9978 : ℝ) + 1 / 2 ^ 71
end Refused
end MoulinUnaided.Released.Quantum
end

section
namespace MoulinUnaided.Strong
open Common Common.Threshold Moulin Classical Function
open IdealSigner (Oracle)
namespace Refused
def forgery (Q : Caps) (C : Finset ℕ) (A : Adversary (Released.scheme Q) (Forgery τ × Sig)) : ℝ :=
  (Released.model Q).adv (.random Oracle.law) C ((Released.model Q).bearing.strong (marking _) 4) A
end Refused
end MoulinUnaided.Strong
end

section
namespace MoulinUnaided.Strong
open Common Common.Threshold Moulin Classical Function
open IdealSigner (Oracle)
variable (Q : Caps) (C : Finset ℕ) (A : Adversary (Released.scheme Q) (Forgery τ × Sig))
namespace Refused
/-- **The scheme shows no more than the core.** -/
def ToCore : Prop := ∀ Q C A, Q.names = 1 → forgery Q C A ≤ (core Q).chance (toCore Q C A)
/-- **A strong forger against the scheme wins the strong game against the ideal signer.** -/
def Online : Prop := ∀ Q C A, Q.names = 1 →
  forgery Q C A ≤ (IdealSigner.Strong.game Q.signer .message).chance (reduction Q C A) + Q.checks
open IdealSigner.Released (late) in
open IdealSigner.Strong (toLattices toForgery) in
/-- **A classical strong forger** gives solvers for MLWE, SelfTargetMSIS and MSIS at the parameters of ML-DSA-65, and also a key-only
forger with `t` in full, a finder of the key or a solver for MSIS. The added terms are those of `MoulinUnaided.Secure`. -/
def Secure : Prop := ∀ Q C A α n M, Within Q A α n M →
  forgery Q C A ≤ IdealSigner.bound Q.resharings Q.attempts α (late (toLattices Q.signer (reduction Q C A))) + Q.extra n M ∧
  forgery Q C A ≤ IdealSigner.bound Q.resharings Q.attempts α
    (late (toForgery Q.signer (reduction Q C A) + hashed n M / 2 ^ 512)) + Q.extra n M
end Refused
end MoulinUnaided.Strong
end

section
namespace MoulinUnaided.Strong.Quantum
open Classical Common Common.Threshold Moulin _root_.Quantum
open IdealSigner (Oracle)
open IdealSigner.Released (late lastUnwritten)
open IdealSigner.Strong (toLattices toForgery selected lastPair)
open MoulinUnaided.Quantum (Start calls searched added Sized)
variable (Q : Caps) (C : Finset ℕ) (𝒜 : Forger Q)
namespace Refused
/-- The game of `forgery` as code around the adversary. -/
def game : Code Start (Move.Reply (S := Released.scheme Q)) (Forgery τ × Sig) Unit Oracle.Answer Prop where
  σ := Config (Released.scheme Q)
  first _ := (fun r => (((), fun i => if i ∈ C then some (r.2.1 i) else none), ⟨⟨(), C.toList.map .corrupt⟩, r.2.1, r.2.2⟩)) <$>
    (Released.scheme Q).setup
  host := (Released.model Q).answer
  last := (Released.model Q).bearing.strong (marking _) 4
/-- **The chance of the shadow is the chance by Born's rule.** -/
def Played : Prop := ∀ Q C, (∀ A, Refused.forgery Q C A = (Env.random Oracle.law).Pr ((game Q C).run A ())) ∧
  Law.Pointwise Move.isOracle (fun _ => true) 1 (game Q C).host ∧ Tabled (.random Oracle.law) (fun _ => true) ∧
  ∀ (𝒜 : Forger Q) q d h (T : Mixture (.random Oracle.law) fun _ => true), 𝒜.Caps Move.isOracle 1 q d h →
    Refused.forgery Q C 𝒜.shadow = (∫⁻ ω, ∑' s, (T.part ω).start s * ((𝒜.inside (game Q C)).tree ()).form (T.part ω).answer
      (value (T.part ω).answer) (fun r => if r.1 then 1 else 0) 𝒜.start s ∂T.μ).toReal
/-- **A quantum forger** gives quantum solvers for MLWE, SelfTargetMSIS and MSIS at the parameters of ML-DSA-65, and also a key-only
forger with `t` in full, a finder of the key or a solver for MSIS. -/
def Secure : Prop := ∀ Q C 𝒜 α q d h M, Inside Q 𝒜 α q d h M → let B := (circuit Q C 𝒜 h M).shadow
  Refused.forgery Q C 𝒜.shadow ≤ IdealSigner.bound Q.resharings Q.attempts α (late (toLattices Q.signer B)) + added Q q d h M ∧
  Refused.forgery Q C 𝒜.shadow ≤ IdealSigner.bound Q.resharings Q.attempts α
    (late (toForgery Q.signer B + searched q d h M)) + added Q q d h M
/-- **In numbers**, at `2^22` resharings, `2^55` batches, `2^60` attempts, `2^140` calls and `2^128` moves. The factor 1.02 of
`MoulinUnaided.Quantum.Figure` becomes 2.6. -/
def Figure : Prop := ∀ Q C 𝒜 q d h M, Sized Q q d h M → Counts Q 𝒜 q d h M → let B := (circuit Q C 𝒜 h M).shadow
  Refused.forgery Q C 𝒜.shadow ≤ 2.6 * (toForgery Q.signer B + 1 / 2 ^ 148) ^ (0.9978 : ℝ) + 1 / 2 ^ 71 ∧
  Refused.forgery Q C 𝒜.shadow ≤ 2.6 * (toLattices Q.signer B + 1 / 2 ^ 199) ^ (0.9978 : ℝ) + 1 / 2 ^ 71
end Refused
end MoulinUnaided.Strong.Quantum
end

section
namespace MoulinUnaided.Lists
open Common Common.Threshold Common.Channels Moulin Finset Classical Function
open IdealSigner (Oracle)
namespace Refused
def forgery' (Q : Caps) (C : Finset ℕ) (A : Adversary (lists Q) (Forgery τ')) : ℝ :=
  (model' Q).adv (.random Oracle.law) C ((model' Q).bearing.unanswered 4) A
end Refused
end MoulinUnaided.Lists
end

section
namespace MoulinUnaided.Lists
open Common Common.Threshold Common.Channels Moulin Finset Classical Function
open IdealSigner (Oracle)
variable {Q : Caps}
namespace Refused
/-- **The scheme with lists shows no more than the core.** The step passes through the scheme with single attempts, but not
through its goal: two signers may share an attempt in two different lists, and then the message does not count as signed here. -/
def ToCore : Prop := ∀ Q C A, Q.names = 1 → forgery' Q C A ≤ (Core.game Q).chance (toCore Q C (unlist C A))
/-- **A forger against the scheme with lists** gives the solvers of `Secure`, for `n` oracle calls and `M` other moves. -/
def Secure : Prop := ∀ Q C (A : Adversary (lists Q) (Forgery τ')) α n M, Q.names = 1 → IdealSigner.Range Q.signer α →
  (∀ i, Law.Calls Move.isOracle (A i) n) → Sends Move.isOracle A M → n + M + 558 * (64 * M) ≤ 2 ^ 256 →
  let B := reduction Q C (unlist C A); let bound := IdealSigner.bound Q.resharings Q.attempts α
  forgery' Q C A ≤ bound (IdealSigner.toLattices Q.signer B) + Q.extra (n + M) (64 * M) ∧
  forgery' Q C A ≤ bound (IdealSigner.toForgery Q.signer B + hashed (n + M) (64 * M) / 2 ^ 512) + Q.extra (n + M) (64 * M)
end Refused
end MoulinUnaided.Lists
end

section
namespace MoulinUnaided.Lists
open Classical Common Common.Threshold Moulin _root_.Quantum
open IdealSigner (Oracle)
variable (Q : Caps) (C : Finset ℕ) (𝒜 : Forger Q)
namespace Refused
/-- The game of `forgery'` as code around the adversary. -/
def game : Code Start (Move.Reply (S := lists Q)) (Forgery τ') Unit Oracle.Answer Prop :=
  ⟨Config (lists Q), fun _ => (fun r => (((), fun i => if i ∈ C then some (r.2.1 i) else none), ⟨⟨(), C.toList.map .corrupt⟩, r.2.1, r.2.2⟩)) <$>
    (lists Q).setup, (model' Q).answer, (model' Q).bearing.unanswered 4⟩
/-- **The chance of the shadow is the chance by Born's rule.** -/
def Played : Prop := ∀ Q C (𝒜 : Forger Q) q d h (T : Mixture (.random Oracle.law) fun _ => true), 𝒜.Caps Move.isOracle 1 q d h →
  forgery' Q C 𝒜.shadow = (∫⁻ ω, ∑' s, (T.part ω).start s * ((𝒜.inside (game Q C)).tree ()).form (T.part ω).answer
    (value (T.part ω).answer) (fun r => if r.1 then 1 else 0) 𝒜.start s ∂T.μ).toReal
/-- **A quantum forger against the scheme with lists** gives the quantum solvers of `Quantum.Secure`, and those of `Quantum.AtStock`,
which end in EUF-CMA of the stock signer. -/
def QuantumSecure : Prop := ∀ Q C (𝒜 : Forger Q) f α q d h M, Q.names = 1 → IdealSigner.Range Q.signer α →
  𝒜.Caps Move.isOracle 1 q d h → Sends Move.isOracle 𝒜.shadow M → q + h + M + 558 * (64 * M) ≤ 2 ^ 256 →
  let B := (Quantum.circuit Q C (unlisted Q C 𝒜 f h M) (h + M) (64 * M)).shadow; let bound := IdealSigner.bound Q.resharings Q.attempts α
  let added := Quantum.added Q q d (h + M) (64 * M); let searched := Quantum.searched q d (h + M) (64 * M)
  forgery' Q C 𝒜.shadow ≤ bound (IdealSigner.toLattices Q.signer B) + added ∧
  forgery' Q C 𝒜.shadow ≤ bound (IdealSigner.toForgery Q.signer B + searched) + added ∧
  ∀ pre S N L, 814 ≤ L → L ≤ 2 ^ 64 → forgery' Q C 𝒜.shadow ≤ bound (IdealSigner.toStock Q.signer B pre S N L + searched) + added
/-- **In numbers**, at these caps and the order `2^12`. At free depth the solvers' advantage may itself be near 1. -/
def Figure : Prop := ∀ Q C (𝒜 : Forger Q) f q d h M, Q.names = 1 → Q.resharings ≤ 2 ^ 22 → Q.batches ≤ 2 ^ 55 → Q.attempts ≤ 2 ^ 60 → d ≤ q →
  q + h + M ≤ 2 ^ 140 → M ≤ 2 ^ 122 → 𝒜.Caps Move.isOracle 1 q d h → Sends Move.isOracle 𝒜.shadow M →
  let B := (Quantum.circuit Q C (unlisted Q C 𝒜 f h M) (h + M) (64 * M)).shadow
  forgery' Q C 𝒜.shadow ≤ 1.02 * (IdealSigner.toForgery Q.signer B + 1 / 2 ^ 148) ^ (0.9978 : ℝ) + 1 / 2 ^ 71 ∧
  forgery' Q C 𝒜.shadow ≤ 1.02 * (IdealSigner.toLattices Q.signer B + 1 / 2 ^ 4000) ^ (0.9978 : ℝ) + 1 / 2 ^ 71
end Refused
end MoulinUnaided.Lists
end

namespace MoulinUnaided.Refused
/-- The three chances are at least those of the games as they stand. -/
def LateLarger : Prop := (∀ Q C A, Released.forgery Q C A ≤ Released.Refused.forgery Q C A) ∧
  (∀ Q C A, Strong.forgery Q C A ≤ Strong.Refused.forgery Q C A) ∧ ∀ Q C A, Lists.forgery' Q C A ≤ Lists.Refused.forgery' Q C A
end MoulinUnaided.Refused
