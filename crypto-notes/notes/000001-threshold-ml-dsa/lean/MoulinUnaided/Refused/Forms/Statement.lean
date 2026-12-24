import MoulinUnaided.Statement.Wire
import MoulinUnaided.Statement.WireKeys
import MoulinUnaided.Statement.Exchanges
import MoulinUnaided.Statement.ManyKeys
import MoulinUnaided.Statement.Quantum
import MoulinUnaided.Statement.ManyQuantum
import MoulinUnaided.Statement.Sampled
import MoulinUnaided.Refused.Statement
/-! # Unaided Moulin: the composed forms, for the win that commands to reshare do not void

The static claims of MoulinUnaided/Secure beyond Refused/Statement, for the win of MoulinUnaided/Refused/Statement, in which a forgery counts under each key that an
honest party generated, whatever commands were given. Each definition is that of the file Statement/Wire, WireKeys,
Exchanges, ManyKeys, Quantum, ManyQuantum or Sampled with the same name, with the goal of Model.bearing in place of the
goal of the model. The solvers against the PRFs and the KEM judge the run by the larger win, so their terms are not
the original ones. All other solvers are the same. Under exchanged keys a command that makes an honest party read a pair key
that was not exchanged still voids the win.

The resource refuses each session on a committee with T corrupt parties or more, key generations and batches among them
(Prep.name, and Prep.nameUpTo for many keys, where this holds for each committee of each key). No real party can make this
test, since it reads the corrupt set. It stands for a premise on the deployment: no honest holder deals toward such a
committee, and no honest party runs another session on one, as with a list of fit committees that is fixed ahead
(Members.Ok in MoulinUnaided/Statement/Outputs). No claim derives the test from this premise. The resource also deals nothing to
corrupt receivers, which is sound only below T of them, so no run of these games is a true move to such a
committee. In the protocol a true
move to such a committee hands over the key, and this win counts the forgery, unless an honest new party ends the move
with the key. A holding of the line with T corrupt parties still excuses each message (Bearing). By reading, the same test
keeps the line fit, which no claim states. So this test alone bounds the corrupt parties here.

These claims read the original win and have no twin here: WireToSigner, WireExchanged, WireMoves, OneKey and the forms Composes.
Adaptive corruption has its own, smaller win in Adaptive/Refused. QuantumWire, ReleasedJoin, the forms on the engine
(Joined, OneKey, Active, Whole), the ties to code, secrecy, robustness and blame keep the loss by commands unless another
folder Refused restates them. The counts of calls, the sizes of the
added terms and the witnesses are not restated, and no witness shows that a new chance is strictly larger,
or that the game with the sampler can be won. The steps
OnWire, WireOneKey, ToIdeal, ManyKeys and SamplerCost are stated here since the proofs pass through them, and have no
top. The comments of the definitions are the original ones, and the names in them mean the definitions here. The game and
Played of Quantum repeat those of Refused/Statement in the form of Statement/Quantum. -/
noncomputable section
section
namespace MoulinUnaided
open Classical Common Common.Threshold Common.Channels Moulin
variable (f : Functions) (Q : Caps) (C : Finset ℕ) (A : Adversary (Real (protocol Q) (suite f)) (Forgery τ))
namespace Refused
/-- The chance of a forgery on real messages, in the notion of `forgery`. -/
def wireForgery : ℝ := (wired (model Q)).adv (.random IdealSigner.Oracle.law) C ((wired (model Q)).bearing.unanswered 4) A
/-- The real game with the streams of honest pairs left open, on which both solvers run. -/
def leftOpen := openGame (model Q) C (onLog ((model Q).bearing.unanswered 4) (fun _ => .init, (.empty, 0), .init _)) A
/-- Two inputs of the hash with one value, from two views with one digest. -/
def toHash : Prog IdealSigner.Oracle IdealSigner.Oracle.Answer ((Name ⊕ Octets 64 × Part) × (Name ⊕ Octets 64 × Part)) :=
  (fun p => parting f.hash (readView p.1).1 (readView p.2).1 (readView p.1).2 (readView p.2).2) <$>
    toCollision (τ := τ) (Γ := suite f) (leftOpen f Q C A) ((⟨0, .keygen ⟨0, ∅, 0⟩, none, []⟩, ∅), [])
/-- What real messages cost, at up to `2^72` steps and `2^180` calls of the hash of commitments. -/
def wireCost : ℝ := prfMany (.random IdealSigner.Oracle.law) f.prf (toPrf (τ := τ) (Γ := suite f) (leftOpen f Q C A)) +
  collision (.random IdealSigner.Oracle.law) (fun x => pure (f.hash x)) (toHash f Q C A) + 1 / 2 ^ 149
/-- **A forger on real messages gives one over the board.** -/
def OnWire : Prop := ∀ f Q C A, Bounded f Q A → wireForgery f Q C A ≤ forgery Q C (simulator 2 A) + wireCost f Q C A
/-- **And so solvers for ML-DSA-65's own problems.** The adversary makes `n` calls of the oracles and `M` steps and calls
of the preprocessing. -/
def WireSecure : Prop := ∀ f Q C A α n M, Q.names = 1 → IdealSigner.Range Q.signer α → Bounded f Q A →
  (∀ w, (A w).Calls (realMoves (τ := τ) (fun _ => true) false fun _ => false) n) →
  (∀ w, (A w).Calls (realMoves (τ := τ) (fun _ => false) true fun _ => true) M) → n + 2790 * M ≤ 2 ^ 256 →
  let B := reduction Q C (simulator 2 A); let extra := Q.extra n (5 * M) + wireCost f Q C A
  wireForgery f Q C A ≤ IdealSigner.bound Q.resharings Q.attempts α (IdealSigner.toLattices Q.signer B) + extra ∧
  wireForgery f Q C A ≤ IdealSigner.bound Q.resharings Q.attempts α
    (IdealSigner.toForgery Q.signer B + hashed n (5 * M) / 2 ^ 512) + extra
end Refused
end MoulinUnaided
end

section
namespace MoulinUnaided
open Classical Common Common.Threshold Common.Channels Moulin Finset
open IdealSigner (Oracle)
variable (f : Functions) (Q : Caps) (C : Finset ℕ)
namespace Refused
/-- What real messages cost, with one term for each key of an honest pair. A step reads 1,280 streams at most. -/
def wireTerms (A : Adversary (Real (protocol Q) (suite f)) (Forgery τ)) (n : ℕ) : ℝ :=
  oneKey (.random Oracle.law) f.prf (toPrf (τ := τ) (Γ := suite f) (leftOpen f Q C A)) (1280 * n) +
  collision (.random Oracle.law) (fun x => pure (f.hash x)) (toHash f Q C A) + 1 / 2 ^ 149
/-- **A forger on real messages gives one over the board**, or a solver against the PRF under one key or against the hash. -/
def WireOneKey : Prop := ∀ f Q C A n, Steps f Q A n → wireForgery f Q C A ≤ forgery Q C (simulator 2 A) + wireTerms f Q C A n
end Refused
end MoulinUnaided
end

section
namespace MoulinUnaided.Exchanges
open Classical Common Common.Threshold Common.Channels Moulin Finset Function
open IdealSigner (Oracle)
variable (f : Functions) (Q : Caps) (C : Finset ℕ) {K₀ X : Type} [Fintype K₀] [Inhabited K₀] [AddCommGroup (Octets 32)] {κ : Capsule K₀}
  {σ : Slots} (party : Fin σ.U → ℕ) (F₀ : K₀ → Half κ σ (Context (τ := τ) κ X (suite f)) → Octets 32)
  (A : Starting (protocol Q) (suite f) κ σ X (Forgery τ))
namespace Refused
def network : Network κ σ Oracle Oracle.Answer (Context (τ := τ) κ X (suite f)) (Octets 32) := started (τ := τ) (Γ := suite f) party
  (leftOpen (model Q) C (onLog ((model Q).bearing.unanswered 4) (fun _ => .init, (.empty, 0), .init _)) A)
/-- The chance of a forgery on real messages under keys exchanged as the game goes, in the notion of `forgery`. -/
def forgeryOnKeys : ℝ := (Env.random Oracle.law).Pr (realKeys F₀ (network f Q C party A))
/-- What the exchange costs for each slot: a failure of decapsulation, IND-CCA of the KEM, and the PRF under one key. -/
def keyTerms : ℝ := let E := Env.random Oracle.law; let N := network f Q C party A
  σ.n * κ.failure + ∑ m, κ.kem.cca E (toCca F₀ N m) + oneKey E F₀ (toPrfOfSlots F₀ N) σ.n
end Refused
end MoulinUnaided.Exchanges
end

section
namespace MoulinUnaided.Exchanges
open Classical Common Common.Threshold Common.Channels Moulin Finset Function
open IdealSigner (Oracle)
namespace Refused
/-- **A forger under exchanged keys gives one under ideal keys**, which makes the same moves. -/
def ToIdeal : Prop := ∀ f Q C (K₀ X : Type) [Fintype K₀] [Inhabited K₀] [AddCommGroup (Octets 32)] (κ : Capsule K₀) (σ : Slots) party F₀
  (A : Starting (protocol Q) (suite f) κ σ X (Forgery τ)), let B := alone (τ := τ) (Γ := suite f) F₀ A
  forgeryOnKeys f Q C party F₀ A ≤ Refused.wireForgery f Q C B + keyTerms f Q C party F₀ A ∧
  ∀ (o : Move (Real (protocol Q) (suite f)) → Bool) m, (∀ w, (A w).Calls (Sum.elim o fun _ => false) m) → ∀ w, (B w).Calls o m
/-- **And so solvers for ML-DSA-65's own problems**, for the KEM, for the PRF under one key and for the hash. The adversary makes
`s` steps, `n` calls of the oracles, `M` steps and calls of the preprocessing, and `2^180` calls of the hash of commitments at most. -/
def Secure : Prop := ∀ f Q C (K₀ X : Type) [Fintype K₀] [Inhabited K₀] [AddCommGroup (Octets 32)] (κ : Capsule K₀) (σ : Slots) party F₀
  (A : Starting (protocol Q) (suite f) κ σ X (Forgery τ)) α s n M, Q.names = 1 → IdealSigner.Range Q.signer α → s ≤ 2 ^ 72 →
  (∀ w, (A w).Calls (· matches .inl (.step ..)) s) → (∀ w, (A w).Calls (· matches .inl (.ideal _ (.inr (.G ..)))) (2 ^ 180)) →
  (∀ w, (A w).Calls (Sum.elim (realMoves (τ := τ) (fun _ => true) false fun _ => false) fun _ => false) n) →
  (∀ w, (A w).Calls (Sum.elim (realMoves (τ := τ) (fun _ => false) true fun _ => true) fun _ => false) M) → n + 2790 * M ≤ 2 ^ 256 →
  let A' := alone (τ := τ) (Γ := suite f) F₀ A; let B := reduction Q C (simulator 2 A')
  let extra := Q.extra n (5 * M) + Refused.wireTerms f Q C A' s + keyTerms f Q C party F₀ A
  forgeryOnKeys f Q C party F₀ A ≤ IdealSigner.bound Q.resharings Q.attempts α (IdealSigner.toLattices Q.signer B) + extra ∧
  forgeryOnKeys f Q C party F₀ A ≤ IdealSigner.bound Q.resharings Q.attempts α
    (IdealSigner.toForgery Q.signer B + hashed n (5 * M) / 2 ^ 512) + extra
end Refused
end MoulinUnaided.Exchanges
end

section
namespace MoulinUnaided
open Common Common.Threshold Common.Channels Moulin Finset Classical Function
open IdealSigner (Oracle)
namespace Refused
/-- The chance of a forgery under any of the keys, in the model and at the level of `forgery`. -/
def forgeryMany (G : ℕ) (Q : Caps) (C : Finset ℕ) (A : Adversary (many G Q) (Forgery τ)) : ℝ :=
  (capped _ Q).adv (.random Oracle.law) C ((capped _ Q).bearing.unanswered 4) A
end Refused
end MoulinUnaided
end

section
namespace MoulinUnaided
open Common Common.Threshold Common.Channels Moulin Finset Classical Function
open IdealSigner (Oracle)
variable {G : ℕ} {Q : Caps} (g : ℕ)
namespace Refused
/-- **Many keys from one.** A forger against `G` key generations wins no more often than the `G` reductions win together. -/
def ManyKeys : Prop := ∀ G Q C (A : Adversary (many G Q) (Forgery τ)),
  forgeryMany G Q C A ≤ ∑ g ∈ range G, forgery Q C (atKey g C A)
/-- **A forger under any of `G` keys** gives, for each guess, solvers for MLWE and SelfTargetMSIS at the parameters of ML-DSA-65,
and also a key-only forger against ML-DSA-65 with `t` in full or a finder of its key. The adversary makes `n` oracle calls and `M`
other moves. -/
def ManySecure : Prop := ∀ G Q C (A : Adversary (many G Q) (Forgery τ)) α n M, Q.names = 1 → IdealSigner.Range Q.signer α →
  (∀ i, Law.Calls Move.isOracle (A i) n) → Sends Move.isOracle A M → n + 1155 * M ≤ 2 ^ 256 →
  let B g := reduction Q C (atKey g C A); let bound := IdealSigner.bound Q.resharings Q.attempts α
  forgeryMany G Q C A ≤ ∑ g ∈ range G, bound (IdealSigner.toLattices Q.signer (B g)) + G * Q.extra (n + 39 * M) (2 * M) ∧
  forgeryMany G Q C A ≤ ∑ g ∈ range G, bound (IdealSigner.toForgery Q.signer (B g) + hashed (n + 39 * M) (2 * M) / 2 ^ 512) +
    G * Q.extra (n + 39 * M) (2 * M)
end Refused
end MoulinUnaided
end

section
namespace MoulinUnaided.Quantum
open Classical Common Common.Threshold Moulin _root_.Quantum
open IdealSigner (Oracle)
variable (Q : Caps) (C : Finset ℕ) (𝒜 : Forger Q)
namespace Refused
/-- The game of `forgery` as code around the adversary. -/
def game : Code Start (Move.Reply (S := scheme Q)) (Forgery τ) Unit Oracle.Answer Prop where
  σ := Config (scheme Q)
  first _ := (fun r => (((), fun i => if i ∈ C then some (r.2.1 i) else none), ⟨⟨(), C.toList.map .corrupt⟩, r.2.1, r.2.2⟩)) <$>
    (scheme Q).setup
  host := (model Q).answer
  last := (model Q).bearing.unanswered 4
/-- **The chance of the shadow is the chance by Born's rule.** The game answers an oracle call by that one call. So on tables
that are drawn whole, `forgery` is the weight of the branches of the quantum run on which the adversary wins. -/
def Played : Prop := ∀ Q C, (∀ A, Refused.forgery Q C A = (Env.random Oracle.law).Pr ((game Q C).run A ())) ∧
  Law.Pointwise Move.isOracle (fun _ => true) 1 (game Q C).host ∧ Tabled (.random Oracle.law) (fun _ => true) ∧
  ∀ (𝒜 : Forger Q) q d h (T : Mixture (.random Oracle.law) fun _ => true), 𝒜.Caps Move.isOracle 1 q d h →
    Refused.forgery Q C 𝒜.shadow = (∫⁻ ω, ∑' s, (T.part ω).start s * ((𝒜.inside (game Q C)).tree ()).form (T.part ω).answer
      (value (T.part ω).answer) (fun r => if r.1 then 1 else 0) 𝒜.start s ∂T.μ).toReal
/-- **The same, ending in EUF-CMA of the stock signer** with the stock public key. It covers classical forgers (`Covers`) at the cubic term, and `AtStock.Board.Single` at a quadratic one. -/
def AtStock : Prop := ∀ Q C 𝒜 α q d h M pre S N L, Inside Q 𝒜 α q d h M → 814 ≤ L → L ≤ 2 ^ 64 →
  Refused.forgery Q C 𝒜.shadow ≤ IdealSigner.bound Q.resharings Q.attempts α
    (IdealSigner.toStock Q.signer (circuit Q C 𝒜 h M).shadow pre S N L + searched q d h M) + added Q q d h M
/-- **In numbers**, at the order `2^12`. -/
def Figure : Prop := ∀ Q C 𝒜 q d h M, Sized Q q d h M → Counts Q 𝒜 q d h M → let B := (circuit Q C 𝒜 h M).shadow
  Refused.forgery Q C 𝒜.shadow ≤ 1.02 * (IdealSigner.toForgery Q.signer B + 1 / 2 ^ 148) ^ (0.9978 : ℝ) + 1 / 2 ^ 71 ∧
  Refused.forgery Q C 𝒜.shadow ≤ 1.02 * (IdealSigner.toLattices Q.signer B + 1 / 2 ^ 4000) ^ (0.9978 : ℝ) + 1 / 2 ^ 71
end Refused
end MoulinUnaided.Quantum
end

section
namespace MoulinUnaided.Quantum
open Classical Common Common.Threshold Moulin _root_.Quantum Finset
open IdealSigner (Oracle)
variable {G : ℕ} {Q : Caps} (g : ℕ) (C : Finset ℕ) (𝒜 : ManyForger G Q)
namespace Refused
/-- The game of `forgeryMany` as code around the adversary. -/
def manyGame (G : ℕ) (Q : Caps) : Code Start (Move.Reply (S := many G Q)) (Forgery τ) Unit Oracle.Answer Prop :=
  ⟨Config (many G Q), fun _ => opening C <$> (many G Q).setup, (capped _ Q).answer, (capped _ Q).bearing.unanswered 4⟩
/-- **The chance of the shadow is the chance by Born's rule**, as for one key. -/
def ManyPlayed : Prop := ∀ G Q C (𝒜 : ManyForger G Q) q d h (T : Mixture (.random Oracle.law) fun _ => true), 𝒜.Caps Move.isOracle 1 q d h →
  Refused.forgeryMany G Q C 𝒜.shadow = (∫⁻ ω, ∑' s, (T.part ω).start s * ((𝒜.inside (manyGame C G Q)).tree ()).form (T.part ω).answer
    (value (T.part ω).answer) (fun r => if r.1 then 1 else 0) 𝒜.start s ∂T.μ).toReal
/-- **Many keys from one.** The forgers keep `q` and `d`, so `Secure`, `AtStock` and `Figure` apply to each of them. -/
def ManyKeys : Prop := ∀ G Q C (𝒜 : ManyForger G Q) f q d h M, 𝒜.Caps Move.isOracle 1 q d h → Sends Move.isOracle 𝒜.shadow M →
  Refused.forgeryMany G Q C 𝒜.shadow ≤ ∑ g ∈ range G, Refused.forgery Q C (guessing g C 𝒜 f h M).shadow ∧
  ∀ g, Counts Q (guessing g C 𝒜 f h M) q d (h + 39 * M) (2 * M) ∧ ∀ enc : (β : Type) → β → 𝒜.S.V,
    𝒜.Usual Move.isOracle (fun x => enc x.Reply) q d h → (guessing g C 𝒜 f h M).Usual Move.isOracle (fun x => enc x.Reply) q d (h + 39 * M)
/-- **A quantum forger under any of `G` keys** gives quantum solvers for MLWE and SelfTargetMSIS, one pair for each guess. -/
def ManySecure : Prop := ∀ G Q C (𝒜 : ManyForger G Q) f α q d h M, Q.names = 1 → IdealSigner.Range Q.signer α →
  𝒜.Caps Move.isOracle 1 q d h → Sends Move.isOracle 𝒜.shadow M → q + h + 1155 * M ≤ 2 ^ 256 →
  Refused.forgeryMany G Q C 𝒜.shadow ≤ ∑ g ∈ range G, IdealSigner.bound Q.resharings Q.attempts α (IdealSigner.toLattices Q.signer
    (circuit Q C (guessing g C 𝒜 f h M) (h + 39 * M) (2 * M)).shadow) + G * added Q q d (h + 39 * M) (2 * M)
end Refused
end MoulinUnaided.Quantum
end

section
namespace MoulinUnaided
open Common Common.Threshold Common.Channels Moulin
open IdealSigner (Oracle)
namespace Refused
/-- The chance of a forgery with masks from the sampler, in the model and at the level of `forgery`. -/
def sampledForgery (Q : Caps) (C : Finset ℕ) (A : Adversary (scheme Q) (Forgery τ)) : ℝ :=
  let M := capped (sampledScheme Q) Q; M.adv (.random Oracle.law) C (M.bearing.unanswered 4) fun w => (A w).via (toSampled Q)
/-- **The sampler costs a factor** `exp(2^-88)` for each share conversion, against every adversary. -/
def SamplerCost : Prop := ∀ Q C A, sampledForgery Q C A ≤ Q.sampler * forgery Q C A
/-- **The bounds of `Secure` with masks from the sampler.** -/
def SampledSecure : Prop := ∀ Q C A α n M, Within Q A α n M → let B := reduction Q C A
  let bound := IdealSigner.bound Q.resharings Q.attempts α
  sampledForgery Q C A ≤ Q.sampler * (bound (IdealSigner.toLattices Q.signer B) + Q.extra n M) ∧
  sampledForgery Q C A ≤ Q.sampler * (bound (IdealSigner.toForgery Q.signer B + hashed n M / 2 ^ 512) + Q.extra n M)
end Refused
end MoulinUnaided
end

namespace MoulinUnaided.Refused
/-- The chances on real messages, under many keys, with the sampler and under exchanged keys are at least those of the games as
they stand. -/
def FormsLarger : Prop := (∀ f Q C A, MoulinUnaided.wireForgery f Q C A ≤ wireForgery f Q C A) ∧
  (∀ G Q C A, MoulinUnaided.forgeryMany G Q C A ≤ forgeryMany G Q C A) ∧ (∀ Q C A, MoulinUnaided.sampledForgery Q C A ≤ sampledForgery Q C A) ∧
  ∀ f Q C (K₀ X : Type) [Fintype K₀] [Inhabited K₀] [AddCommGroup (Octets 32)] (κ : Common.Channels.Capsule K₀) σ party F₀
    (A : Exchanges.Starting (protocol Q) (suite f) κ σ X (Common.Threshold.Forgery τ)),
    Exchanges.forgeryOnKeys f Q C party F₀ A ≤ Exchanges.Refused.forgeryOnKeys f Q C party F₀ A
end MoulinUnaided.Refused
