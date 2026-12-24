import MoulinUnaided.Statement.ManyKeys
import MoulinUnaided.Statement.Quantum
/-! # Many key generations, against quantum adversaries

The adversary is that of `Quantum`, against the scheme of `ManyKeys`. Each guess of the key gives a named quantum forger against the
scheme with one key, with the same quantum calls and layers. Corruption is static, and a request names one attempt. The added terms of `Quantum` enter
once for each key, so at `2^22` keys they pass 1 at `2^163` calls (classical, or of free depth) or `2^150` moves, and the classical bound of `ManyKeys` reaches further. -/
noncomputable section
namespace MoulinUnaided.Quantum
open Classical Common Common.Threshold Moulin _root_.Quantum Finset
open IdealSigner (Oracle)

abbrev ManyForger (G : ℕ) (Q : Caps) := _root_.Quantum.Attacker Start (Move (many G Q)) Move.Reply (Forgery τ)
variable {G : ℕ} {Q : Caps} (g : ℕ) (C : Finset ℕ) (𝒜 : ManyForger G Q)
/-- What a game with many keys hands the adversary at the start, and its first state. -/
def opening (r : Unit × (ℕ → Machine) × (many G Q).Shared) : Start × Config (many G Q) :=
  (((), fun i => if i ∈ C then some (r.2.1 i) else none), ⟨⟨(), C.toList.map .corrupt⟩, r.2.1, r.2.2⟩)
/-- The game of `forgeryMany` as code around the adversary. -/
def manyGame (G : ℕ) (Q : Caps) : Code Start (Move.Reply (S := many G Q)) (Forgery τ) Unit Oracle.Answer Prop :=
  ⟨Config (many G Q), fun _ => opening C <$> (many G Q).setup, (capped _ Q).answer, (capped _ Q).unanswered 4⟩
/-- **The chance of the shadow is the chance by Born's rule**, as for one key. -/
def ManyPlayed : Prop := ∀ G Q C (𝒜 : ManyForger G Q) q d h (T : Mixture (.random Oracle.law) fun _ => true), 𝒜.Caps Move.isOracle 1 q d h →
  forgeryMany G Q C 𝒜.shadow = (∫⁻ ω, ∑' s, (T.part ω).start s * ((𝒜.inside (manyGame C G Q)).tree ()).form (T.part ω).answer
    (value (T.part ω).answer) (fun r => if r.1 then 1 else 0) 𝒜.start s ∂T.μ).toReal
/-- The reduction `atKey` as code. -/
def keyCode (G : ℕ) (Q : Caps) : Code Start (Move.Reply (S := many G Q)) (Forgery τ) Start (Move.Reply (S := scheme Q)) (Forgery τ) :=
  ⟨Config (many G Q), fun _ => opening C <$> (many G Q).setup.via fun z => pass (.oracle z), keyHost g, fun f _ => pure f⟩
/-- The quantum forger against one key. It stops with `f` before a classical call past `h + 39 M`, which only branches of weight 0
reach. -/
def guessing (f : Forgery τ) (h M : ℕ) : Forger Q := (𝒜.inside (keyCode g C G Q)).trimmed Move.isOracle f (h + 39 * M)
/-- **Many keys from one.** The forgers keep `q` and `d`, so `Secure`, `AtStock` and `Figure` apply to each of them. -/
def ManyKeys : Prop := ∀ G Q C (𝒜 : ManyForger G Q) f q d h M, 𝒜.Caps Move.isOracle 1 q d h → Sends Move.isOracle 𝒜.shadow M →
  forgeryMany G Q C 𝒜.shadow ≤ ∑ g ∈ range G, forgery Q C (guessing g C 𝒜 f h M).shadow ∧
  ∀ g, Counts Q (guessing g C 𝒜 f h M) q d (h + 39 * M) (2 * M) ∧ ∀ enc : (β : Type) → β → 𝒜.S.V,
    𝒜.Usual Move.isOracle (fun x => enc x.Reply) q d h → (guessing g C 𝒜 f h M).Usual Move.isOracle (fun x => enc x.Reply) q d (h + 39 * M)
/-- **A quantum forger under any of `G` keys** gives quantum solvers for MLWE and SelfTargetMSIS, one pair for each guess. -/
def ManySecure : Prop := ∀ G Q C (𝒜 : ManyForger G Q) f α q d h M, Q.names = 1 → IdealSigner.Range Q.signer α →
  𝒜.Caps Move.isOracle 1 q d h → Sends Move.isOracle 𝒜.shadow M → q + h + 1155 * M ≤ 2 ^ 256 →
  forgeryMany G Q C 𝒜.shadow ≤ ∑ g ∈ range G, IdealSigner.bound Q.resharings Q.attempts α (IdealSigner.toLattices Q.signer
    (circuit Q C (guessing g C 𝒜 f h M) (h + 39 * M) (2 * M)).shadow) + G * added Q q d (h + 39 * M) (2 * M)
/-- The same, given the bound on the ideal signer. -/
def ManyComposes : Prop := IdealSigner.Quantum → ManySecure
end MoulinUnaided.Quantum
