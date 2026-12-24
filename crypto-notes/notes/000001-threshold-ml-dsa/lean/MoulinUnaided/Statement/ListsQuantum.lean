import MoulinUnaided.Statement.Lists
import MoulinUnaided.Statement.Quantum
/-! # Requests with lists, against quantum adversaries

The adversary is that of `Quantum`, against the scheme of `Lists`. The reduction to single attempts keeps its quantum calls and
layers. The board and preprocessing are ideal, corruption is static, and there is one key generation. The range is that of `Quantum`: the added terms
pass 1 at `2^170` calls (classical, or of free depth) or `2^152` moves, so the classical bounds of `Lists` and `AtStock.Board.Listed` reach further. -/
noncomputable section
namespace MoulinUnaided.Lists
open Classical Common Common.Threshold Moulin _root_.Quantum
open IdealSigner (Oracle)

abbrev Start := Unit × (ℕ → Option State)
abbrev Forger (Q : Caps) := _root_.Quantum.Attacker Start (Move (lists Q)) Move.Reply (Forgery τ')
variable (Q : Caps) (C : Finset ℕ) (𝒜 : Forger Q)
/-- The game of `forgery'` as code around the adversary. -/
def game : Code Start (Move.Reply (S := lists Q)) (Forgery τ') Unit Oracle.Answer Prop :=
  ⟨Config (lists Q), fun _ => (fun r => (((), fun i => if i ∈ C then some (r.2.1 i) else none), ⟨⟨(), C.toList.map .corrupt⟩, r.2.1, r.2.2⟩)) <$>
    (lists Q).setup, (model' Q).answer, (model' Q).unanswered 4⟩
/-- **The chance of the shadow is the chance by Born's rule.** -/
def Played : Prop := ∀ Q C (𝒜 : Forger Q) q d h (T : Mixture (.random Oracle.law) fun _ => true), 𝒜.Caps Move.isOracle 1 q d h →
  forgery' Q C 𝒜.shadow = (∫⁻ ω, ∑' s, (T.part ω).start s * ((𝒜.inside (game Q C)).tree ()).form (T.part ω).answer
    (value (T.part ω).answer) (fun r => if r.1 then 1 else 0) 𝒜.start s ∂T.μ).toReal
/-- Each classical adversary is a quantum one with no quantum call, so the claims below cover it, at the cubic term. -/
def Covers : Prop := ∀ Q (A : Adversary (lists Q) (Forgery τ')) h M, (∀ i, Law.Calls Move.isOracle (A i) h) →
  ∃ 𝒜 : Forger Q, 𝒜.shadow = A ∧ 𝒜.Caps Move.isOracle 1 0 0 h ∧ (Sends Move.isOracle A M → Sends Move.isOracle 𝒜.shadow M)
/-- The reduction `unlist` as code. -/
def code : Code Start (Move.Reply (S := lists Q)) (Forgery τ') Quantum.Start (Move.Reply (S := scheme Q)) (Forgery τ) :=
  ⟨Seen Q, fun _ => pure (((), fun i => if i ∈ C then some (.init, fun _ => none) else none), ⟨⟨(), C.toList.map .corrupt⟩, fun _ _ => none, ∅, .init _⟩),
    listHost, fun f _ => pure ⟨hold f.origin, f.msg, f.sig⟩⟩
/-- The quantum caller of single attempts. It stops with `f` before a classical call past `h + M`, which only branches of weight 0 reach. -/
def unlisted (f : Forgery τ) (h M : ℕ) : Quantum.Forger Q := (𝒜.inside (code Q C)).trimmed Move.isOracle f (h + M)
/-- The caller keeps `q` and `d`, and it is of the usual model if the adversary is, so `Quantum.Solvers` applies to it. -/
def Unlisted : Prop := ∀ Q C (𝒜 : Forger Q) f q d h M, 𝒜.Caps Move.isOracle 1 q d h → Sends Move.isOracle 𝒜.shadow M →
  Quantum.Counts Q (unlisted Q C 𝒜 f h M) q d (h + M) (64 * M) ∧ ∀ enc : (β : Type) → β → 𝒜.S.V,
    𝒜.Usual Move.isOracle (fun x => enc x.Reply) q d h → (unlisted Q C 𝒜 f h M).Usual Move.isOracle (fun x => enc x.Reply) q d (h + M)
/-- **A quantum forger against the scheme with lists** gives the quantum solvers of `Quantum.Secure`, and those of `Quantum.AtStock`,
which end in EUF-CMA of the stock signer. -/
def QuantumSecure : Prop := ∀ Q C (𝒜 : Forger Q) f α q d h M, Q.names = 1 → IdealSigner.Range Q.signer α →
  𝒜.Caps Move.isOracle 1 q d h → Sends Move.isOracle 𝒜.shadow M → q + h + M + 558 * (64 * M) ≤ 2 ^ 256 →
  let B := (Quantum.circuit Q C (unlisted Q C 𝒜 f h M) (h + M) (64 * M)).shadow; let bound := IdealSigner.bound Q.resharings Q.attempts α
  let added := Quantum.added Q q d (h + M) (64 * M); let searched := Quantum.searched q d (h + M) (64 * M)
  forgery' Q C 𝒜.shadow ≤ bound (IdealSigner.toLattices Q.signer B) + added ∧
  forgery' Q C 𝒜.shadow ≤ bound (IdealSigner.toForgery Q.signer B + searched) + added ∧
  ∀ pre S N L, 814 ≤ L → L ≤ 2 ^ 64 → forgery' Q C 𝒜.shadow ≤ bound (IdealSigner.toStock Q.signer B pre S N L + searched) + added
/-- **The added terms** stay below `2^-71` at the caps of `Quantum.Small`, with `2^122` moves in place of `2^128`. -/
def QuantumSmall : Prop := ∀ (Q : Caps) q d h M, Q.names = 1 → Q.resharings ≤ 2 ^ 22 → Q.batches ≤ 2 ^ 55 → Q.attempts ≤ 2 ^ 60 → d ≤ q →
  q + h + M ≤ 2 ^ 140 → M ≤ 2 ^ 122 → Quantum.added Q q d (h + M) (64 * M) ≤ 1 / 2 ^ 71 ∧ Quantum.searched q d (h + M) (64 * M) ≤ 1 / 2 ^ 228
/-- **In numbers**, at these caps and the order `2^12`. At free depth the solvers' advantage may itself be near 1. -/
def Figure : Prop := ∀ Q C (𝒜 : Forger Q) f q d h M, Q.names = 1 → Q.resharings ≤ 2 ^ 22 → Q.batches ≤ 2 ^ 55 → Q.attempts ≤ 2 ^ 60 → d ≤ q →
  q + h + M ≤ 2 ^ 140 → M ≤ 2 ^ 122 → 𝒜.Caps Move.isOracle 1 q d h → Sends Move.isOracle 𝒜.shadow M →
  let B := (Quantum.circuit Q C (unlisted Q C 𝒜 f h M) (h + M) (64 * M)).shadow
  forgery' Q C 𝒜.shadow ≤ 1.02 * (IdealSigner.toForgery Q.signer B + 1 / 2 ^ 148) ^ (0.9978 : ℝ) + 1 / 2 ^ 71 ∧
  forgery' Q C 𝒜.shadow ≤ 1.02 * (IdealSigner.toLattices Q.signer B + 1 / 2 ^ 4000) ^ (0.9978 : ℝ) + 1 / 2 ^ 71
end MoulinUnaided.Lists
