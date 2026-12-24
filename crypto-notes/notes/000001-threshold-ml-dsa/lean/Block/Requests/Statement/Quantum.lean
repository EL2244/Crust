import Block.Requests.Statement
import Block.Statement.Quantum
/-! # Requests with lists on blocks, against quantum adversaries

The adversary is that of `Block.Statement.Quantum`, against the scheme with lists. The reduction to single attempts keeps its quantum calls and
layers. The board, the coin and preprocessing are ideal, corruption is static, and there is one key generation. The limits of that file on
private oracles, tables and depth hold here. -/
noncomputable section
namespace Block.Requests
open Classical Common Common.Threshold Moulin _root_.Quantum
open IdealSigner (Oracle)
open MoulinTracked.Signer (Kit Loss bound toLattices toForgery lines18)
section
variable [Kit]

abbrev Start := Unit × (ℕ → Option State)
abbrev Forger (Q : Caps) := _root_.Quantum.Attacker Start (Move (lists Q)) Move.Reply (Forgery τ')
variable (Q : Caps) (C : Finset ℕ) (𝒜 : Forger Q)
/-- The game of `forgery'` as code around the adversary. -/
def game : Code Start (Move.Reply (S := lists Q)) (Forgery τ') Unit Oracle.Answer Prop :=
  ⟨Config (lists Q), fun _ => (fun r => (((), fun i => if i ∈ C then some (r.2.1 i) else none), ⟨⟨(), C.toList.map .corrupt⟩, r.2.1, r.2.2⟩)) <$>
    (lists Q).setup, (model' Q).answer, (model' Q).bearing.unanswered 4⟩
/-- The reduction `unlist` as code. -/
def code : Code Start (Move.Reply (S := lists Q)) (Forgery τ') Quantum.Start (Move.Reply (S := scheme Q)) (Forgery τ) :=
  ⟨Seen Q, fun _ => pure (((), fun i => if i ∈ C then some (.init, fun _ => none) else none), ⟨⟨(), C.toList.map .corrupt⟩, fun _ _ => none, ∅, .init _⟩),
    listHost, fun f _ => pure ⟨hold f.origin, f.msg, f.sig⟩⟩
/-- The quantum caller of single attempts. It stops with `f` before a classical call past `h + M`, which only branches of weight 0 reach. -/
def unlisted (f : Forgery τ) (h M : ℕ) : Quantum.Forger Q := (𝒜.inside (code Q C)).trimmed Move.isOracle f (h + M)
end
/-- **The chance of the shadow is the chance by Born's rule.** -/
def Played : Prop := ∀ [Kit] Q C (𝒜 : Forger Q) q d h (T : Mixture (.random Oracle.law) fun _ => true), 𝒜.Caps Move.isOracle 1 q d h →
  forgery' Q C 𝒜.shadow = (∫⁻ ω, ∑' s, (T.part ω).start s * ((𝒜.inside (game Q C)).tree ()).form (T.part ω).answer
    (value (T.part ω).answer) (fun r => if r.1 then 1 else 0) 𝒜.start s ∂T.μ).toReal
/-- Each classical adversary is a quantum one with no quantum call. -/
def Covers : Prop := ∀ [Kit] Q (A : Adversary (lists Q) (Forgery τ')) h M, (∀ i, Law.Calls Move.isOracle (A i) h) →
  ∃ 𝒜 : Forger Q, 𝒜.shadow = A ∧ 𝒜.Caps Move.isOracle 1 0 0 h ∧ (Sends Move.isOracle A M → Sends Move.isOracle 𝒜.shadow M)
/-- The caller keeps `q` and `d`, and it is of the usual model if the adversary is, so `Quantum.Programs` applies to it. -/
def Unlisted : Prop := ∀ [kit : Kit] Q C (𝒜 : Forger Q) f q d h M, 𝒜.Caps Move.isOracle 1 q d h → Sends Move.isOracle 𝒜.shadow M →
  Quantum.Counts Q (unlisted Q C 𝒜 f h M) q d (h + M) (2 * (kit.m + 1) * M) ∧ ∀ enc : (β : Type) → β → 𝒜.S.V,
    𝒜.Usual Move.isOracle (fun x => enc x.Reply) q d h → (unlisted Q C 𝒜 f h M).Usual Move.isOracle (fun x => enc x.Reply) q d (h + M)
/-- **A quantum forger against the scheme with lists** gives the quantum solvers of `Quantum.Bounded`. -/
def QuantumSecure [kit : Kit] (N : ℕ) (l : Loss) : Prop := ∀ Q C (𝒜 : Forger Q) f α q d h M, let M' := 2 * (kit.m + 1) * M
  Quantum.Range Q N → Q.names = 1 → 1 < α → α ≤ 2 ^ 16 → 𝒜.Caps Move.isOracle 1 q d h → Sends Move.isOracle 𝒜.shadow M →
  q + h + M + 510 * M' ≤ 2 ^ 256 → let B := (Quantum.circuit Q C (unlisted Q C 𝒜 f h M) (h + M) M').shadow
  forgery' Q C 𝒜.shadow ≤ bound l Q.resharings α (toLattices Q.signer B) + Quantum.added Q q d (h + M) M' ∧
  forgery' Q C 𝒜.shadow ≤ bound l Q.resharings α (toForgery Q.signer B + Quantum.searched q d (h + M) M') + Quantum.added Q q d (h + M) M'
/-- At each of the two sets and both caps. -/
def QuantumLines : Prop :=
  (@QuantumSecure lines18 (2 ^ 60) ⟨1680, 1.040, 1 / 2 ^ 130⟩ ∧ @QuantumSecure lines18 (2 ^ 64) ⟨672, 1.216, 1 / 2 ^ 131⟩) ∧
  @QuantumSecure wide18 (2 ^ 60) ⟨1424, 1.071, 1 / 2 ^ 128⟩ ∧ @QuantumSecure wide18 (2 ^ 64) ⟨480, 1.339, 1 / 2 ^ 130⟩
/-- **The added terms** for blocks of 238 stay below `2^-71` at `2^140` calls and moves, with at most `2^119` moves. -/
def QuantumSmall : Prop := ∀ (Q : Caps) q d h M, Q.names = 1 → Q.resharings ≤ 2 ^ 22 → 238 * Q.blocks ≤ 2 ^ 64 → Q.attempts ≤ 2 ^ 60 → d ≤ q →
  q + h + M ≤ 2 ^ 140 → M ≤ 2 ^ 119 → Quantum.added Q q d (h + M) (478 * M) ≤ 1 / 2 ^ 71 ∧ Quantum.searched q d (h + M) (478 * M) ≤ 1 / 2 ^ 228
end Block.Requests
