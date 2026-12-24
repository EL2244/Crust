import ExactSeeds.SlotBatch.Statement.Played
import ExactSeeds.SlotBatch.Statement.WholeClaims
/-! # The whole protocol on slots: the game on approvals

The game of `Statement.Whole` counts a message as signed by the runs that honest parties have started. The game here reads approvals alone, as
`ExactSeeds.Statement.Approvals` does over the ideal engine. The forger wins on a message that too few honest holders have approved under the key. -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined
open Classical Finset Function Common Common.Regularity
open SlotRuns (Engine)
open SeedEngine.Setup.Setting (Serves)
open scoped BigOperators

namespace Suite
variable {Γ : Profile} {G : Engine Γ} {S : Suite Γ G} (H : Bytes → Out) (C : Finset G.H)
/-- An honest party has stored the key, the stock verifier accepts, at most `cap` attempts went on under the key, and fewer than `k` honest
holders have approved the message under it. -/
def Outvoted (cap k : ℕ) (m : S.Memory) (kid : S.Kid) (st : kid.J.State) (msg : Bytes) (σ : Sig) : Prop :=
  (∃ i ∉ C, m.keys i kid ≠ none) ∧ accepts (LowerBounds.Exact.fixedHash H) 55 (.of kid.pk.1 kid.pk.2) msg σ = pure True ∧
  st.attempts C ≤ cap ∧ #{j | j ∉ C ∧ msg ∈ (st.party j).mind.approves} < k
variable (Y : S.Keyring) {P : SeedEngine.Setup.Setting} (T : Serves S.E Y.keying P) (F : P.Dg → Y.keying.Fn) (W : P.Wiring)
/-- **The game on approvals.** -/
def votesGame (cap k : ℕ) (B : S.Attacker W) : ℝ :=
  wholeChance H C Y T F W B fun a m st => Outvoted H C cap k m a.1 (st a.1) a.2.1 a.2.2
end Suite
open Suite

/-- **A forgery on a message that fewer than `k` honest holders approved wins the ordinary game,** if `k` and the corrupt holders together do not
pass the number of approvers. -/
def WholeVotes : Prop := ∀ (H : Bytes → Out) (Γ : Profile) (G : Engine Γ) (S : Suite Γ G) (Y : S.Keyring)
    (P : SeedEngine.Setup.Setting) (T : Serves S.E Y.keying P) (F : P.Dg → Y.keying.Fn) (W : P.Wiring) (C : Finset G.H) (cap k : ℕ)
    (B : S.Attacker W), k + #C ≤ Γ.approvers →
  votesGame H C Y T F W cap k B ≤ wholeGame Y T F W H C cap false B
/-- **Unforgeability on approvals.** A forger of the whole protocol on a message that fewer than `approvers - f` honest holders approved has the bound of
`WholeUnforgeable`, under its premises. -/
def VotesUnforgeable : Prop := ∀ (H : Bytes → Out) (expandA : Rho → Mat) (Γ : Profile) (G : Engine Γ) (S : Suite Γ G)
    (h : ∀ A, (S.J A).D.Sound) (Y : S.Keyring) (P : SeedEngine.Setup.Setting) (T : Serves S.E Y.keying P) (F : P.Dg → Y.keying.Fn)
    (W : P.Wiring) (C : Finset G.H) (Q L k r q apart : ℕ) (δ η ε : ℝ)
    (B : S.Attacker W) (m : SeedEngine.Setting.Counts) (n : Counts), P.Ok → S.Fits expandA C k → (∀ A, (S.J A).Fits A C k) →
    G.Fits C k → Y.Reads δ apart → B.Keeps m n q → m.names ≤ r + 1 → (∀ A, reading (S.J A) n δ apart ≤ η) →
    (∀ A, (S.J A).term n k ≤ ε) → Γ.σ.delta < 1 →
  let V : World := .plain H expandA
  let U := Γ.setting
  let B' := Online.toStock V U L (toOnline S.J h V C Q (toOne Y T F W H C r B))
  let each : ℝ := (n.batch.hashes + n.hashes : ℕ) / 2 ^ 256 + η + ε + G.bound n.runs k
  votesGame H C Y T F W Q (Γ.approvers - Γ.f) B ≤ once Y T F W H C Q false B m q k δ apart + (r + 1) * (each + U.theta ^ Q *
    (V.euf65 true (L + 1) B' + (𝔼 rho, min 1 (Q * U.term (expandA rho))) + Q / 2 ^ 299))
/-- **The cap and the count of approvals take nothing from a forger that keeps to them.** Let each order name at most `k` attempts. Take a forger that asks for at most `n` starts of
batches under keys and for no approval of `msg`, and that makes any other calls. It wins the game at the cap `n k` whenever it names a stored key and a signature on
`msg` that the verifier accepts. The forger in the proof of `WholeWins` is of this kind. -/
def VotesOpen : Prop := ∀ (H : Bytes → Out) (Γ : Profile) (G : Engine Γ) (S : Suite Γ G) (Y : S.Keyring)
    (P : SeedEngine.Setup.Setting) (T : Serves S.E Y.keying P) (F : P.Dg → Y.keying.Fn) (W : P.Wiring) (C : Finset G.H) (n k : ℕ)
    (msg : Bytes) (B : S.Attacker W), (∀ A x, ∀ y ∈ (S.J A).order x, y.r.attempts.length ≤ k) →
    B.Calls (Acts.mark (onKeys fun | .inr (.start ..) => true | _ => false)) n →
    B.Calls (Acts.mark (onKeys fun | .inr (.approve _ m) => m = msg | _ => false)) 0 →
  wholeChance H C Y T F W B (fun a m _ => a.2.1 = msg ∧ (∃ i ∉ C, m.keys i a.1 ≠ none) ∧
    accepts (LowerBounds.Exact.fixedHash H) 55 (.of a.1.pk.1 a.1.pk.2) a.2.1 a.2.2 = pure True) ≤ votesGame H C Y T F W (n * k) 1 B
end ExactSeeds.SlotBatch.Joined
