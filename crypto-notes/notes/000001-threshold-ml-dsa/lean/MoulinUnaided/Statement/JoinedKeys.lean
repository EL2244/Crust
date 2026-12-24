import MoulinUnaided.Statement.JoinedWire
import MoulinUnaided.Statement.WireKeys
/-! # Unaided Moulin on the lattice engine, on real messages and under exchanged keys

The keys of honest pairs for the rounds after the final check now come from two encapsulations for each pair, as in `WireKeys`.

*Limits.* Distinct handles need distinct slots, so one exchange cannot serve both a key generation and the batches on its
key, whose keys the specification derives from it. That step is not modelled, and a handle with no slot keeps an ideal key.
The map of slots is fixed before the game, while the coordinator names the sessions, so it may stay on handles with no slot.
Ciphertexts arrive as sent. The terms for the KEM and the PRF are one for each slot, so `2^38` ciphertexts cost 38 bits. The
channels of the engine's own rounds stay ideal, as in `JoinedWire`, and a request names one attempt. -/
noncomputable section
namespace MoulinUnaided.Joined
open Classical Common Common.Threshold Common.Channels Moulin Finset
open IdealSigner (Oracle)
variable {Q : Caps} {Z : Members} {C : Finset ℕ} {R n : ℕ} (f : Functions) {K₀ X : Type} [Fintype K₀] [Inhabited K₀]
  [AddCommGroup (Octets 32)] {κ : Capsule K₀} {σ : Slots} (F₀ : K₀ → Half κ σ X → Octets 32) (slot : (suite f).Handle → Option (Fin σ.n))
  (A : Keyed (joined Q Z C R n) (suite f) κ σ X (Forgery τ))

/-- The real game as the network of the exchange. The key of a handle is that of its slot. -/
def network : Network κ σ Oracle Oracle.Answer X (Octets 32) := exchanged (τ := τ) (Γ := suite f) slot
  (openKeyed (board Q Z C R n) C (onLog ((board Q Z C R n).unanswered 4)
    (fun _ => (.init, ∅), ((⟨0, 0, 0, 0, 0, 0, 0⟩, ⟨[], [], [], []⟩), (.empty, fun _ _ => False), []), .init _)) A)
/-- The chance of a forgery under exchanged keys. -/
def keyedForgery : ℝ := (Env.random Oracle.law).Pr (realKeys F₀ (network f slot A))
/-- What the exchange costs for each slot: a failure of decapsulation, IND-CCA of the KEM, and the PRF under one key. -/
def keyTerms : ℝ := let E := Env.random Oracle.law; let N := network f slot A
  σ.n * κ.failure + ∑ m, κ.kem.cca E (toCca F₀ N m) + oneKey E F₀ (toPrfOfSlots F₀ N) σ.n
/-- **A classical forger on the engine, on real messages and under exchanged keys** gives solvers for the KEM, the PRF, the hash
of digests, the engine's LWE problems, and MLWE and SelfTargetMSIS, or a key-only forger or key finder. It makes `k` calls of the
oracles, `M` steps and moves in the engine, at most `2^72` steps and at most `2^180` calls of the hash of commitments. -/
def KeyedSecure : Prop := ∀ (Q : Caps) (Z : Members) (C : Finset ℕ) (R n : ℕ) f (K₀ X : Type) [Fintype K₀] [Inhabited K₀]
  [AddCommGroup (Octets 32)] (κ : Capsule K₀) (σ : Slots) (F₀ : K₀ → Half κ σ X → Octets 32) (slot : (suite f).Handle → Option (Fin σ.n))
  (A : Keyed (joined Q Z C R n) (suite f) κ σ X (Forgery τ)) α k M, Z.Ok C → Q.names = 1 → IdealSigner.Range Q.signer α →
  (∀ h h', ∀ s ∈ slot h, ∀ s' ∈ slot h', min s (σ.back s) = min s' (σ.back s') → h = h') →
  (∀ w, (A w).Calls (· matches .inl (.step ..)) (2 ^ 72)) → (∀ w, (A w).Calls (· matches .inl (.ideal _ (.inr (.G ..)))) (2 ^ 180)) →
  (∀ w, (A w).Calls (Sum.elim (realMoves (τ := τ) (fun _ => true) false fun _ => false) fun _ => false) k) →
  (∀ w, (A w).Calls (Sum.elim (realMoves (τ := τ) (fun _ => false) true fun _ => true) fun _ => false) M) → k + 2790 * M ≤ 2 ^ 256 →
  let A' := alone (τ := τ) (Γ := suite f) F₀ A; let B := lower (simulator 2 A'); let D := reduction Q C (reduce Q n B)
  let bound (signer : ℝ) := total Q n B (signer + Q.extra k (5 * M)) + wireCost f A' + keyTerms f F₀ slot A
  keyedForgery f F₀ slot A ≤ bound (IdealSigner.bound Q.resharings Q.attempts α (IdealSigner.toLattices Q.signer D)) ∧
  keyedForgery f F₀ slot A ≤ bound (IdealSigner.bound Q.resharings Q.attempts α (IdealSigner.toForgery Q.signer D + hashed k (5 * M) / 2 ^ 512))
end MoulinUnaided.Joined
