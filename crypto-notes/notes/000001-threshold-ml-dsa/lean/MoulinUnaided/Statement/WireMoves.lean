import MoulinUnaided.Statement.WireKeys
/-! # The forger on ideal keys makes no more moves than the forger on exchanged keys

The counts of oracle calls pass unchanged because the KEM and `F₀` call no oracle here, while ML-KEM calls SHAKE128 and SHAKE256. Calls to the exchange
are not counted: the forger on ideal keys draws all key pairs and encapsulations and pays a decapsulation for each half, so these counts do not bound work. -/
noncomputable section
namespace MoulinUnaided
open Classical Common Common.Threshold Common.Channels Moulin

/-- **No more moves** of any kind. -/
def ExchangedMoves : Prop := ∀ f Q (K₀ X : Type) [Fintype K₀] [Inhabited K₀] [AddCommGroup (Octets 32)] (κ : Capsule K₀) (σ : Slots)
  (F₀ : K₀ → Half κ σ X → Octets 32) (A : Keyed (protocol Q) (suite f) κ σ X (Forgery τ)) (o : Move (Real (protocol Q) (suite f)) → Bool) m,
  (∀ w, (A w).Calls (Sum.elim o fun _ => false) m) → ∀ w, (alone (τ := τ) (Γ := suite f) F₀ A w).Calls o m
/-- **So the bounds of `WireSecure` hold under exchanged keys**, with the terms of the exchange. The term for streams is the PRF under many keys. -/
def ExchangedSecure : Prop := ∀ f Q C (K₀ X : Type) [Fintype K₀] [Inhabited K₀] [AddCommGroup (Octets 32)] (κ : Capsule K₀) (σ : Slots)
  (F₀ : K₀ → Half κ σ X → Octets 32) (slot : (suite f).Handle → Option (Fin σ.n)) (A : Keyed (protocol Q) (suite f) κ σ X (Forgery τ)) α n M,
  (∀ h h', ∀ s ∈ slot h, ∀ s' ∈ slot h', min s (σ.back s) = min s' (σ.back s') → h = h') → Q.names = 1 → IdealSigner.Range Q.signer α →
  (∀ w, (A w).Calls (Sum.elim (· matches .step ..) fun _ => false) (2 ^ 72)) →
  (∀ w, (A w).Calls (Sum.elim (· matches .ideal _ (.inr (.G ..))) fun _ => false) (2 ^ 180)) →
  (∀ w, (A w).Calls (Sum.elim (realMoves (τ := τ) (fun _ => true) false fun _ => false) fun _ => false) n) →
  (∀ w, (A w).Calls (Sum.elim (realMoves (τ := τ) (fun _ => false) true fun _ => true) fun _ => false) M) → n + 2790 * M ≤ 2 ^ 256 →
  let A' := alone (τ := τ) (Γ := suite f) F₀ A; let B := reduction Q C (simulator 2 A')
  let extra := Q.extra n (5 * M) + wireCost f Q C A' + keyTerms f Q C F₀ slot A
  keyedForgery f Q C F₀ slot A ≤ IdealSigner.bound Q.resharings Q.attempts α (IdealSigner.toLattices Q.signer B) + extra ∧
  keyedForgery f Q C F₀ slot A ≤ IdealSigner.bound Q.resharings Q.attempts α (IdealSigner.toForgery Q.signer B + hashed n (5 * M) / 2 ^ 512) + extra
end MoulinUnaided
