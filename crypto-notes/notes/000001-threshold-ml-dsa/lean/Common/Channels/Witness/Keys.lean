import Common.Channels.Proof.KeysOrigin
import Common.Channels.Statement.Prf
/-! # Witnesses for the exchange of keys -/
noncomputable section
namespace Common.Channels.Witness
open Classical Function
variable {O K Y X : Type} {RO : O → Type} {κ : Capsule K} {σ : Slots} [AddCommGroup Y]

/-- If the network delivers both ciphertexts and all slots decapsulate rightly, the two parties derive one key. -/
theorem keys_agree (F : K → Half κ σ X → Y) (ct : Fin σ.n → κ.CT) (ss : Fin σ.n → K) (dk : Fin σ.U → κ.DK)
    (ok : ∀ s, κ.decaps (dk (σ.host s)) (ct s) = ss s) (s : Fin σ.n) :
    let real := exchange (RO := RO) ct call (fun s x => pure (F (ss s) x)) fun j c _ x => pure (F (κ.decaps (dk j) c) x)
    real (.inr (.derive s (ct (σ.back s)))) = real (.inr (.derive (σ.back s) (ct s))) := by
  simp only [exchange, σ.back_back, ok, context_back, pure_bind, add_comm]
/-- A ciphertext that the network replaced gives the receiver an origin that its peer never reaches. -/
theorem split_origin (ct : Fin σ.n → κ.CT) (s : Fin σ.n) {c : κ.CT} (h : c ≠ ct (σ.back s)) (c' : κ.CT) :
    context ct (σ.back s) c' ≠ context ct s c := fun e =>
  (same_context (.inr rfl) e).elim (fun x => σ.back_ne s x.1) fun x => h x.2.2
/-- A program that calls one handle twice uses one key. -/
theorem one_handle : Handles (O := Empty) (RO := fun _ => Unit) (H := ℕ) (X := ℕ) (Y := Bool) 1
    (.ask (.inr (5, 0)) fun a => .ask (.inr (5, 1)) fun b => .ret (a = b)) ∅ := by
  simp [Handles]
/-- With finitely many handles, such as the slots, their number is a bound. -/
theorem finite_handles {H Z : Type} [Fintype H] (D : Prog (O ⊕ H × Z) (Two RO fun _ => Y) Prop) (s : Finset H) :
    Handles (Fintype.card H) D s := by
  induction D generalizing s with
  | ret _ => trivial
  | draw _ _ ih => exact fun b => ih b s
  | ask x _ ih =>
    rcases x with y | y
    exacts [fun r => ih r s, ⟨Finset.card_le_univ _, fun r => ih r _⟩]
end Common.Channels.Witness
