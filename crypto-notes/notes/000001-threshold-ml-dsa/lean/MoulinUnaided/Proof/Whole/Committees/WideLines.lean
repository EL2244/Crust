import Quantum.Proof.WalkChainRuleCut
import Moulin.Proof.Signer.Engine.WholeCredit
import MoulinUnaided.Whole.Pairwise.Prf
open Common Common.Hop
noncomputable section
namespace MoulinUnaided.Whole.DigestLayer.Lines.Ends.Rows
open Classical Finset MoulinUnaided.Whole.Pairwise
open Common (ofCoins Two)
open Common.Law (Calls Spends)
open Common (Game Layer Nothing)
open Shared.Gauss.Top (Credit)
variable {It Pad Share Long P σ₀ Q α β κ T : Type} {R : Q → Type} [Fintype Pad] [Nonempty Pad] [Fintype Share]
  [Nonempty Share] [Fintype Long] [Nonempty Long]
  {m w e : ℕ}

theorem serve_sends {I : Type} {Γ : Game I R α} {o d Inv φ} (st : Credit Γ o d Inv φ w e) {p : Prog Q R β} {b N s}
    (u : Calls o p 0) (v : Calls (!o ·) p b) (hs : Inv s) (l : b * w ≤ N) :
    Law.Spends d (p.serve Γ.host s) N fun r _ => Inv r.2 ∧ φ r.2 ≤ φ s + b * e := by
  induction p generalizing b N s with
  | ret y => exact ⟨hs, Nat.le_add_right _ _⟩
  | draw q g ih => exact fun y hy => ih y (u y hy) (v y hy) hs l
  | ask x g ih =>
    refine Law.spends_bind.2 ?_
    have u1 := u.1; have u2 := u.2; have v1 := v.1; have v2 := v.2
    cases hx : o x
    · simp only [hx, Bool.not_false, Bool.toNat_true, Bool.toNat_false, Nat.sub_zero] at u1 u2 v1 v2
      obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' v1
      rw [Nat.add_mul] at l
      exact Made.spends_up (st.host x s (by simp [hx]) hs) (by omega) fun r m hr lm => (ih r.1 (u2 r.1) (v2 r.1) hr.1
        (by rw [Nat.add_sub_cancel]; omega)).imp fun _ _ h => ⟨h.1, by
          have := h.2; have := hr.2; rw [Nat.add_sub_cancel] at *; rw [Nat.add_mul]; omega⟩
    · simp [hx] at u1
theorem calls_any {Q' : Type} {R' : Q' → Type} {d : Q' → Bool} {f : β → Prog Q' R' Bool} {c : β → ℕ}
    (h : ∀ x, Calls d (f x) (c x)) (l : List β) : Calls d (l.anyM f) (l.map c).sum := by
  induction l with
  | nil => trivial
  | cons x l ih =>
    refine calls_le (h x) (fun b => ?_) (m := (l.map c).sum) (by simp)
    cases b
    exacts [ih, trivial]
end MoulinUnaided.Whole.DigestLayer.Lines.Ends.Rows
