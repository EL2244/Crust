import LowerBounds.Reject.Rests.Statement
import LowerBounds.Reject.Masked.Rows.Proof.Pick
/-! # Many challenges for one nonce -/
namespace LowerBounds.Reject.Rests
open Finset
open LowerBounds.Reject.Masked LowerBounds.Reject.Masked.Counts LowerBounds.Reject.Masked.Rows

theorem pickSixty_of (h : Sixty) : PickSixty := by
  intro M I D _ a ψ ρ₁ ρ₂ P v ha h1 h2 hh hP
  rcases Nat.eq_zero_or_pos I with rfl | hI
  · obtain ⟨S, hS⟩ : ∃ S : Finset (Fin 25), #S = 17 := (exists_subset_card_eq (s := univ) (by simp)).imp fun _ h => h.2
    exact ⟨⟨S, hS⟩, by simp⟩
  have key : ∀ S, ∃ Q : Model 17 11 256 M (D × Fin I), (Signs a ψ ρ₁ ρ₂ S Q ∧ Held ψ S (v S) ∧ factor (v S) ≤ 2 ^ 40 ∧
      Reads Q (v S) .latent) ∧ I * Q.pass = ∑ i, (P S i).pass := fun S => by
    obtain ⟨⟨⟨P₀, h0, e1, e2, e3⟩, h4, h5⟩, hv, hF, hr⟩ := hP S
    obtain ⟨Q, q1, q2, q3, q4, q5, q6, -, q7⟩ := pick_holds 17 11 256 M I D _ P₀ (P S) _ ψ 49 _ hI h4 h0 h5
    refine ⟨Q, ⟨⟨q1, q4.trans e1, q2.trans e2, fun r => by rw [q3, e3], q5⟩, hv, hF, by decide, fun ⟨d, i⟩ => ?_,
      fun ⟨d, i⟩ E y y' hy => ?_⟩, q6⟩
    · rw [(q7 d i).1]; exact (hr i).2.1 d
    · rw [(q7 d i).2]
      exact (hr i).2.2 d E y y' fun h j => by simpa only [pair, q2, (h0 i).2.1] using hy h j
  choose Q hQ he using key
  obtain ⟨S, hS⟩ := h M _ a ψ ρ₁ ρ₂ Q v (fun _ => .latent) ha h1 h2 hh hQ
  exact ⟨S, by rw [← he, div_eq_mul_inv, ← one_div]; exact mul_le_mul_right hS _⟩

end LowerBounds.Reject.Rests
