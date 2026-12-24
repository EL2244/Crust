import MoulinUnaided.Carries.Proof.Honest.CtlCore
import MoulinUnaided.Proof.EngineWitness.CtlEasyCore
open Moulin.Engine
noncomputable section
namespace MoulinUnaided.Engine.Witness.Ctl
open Classical Finset
open scoped ENNReal
attribute [local irreducible] Z co poly strand
namespace Easy

theorem easy_testsC (hO : OwnRC) (cl ck : Bool) {D : Scene four} {τ : Tape four} {c : Coin3}
    (h : LastC D 0 τ c (easyRing cl ck D (challenge c))) (hck : ck → cl ∧ D.s.cb = 0 ∧ D.s.cm = 1) :
    D.E1 ∧ (∀ r, D.Ω r = τ.os r + τ.w (.lk r) + (0 : Fin 1 → O) r) ∧ D.E6 (τ.pr D + 0) ∧
    (ck = false → D.Binds D.t.old D.T (challenge c) D.V (D.answer (challenge c))) ∧
    (cl = ck → ∀ e, D.err (challenge c) D.V (D.answer (challenge c)) (.cl e) = 0) ∧
    ∀ r, size (D.answer (challenge c) (.lk r)) ≤ 27 * 2 ^ 45 * D.T ∧
      size (D.err (challenge c) D.V (D.answer (challenge c)) (.ko r)) ≤ 27 * 2 ^ 45 * D.T := by
  set γ := challenge c
  let x : O := if ck then ckMove D γ else 0
  have plain {l : Relation four} (hl : ∀ e, l ≠ .cl e) (hp : D.plain (onCk x) l = 0) :
      slip D γ (easyRing cl ck D γ) (onCk x) l = 0 := by
    cases l with
    | cl e => exact absurd rfl (hl e)
    | _ => exact (congrArg (0 + γ * 0 - ·) hp).trans (by ring)
  have hcb (g) : D.plain (onCk x) (.cb g) = 0 := by
    show low (D.s.cb * x) g + Θ • (0 : O) = 0
    cases ck
    · rw [show x = 0 from rfl, mul_zero, low_nil, smul_zero, add_zero]
    · rw [(hck rfl).2.1, zero_mul, low_nil, smul_zero, add_zero]
  have hlow (g : Fin 42) : low (D.s.cm * x) g = if ck ∧ 6 ≤ g.val then -(γ * (lp D (g - 6) : O)) else 0 := by
    cases ck
    · rw [show x = 0 from rfl, mul_zero, low_nil, if_neg (by simp)]
    · rw [(hck rfl).2.2, one_mul]; exact (strand_ckMove D (In_gamma c) g.2).trans (by simp [γ])
  have calm : Calmly D γ (easyRing cl ck D γ) (onCk x) :=
    ⟨fun _ _ => ⟨rfl, rfl⟩, rfl, ⟨rfl, rfl, fun _ => rfl⟩, fun g => plain nofun (plain_ub D x g), fun g => plain nofun (hcb g)⟩
  obtain ⟨ans, ko⟩ := h.answer hO calm fun r => ⟨(size_eq_zero.2 rfl).trans_le (Nat.zero_le _), 0,
    (size_eq_zero.2 rfl).trans_le (Nat.zero_le _), (plain (l := .ko r) nofun (plain_ko D x r)).symm ▸ Cong.refl _ _⟩
  obtain ⟨t14, hΩ⟩ := h.t14 hO fun _ => rfl
  refine ⟨t14, fun r => (hΩ r).trans (add_zero _).symm, h.t19 hO fun e he => ?_, fun hc => ?_, fun hc =>
    h.claims hO ans fun e => ?_, ko⟩
  · show co (if cl then (lp D e : O) else 0) 0 ≡ _ [ZMOD _]
    simp only [lp_bridge D he, Nat.cast_zero, ite_self, co_zero, Half.nth_nil, Pi.zero_apply, mul_zero,
      Finset.sum_const_zero]; rfl
  · subst hc
    refine h.binds hO calm ans rfl (fun i e => plain nofun (plain_ua D x i e)) (plain nofun ?_)
    exact mul_zero _
  · rw [slip_claim cl ck D γ x (fun g => by rw [hlow, if_neg]; simp) e, hlow]
    subst hc
    cases cl
    · simp only [Bool.false_eq_true, if_false, false_and, mul_zero, add_zero]; exact Cong.refl _ _
    · rw [if_pos rfl, if_pos ⟨rfl, by simp⟩, show (e.natAdd 6).val - 6 = e.val by simp, add_neg_cancel]
      exact Cong.refl _ _
end Easy
end MoulinUnaided.Engine.Witness.Ctl
