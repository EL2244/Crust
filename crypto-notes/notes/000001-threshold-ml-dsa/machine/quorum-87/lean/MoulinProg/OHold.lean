import MoulinProg.OKeyBase
import MoulinProg.SBase
/-! The place of the own symbols. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Num Threshold.JCode Threshold.Code Classical
open MM.Share (sym groups)
open Threshold.Pf (Res Coefs Hats IsA IsC IsC8 Tern)
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable (O : Oracle)

theorem hold_facts {R : Par} {i : Place} {ep es mx : Nat} {hd px sx : Vec} (c : Hdr R i ep es mx hd px sx) :
    (rd hd 1 % 2 = 0 ↔ R.kind = .batch) ∧ (R.kind ≠ .batch → holdAt hd = 0 ∧ holdLen hd = 8192 ∧ word hd 280 = kitAt R) ∧
    (R.kind = .batch → holdLen hd = 110592 ∧ holdAt hd + 110592 = word hd 280 ∧ holdAt hd = extAt R + 8 * nExt R.K R.S.length ∧
      kitAt R = 38912 + 51264 * R.K ∧ extAt R = kitAt R + 1968 * R.T ∧ R.K ≤ 32 ∧ R.K % 4 = 0 ∧ R.T = 80) := by
  have h1 := c.par.1
  have e := c.eng.1
  refine ⟨?_, fun k => ?_, fun k => ?_⟩
  · rw [h1]; unfold kindOf
    cases R.kind
    · simp
    · simp only [iff_true]; split <;> rfl
    · simp
  · have : rd hd 1 % 2 ≠ 0 := by
      rw [h1]; unfold kindOf
      cases g : R.kind
      · dsimp only; decide
      · exact absurd g k
      · dsimp only; decide
    exact ⟨if_neg this, if_neg this, by rw [e, outEnd, if_neg k]⟩
  · have : rd hd 1 % 2 = 0 := by rw [h1]; unfold kindOf; rw [k]; dsimp only; split <;> rfl
    have hK := (c.ok.K_ok k).1
    rw [outEnd, if_pos k] at e
    refine ⟨if_pos this, ?_, ?_, ?_, rfl, by omega, by omega, rfl⟩
    · rw [holdAt, if_pos this]; omega
    · rw [holdAt, if_pos this]; omega
    · simp only [kitAt, outP, outQ, k]; omega
theorem hold_spec {R : Par} {i : Place} {ep es mx : Nat} {hd px sx : Vec} (c : Hdr R i ep es mx hd px sx) :
    j_hold.Does O [] [hd] fun r _ => r = holdAt hd := by
  have s := c.size
  have b := c.bnd
  have F := hold_facts c
  have e := c.eng
  have w : Num.le (slice hd 280 8).toList 0 8 = word hd 280 := le_slice_zero (Nat.le_refl _)
  vc_start
  vc_step 1
  vc_split
  · have k : rd hd 1 % 2 = 0 := by omega
    have g := (F.2.2 (F.1.1 k)).2.1
    vc
    omega
  · vc
    rw [holdAt, if_neg (by omega)]
/-- The outputs read no byte from the place of the own symbols on. -/
theorem OutAt.hold {R : Par} {i : Place} {ep es mx : Nat} {hd px sx sx' : Vec} {z : Sec} (h : OutAt R z sx) (c : Hdr R i ep es mx hd px sx)
    (s : sx'.size = sx.size) (e : ∀ n, 8192 ≤ n → n < word hd 280 → n < holdAt hd ∨ holdAt hd + holdLen hd ≤ n → rd sx' n = rd sx n) :
    OutAt R z sx' := by
  obtain ⟨-, f1, f2⟩ := hold_facts c
  unfold OutAt at h ⊢
  by_cases k : R.kind = .batch
  · rw [if_pos k] at h ⊢
    obtain ⟨a1, a2, a3, a4, a5, a6, -⟩ := f2 k
    obtain ⟨h1, h2, h3, h4, h5⟩ := h
    have eP : outP R = 3840 + 4488 * R.K := by rw [outP, k]
    have eQ : outQ R = 3840 * R.K := by rw [outQ, k]
    have g : ∀ n, 8192 ≤ n → n < holdAt hd → rd sx' n = rd sx n := fun n x y => e n x (by omega) (.inl y)
    exact ⟨(w8_iff.1 h1).keep s fun n x y => g n x (by omega), fun a ha => (w8_iff.1 (h2 a ha)).keep s fun n x y => g n (by omega) (by omega),
      (w4_iff.1 h3).keep s fun n x y => g n (by omega) (by omega), fun t ht => (w8_iff.1 (h4 t ht)).keep s fun n x y => g n (by omega) (by omega),
      (w8_iff.1 h5).keep s fun n x y => g n (by omega) (by omega)⟩
  · rw [if_neg k] at h ⊢
    obtain ⟨a1, a2, a3⟩ := f1 k
    unfold kitAt at a3
    exact ⟨(w8_iff.1 h.1).keep s fun n x y => e n x (by omega) (by omega), (w4_iff.1 h.2).keep s fun n x y => e n (by omega) (by omega) (by omega)⟩
end Threshold.JPf
