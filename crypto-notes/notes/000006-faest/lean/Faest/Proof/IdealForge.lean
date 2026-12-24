import Faest.Proof.IdealForgeSuf
import Faest.Main
/-! `ForgeryIdeal` from the bounds for A2*, A3 and A4. -/
namespace Faest.Ideal.Forge
open Prog hiding pure bind
open Ctx

variable {C : Ctx}

theorem ok_withE (h : C.OK) (E : C.Ciph) : (C.withE E).OK :=
  let ⟨top, c⟩ := h.cs
  ⟨h.params, h.field, h.field3, ⟨h.tables.1, h.tables.2, h.tables.3, h.tables.4⟩, top, ⟨c.1, c.2, c.3, c.4, c.5, c.6⟩⟩

theorem icm_le {κ n} {f g h k : Cipher κ n → Rat} {c : Rat} (e : ∀ E, f E ≤ g E + h E + k E + c) :
    icm f ≤ icm g + icm h + icm k + c := by
  have := expect_mono (idealCipher κ n) e
  rwa [expect_add, expect_add, expect_add, expect_const] at this

theorem icm_mono {κ n} {f g : Cipher κ n → Rat} (e : ∀ E, f E ≤ g E) : icm f ≤ icm g := expect_mono _ e
theorem icm_zero {κ n} : icm (fun _ : Cipher κ n => 0) = 0 := expect_const _ 0

theorem icm_ite {κ n} (b : Bool) (f : Cipher κ n → Rat) :
    icm (fun E => if b then f E else 0) = if b then icm f else 0 := by
  cases b
  · exact expect_const _ 0
  · rfl

theorem forge (hC : C.OK) (h0 : C.admissible 0 = true) {Q qs t : Nat} {a i s : Rat}
    (hT : ∀ B : C.Adv C.OpenSig Bool, B.Calls (t + C.W) → B.Asks C.isTree qs → B.Asks C.isWideTree 0 →
      (C.icmProb B fun E => C.opened (C.treeRealE E) E) - (1 + 1 / 2 ^ 10) * C.icmProb B (C.opened C.treeIdeal) ≤ a)
    (hI : C.P.em = true → ∀ B : C.Adv C.O (BitVec 128 × C.Mu × List (Nat × C.Com)), B.Calls (C.work t (qs + 1)) →
      icm (fun E => (C.withE E).advInj (B.given E)) ≤ i)
    (hS : ∀ B, B.Calls (C.work t (3 * qs + 3)) → B.Asks C.isSprNew qs → C.sprIdeal B ≤ s)
    (det strong : Bool) {A : C.IForger} (hA : C.IBounded A Q qs t) :
    C.advIdeal det strong A ≤ a + (1 + 1 / 2 ^ 10) * (C.owIdeal det strong A + (if C.P.em then i else 0) +
      if strong then s + C.sufStatPart Q qs else C.statPart Q qs) := by
  have hP := hC.params
  have hF := adaptO_bounded hA det
  have hB (E) : (C.withE E).Bounded (atE E (adaptO det A)) (fun _ => Q) qs := by
    rw [atE_adaptO]
    exact adapt_bounded det fun pk => ⟨fun g => atMost_given ((hA pk).1 g) E, atMost_given (hA pk).2.1 E⟩
  have inj {B : C.Adv C.O (BitVec 128 × C.Mu × List (Nat × C.Com))} (h : B.Calls (C.work t (qs + 1))) :
      icm (fun E => if C.P.em then (C.withE E).advInj (B.given E) else 0) ≤ if C.P.em then i else 0 := by
    rw [icm_ite]; split
    · exact hI ‹_› B h
    · exact Rat.le_refl
  have η : (0 : Rat) ≤ 1 + 1 / 2 ^ 10 := by decide +kernel
  cases strong
  · have h1 := hT _ (treeO_calls hP hF true) (treeO_trees hP hF true) (treeO_narrow hP true h0)
    have h2 : C.advIdeal det false A ≤ C.icmProb (treeO true (adaptO det A)) fun E => C.opened (C.treeRealE E) E := by
      unfold advIdeal icmProb
      refine icm_mono fun E => ?_
      · rw [treeO_eq E (same_real E), treeGen_true, atE_adaptO]
        rw [ite_eq_right Bool.false_ne_true]
        exact Rat.le_trans (advEUFWire_le (C := C.withE E) det _) (real_le_tree (ok_withE hC E) _)
    have h3 : C.icmProb (treeO true (adaptO det A)) (C.opened C.treeIdeal) ≤ C.owIdeal det false A +
        icm (fun E => if C.P.em then (C.withE E).advInj ((injO (adaptO det A)).given E) else 0) + icm (fun _ : C.Ciph => 0)
        + C.statPart Q qs := by
      unfold icmProb owIdeal
      refine icm_le fun E => ?_
      rw [treeO_eq E (same_ideal E), treeGen_true, given_injO]
      have := ideal_le_capped (ok_withE hC E) (hB E)
      rw [show (C.withE E).restBound (atE E (adaptO det A)) (fun _ => Q) qs =
        (if C.P.em then (C.withE E).advInj ((C.withE E).injAdv (atE E (adaptO det A))) else 0) + (C.withE E).statPart Q qs by
          simp only [restBound, statPart, epsAmb]; split <;> grind] at this
      simp only [← atE_adaptO, Bool.false_eq_true, ite_false]
      rw [Rat.add_zero, Rat.add_assoc]; exact this
    rw [icm_zero] at h3
    have h4 := inj (injO_calls hP hF)
    have h5 := Rat.mul_le_mul_of_nonneg_left (show C.icmProb (treeO true (adaptO det A)) (C.opened C.treeIdeal) ≤
      C.owIdeal det false A + (if C.P.em then i else 0) + C.statPart Q qs by grind) η
    simp only [Bool.false_eq_true, ite_false]
    grind
  · have hG := guardO_bounded hF
    have h1 := hT _ (treeO_calls hP hG false) (treeO_trees hP hG false) (treeO_narrow hP false h0)
    have h2 : C.advIdeal det true A ≤ C.icmProb (treeO false (guardO (adaptO det A))) fun E => C.opened (C.treeRealE E) E := by
      unfold advIdeal icmProb
      refine icm_mono fun E => ?_
      · rw [treeO_eq E (same_real E), atE_guardO, treeGen_false, atE_adaptO]
        rw [ite_eq_left rfl]
        exact Rat.le_trans (advSUFWire_le (C := C.withE E) det _) (suf_real_le (ok_withE hC E) _)
    have h3 : C.icmProb (treeO false (guardO (adaptO det A))) (C.opened C.treeIdeal) ≤ C.owIdeal det true A +
        icm (fun E => if C.P.em then (C.withE E).advInj ((sufInjO (adaptO det A)).given E) else 0)
        + C.sprIdeal (sprO (adaptO det A)) + C.sufStatPart Q qs := by
      unfold icmProb owIdeal sprIdeal
      refine icm_le fun E => ?_
      rw [treeO_eq E (same_ideal E), atE_guardO, treeGen_false, given_sufInjO]
      have a1 := suf_ideal_le (ok_withE hC E) (hB E)
      have a2 := suf_ow_le_capped (C := C.withE E) hP (hB E)
      rw [← sprO_eq] at a1
      simp only [← atE_adaptO, ite_true]
      show _ ≤ (C.withE E).advOW _ + _ + (C.withE E).advSPR ((((sprO (adaptO det A)).given E).lift (C.sprAsk E)).bind
        fun r => .pure (hit' E r)) + (C.withE E).sufStatPart Q qs
      simp only [sufStatPart]
      split at a1 <;> grind
    have h4 := inj (sufInjO_calls hP hF)
    have h6 := hS _ (sprO_calls hP hF) (sprO_new hP hF)
    have h5 := Rat.mul_le_mul_of_nonneg_left (show C.icmProb (treeO false (guardO (adaptO det A))) (C.opened C.treeIdeal) ≤
      C.owIdeal det true A + (if C.P.em then i else 0) + (s + C.sufStatPart Q qs) by grind) η
    simp only [ite_true]
    grind

end Faest.Ideal.Forge

namespace Faest
theorem forgery_of (h1 : IdealTreeOpened) (h2 : IdealInj) (h3 : IdealSPR) : ForgeryIdeal :=
  fun s T b hT det strong _ _ qs t hA hq => Ideal.Forge.forge (faest_OK s T b hT) (admissible_zero s T b)
    (fun B c a w => (h1 s T b B _ qs c a w).2 hq t (Nat.le_refl _)) (fun e B c => (h2 s T b _).2 e B c)
    (fun B c a => (h3 s T b B _ qs c a).2 hq) det strong hA
end Faest
