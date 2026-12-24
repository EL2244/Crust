import Moulin.Proof.Lines.Chain.GateMain
import Moulin.Proof.Window.GateMain
open Common
set_option linter.unusedSectionVars false
variable [Moulin.Proof.Lines.Kit]
noncomputable section
set_option maxRecDepth 20000
namespace Moulin.Proof.Lines.Test
open Classical Finset Shared.Games
open Shared.Gauss (Chal)
open Moulin.Proof.Window Moulin.Proof.Renyi.Ad
open scoped ENNReal

variable (hth : digits = NumA.cv ∧ (th 11, th 12) = ((14379542418763 : ℕ), (2514429550063 : ℕ)))
  (hv : Kit.src.variance = 472433829120)
include hth hv

theorem gate_stock {r : Row} {s : Pair} {b : ℝ}
    (G : ∀ c, GateNum (par r c s) (cst b (99 / 100) (9 / 2 ^ 45))) (hB : ∀ c, KeyB (par r c s) (cst b (99 / 100) (9 / 2 ^ 45)))
    (hcb : ∀ c, gsup (par r c s) (cst b (99 / 100) (9 / 2 ^ 45)) * Real.exp (cst b (99 / 100) (9 / 2 ^ 45)).Smax ≤ 989 / 1000) (c : Chal) :
    Gate (cst b (99 / 100) (9 / 2 ^ 45)).ρ (b / (1 - 1 / (P : ℝ))) (9 * b) (84 / 5 * b) (369 / 500) (989 / 1000) (9 / 2 ^ 45)
      ((par r c s).acts (cst b (99 / 100) (9 / 2 ^ 45)) (.inl 0) (cs c s)) :=
  have h := lemG (G c) (hB c) (.inl 0) (shifted c s) ((PMF.mem_support_pure_iff _ _).2 rfl) trivial
  { h with c_le := fun _ y => (mul_le_mul_of_nonneg_right (gl_le_gsup (G c) y.1) (Real.exp_pos _).le).trans (hcb c) }

theorem tested_stock (hrow : ∀ cls : Class, cls.row = cls.stock) (L : Chain.Constants) (h64 : NumA.bS64 ≤ L.B0)
    (h128 : NumA.bS128 ≤ L.B0) (hD : (9409 : ℝ≥0∞) ≤ L.D) : Chain.Tested L := by
  intro cls s hs hp
  rw [hrow cls] at hp ⊢
  have kb (r : Row) {b : ℝ} (h : 4 * (49 * ((r.sc1 : ℝ) ^ 2 * r.cap0) + 2 * √(1250 * ((r.sc1 : ℝ) ^ 4 * r.cap1))) ≤
      b ^ 2 * 472433829120) : 4 * (49 * ((r.sc1 : ℝ) ^ 2 * r.cap0) + 2 * √(1250 * ((r.sc1 : ℝ) ^ 4 * r.cap1))) ≤
      b ^ 2 * Kit.src.variance := by rw [hv]; exact h
  have dd (g : ℕ) (hg : 2 * g * 196 ≤ 9408) : ENNReal.ofReal (2 * g * 196 / (1 - 1 / (P : ℝ))) ≤ L.D := by
    refine le_trans ?_ hD
    rw [show (9409 : ℝ≥0∞) = ENNReal.ofReal 9409 by simp]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [div_le_iff₀ pm_pos, show (P : ℝ) = 16476570255361 from by norm_cast]
    have : (2 * g * 196 : ℝ) ≤ 9408 := by exact_mod_cast hg
    nlinarith
  cases cls
  · have G := gate_stock hth hv (r := Class.c32.stock) (s := s) (b := NumA.bS64)
      (fun c => NumA.gateNumS64 (row hth hv _ c s _) (cell_ne _ (by decide) (by decide)))
      (fun c => keyB _ 4 (by decide) rfl hp c (kb _ bound32)) fun c =>
      cb_le (Th := 1341888974713) (ThM := 10705314658420) (row hth hv _ c s _) (by exact_mod_cast NumA.bThS64.1)
        (by exact_mod_cast NumA.bMS64.2) (by unfold NumA.bS64; exact NumA.bSS64.2) (by norm_num) (by norm_num)
        (by unfold NumA.CIDQ; norm_num)
    exact ⟨NumA.bS64, by unfold NumA.bS64; norm_num, h64, fair_of_gate _ s (by unfold NumA.bS64; norm_num) le_rfl (by norm_num) (.inl 0) G,
      flat_of _ s hs (by decide) (dd 20 (by norm_num))⟩
  · have G := gate_stock hth hv (r := Class.c128.stock) (s := s) (b := NumA.bS128)
      (fun c => NumA.gateNumS128 (row hth hv _ c s _) (cell_ne _ (by decide) (by decide)))
      (fun c => keyB _ 4 (by decide) rfl hp c (kb _ bound128)) fun c =>
      cb_le (Th := 1608560234020) (ThM := 10207528307714) (row hth hv _ c s _) (by exact_mod_cast NumA.bThS128.1)
        (by exact_mod_cast NumA.bMS128.2) (by unfold NumA.bS128; exact NumA.bSS128.2) (by norm_num) (by norm_num)
        (by unfold NumA.CIDQ; norm_num)
    exact ⟨NumA.bS128, by unfold NumA.bS128; norm_num, h128, fair_of_gate _ s (by unfold NumA.bS128; norm_num) le_rfl (by norm_num) (.inl 0) G,
      flat_of _ s hs (by decide) (dd 24 (by norm_num))⟩

end Moulin.Proof.Lines.Test
