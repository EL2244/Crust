import MoulinHelped.Adaptive.Proof.PackedSolvePlan
import MoulinHelped.Adaptive.Proof.SolveCheck
/-! # The move of the check's own values in a packed batch -/
open Moulin MoulinMajority.Check
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.Packed.Solve
open Classical Finset Shared.Games Moulin.Proof
open MoulinHelped.Adaptive.Packed.Check MoulinHelped.Adaptive.Packed.Redraw

theorem checksKept : ChecksKept := by
  intro _ G t y u U hS hL far hU hU'
  have S := hS.check
  have k1 : 0 < (plan t).k1 := S.2.1.1
  have k2 : 1 < (plan t).k2 + 1 := S.2.2.1.1
  have tt := top_true (t := t)
  let y' : MoulinHelped.Adaptive.Course := ⟨⟨fun _ => none, 0⟩, [], [], 0, 0, 0, 0, y.r₂⟩
  have sp : Patch.spot (plan t) y' = spot t y := rfl
  have s : spot t y ≤ 2 * (plan t).k2 := by rcases Patch.spot_cases (plan t) y' with h | h <;> omega
  set u' : ℕ → Fp := fun n => if n < top t true ∨ mid t ≤ n ∧ n < (count t true).1 - 8 then (u n).1 else 0 with hu'
  let V : Dealt := fun b => if b then u' else 0
  have q {i : ℕ} (hi : i < 4 + 2 * (plan t).k1 + 2 * (plan t).k2) : ch t U true (8 * i) = checkMove t y u' i := by
    have one (c : Fin 8) : U true (top t true + 8 * i + c) = Check.coords (checkMove t y u' i) c := by
      rw [hU _ (by omega), withCheck]
      dsimp only
      rw [if_pos (by omega)]
      exact Patch.flatten_at _ _ i c
    simp only [ch, one]
    exact Check.coords.symm_apply_apply _
  have z (n : ℕ) (hn : n + 8 ≤ 32 + 16 * (plan t).k1 + 16 * (plan t).k2) : ch t V true n = 0 := by
    have one (c : Fin 8) : V true (top t true + n + c) = 0 := if_neg (by omega)
    simp only [ch, one]
    exact ofCoords.map_zero
  have ag : Redraw.Ahead t true V U := fun e he => by
    have := Redraw.stop_eq (t := t)
    by_cases lt : e < top t true ∨ mid t ≤ e ∧ e < (count t true).1 - 8
    · rw [hU e (by omega), withCheck]
      simp only [V, u', if_true, if_pos lt]
      exact if_neg (by omega)
    · exact (hU' e (by omega)).trans (if_neg lt).symm
  have cb : c₁' t y U = c₁' t y V := c₁'_congr hL ag
  have hw := Check.w0_ne (t := t) (y := y) S.2.2.1 far
  have x0 : x₀' t U = -(lastThree t y V 0 - lastThree t y 0 0) / Chg.w0 (plan t) y.r₂ := by
    have e := q (i := 2 * (plan t).k1 + 2) (by omega)
    rw [show 8 * (2 * (plan t).k1 + 2) = 16 * (plan t).k1 + 16 by ring, checkMove, if_pos rfl] at e
    exact e
  have y0 : y₀' t U = -(lastThree t y V 1 - lastThree t y 0 1) / Chg.w0 (plan t) y.r₂ := by
    have e := q (i := 2 * (plan t).k1 + 3) (by omega)
    rw [show 8 * (2 * (plan t).k1 + 3) = 16 * (plan t).k1 + 24 by ring, checkMove, if_neg (by omega), if_pos rfl] at e
    exact e
  have m2 (m : ℕ) (hm : m < 2 * (plan t).second.len - 2) : mask2 t U m = mask2 t V m := by
    have hm' : m < 2 * (plan t).k1 - 2 := hm
    have e := q (i := m + 4) (by omega)
    rw [show 8 * (m + 4) = 32 + 8 * m by ring, checkMove, if_neg (by omega), if_neg (by omega), if_neg (by omega)] at e
    exact e.trans (z _ (by omega)).symm
  have m4 (m : ℕ) (hm : m < 2 * (plan t).k2) : mask4 t U m = mask4 t V m + if m = Patch.spot (plan t) y' - 1 then
      -(lastThree t y V 2 - lastThree t y 0 2) / weightAt (range (2 * (plan t).k2 + 1)) (Nat.cast : ℕ → Fp) (spot t y) y.r₂ else 0 := by
    have e := q (i := 2 * (plan t).k1 + 4 + m) (by omega)
    rw [show 8 * (2 * (plan t).k1 + 4 + m) = 16 * (plan t).k1 + 32 + 8 * m by ring, checkMove, if_neg (by omega), if_neg (by omega)] at e
    rw [show mask4 t V m = 0 from z _ (by omega), zero_add]
    exact e.trans (if_congr (by omega) rfl rfl)
  have z3 : (c₃' t y U).z = (c₃' t y V).z := by
    show ((plan t).second.folded (c₁' t y U) (mask2 t U) y.τ₂ y.r₁).z = ((plan t).second.folded (c₁' t y V) (mask2 t V) y.τ₂ y.r₁).z
    rw [cb, Aff.folded_masks (plan t).second S.2.1.1 _ m2]
  have h0 : lastThree t y U 0 = lastThree t y 0 0 := by
    have e : lastThree t y V 0 = _ := c₅'_x t y V
    rw [show x₀' t V = 0 from z _ (by omega), mul_zero, zero_add] at e
    rw [show lastThree t y U 0 = _ from c₅'_x t y U, x0, cb, ← e, mul_div_cancel₀ _ hw]; ring
  have h1 : lastThree t y U 1 = lastThree t y 0 1 := by
    have e : lastThree t y V 1 = _ := c₅'_y t y V
    rw [show y₀' t V = 0 from z _ (by omega), mul_zero, zero_add] at e
    rw [show lastThree t y U 1 = _ from c₅'_y t y U, y0, cb, ← e, mul_div_cancel₀ _ hw]; ring
  have h2 : lastThree t y U 2 = lastThree t y 0 2 := by
    have e := Patch.last_move (y := y') S.2.2.1 z3 m4 y.τ₄
    have ne : weightAt (range (2 * (plan t).k2 + 1)) (Nat.cast : ℕ → Fp) (spot t y) y.r₂ ≠ 0 := Patch.spot_ne (y := y') S.2.2.1 far
    rw [sp, mul_div_cancel₀ _ ne] at e
    exact (show lastThree t y U 2 = lastThree t y V 2 + -(lastThree t y V 2 - lastThree t y 0 2) from e).trans (by ring)
  funext i
  fin_cases i
  exacts [h0, h1, h2]
end MoulinHelped.Adaptive.Packed.Solve
