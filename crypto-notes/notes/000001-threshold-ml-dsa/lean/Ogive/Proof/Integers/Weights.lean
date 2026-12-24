import Ogive.Proof.Integers.WeightsStart
import Ogive.Proof.Integers.Side
/-! # The weights of Round lie near the exact weights -/
noncomputable section
namespace Ogive.Ints
namespace Fx
variable {γ : Grid} {κ : ℝ} {A : ℕ}

theorem side_length (γ : Grid) (Tm g1 g2 w a cx : ℕ) : (γ.side Tm g1 g2 w a cx).length = γ.h := by simp [Grid.side]
/-- The centre lies s above point k0, and s reaches the step only in the long gap. -/
theorem cell (F : Sized γ κ) (hA : A < γ.N * γ.D + 1) : let k0 := γ.below A; let s := A - k0 * γ.D
    A = k0 * γ.D + s ∧ k0 < γ.N ∧ s < γ.D + 1 := by
  obtain ⟨h2, -, hN, eD, -⟩ := F.sizes
  have a : γ.below A * γ.D ≤ A := (Nat.mul_le_mul_right _ (min_le_left _ _)).trans (Nat.div_mul_le_self _ _)
  have b : γ.below A ≤ γ.N - 1 := min_le_right _ _
  refine ⟨by omega, by omega, ?_⟩
  have D0 : 0 < γ.D := by omega
  rcases le_total (A / γ.D) (γ.N - 1) with c | c
  · have := Nat.div_add_mod A γ.D
    have := Nat.mod_lt A D0
    rw [Grid.below, min_eq_left c, Nat.mul_comm]; omega
  · have : (γ.N - 1) * γ.D + γ.D = γ.N * γ.D := by rw [← Nat.succ_mul]; congr 1; omega
    rw [Grid.below, min_eq_right c]; omega
theorem point_eq (γ : Grid) {k o : ℤ} (h : o * γ.N ≤ k ∧ k < (o + 1) * γ.N) : γ.point k = k * γ.D + o := by
  have N0 : (0 : ℤ) < γ.N := by nlinarith [h.1, h.2]
  rw [Grid.point, (Int.ediv_eq_iff_of_pos N0).2 ⟨h.1, by linarith [h.2]⟩]
end Fx
open Fx

theorem weights : Weights := by
  intro γ κ F A hA
  obtain ⟨hs, k0N, sD⟩ := cell F hA
  obtain ⟨h2, -, hN, eD, -⟩ := F.sizes
  set k0 := γ.below A with hk0
  set s := A - k0 * γ.D with hs'
  set t : ℤ := 2 * s - γ.D with ht
  set cu := min (γ.N - 1 - k0) γ.h with hcu
  set cd := min (k0 + 1) γ.h with hcd
  set Y : ℤ := if cu < γ.h then γ.D - s + cu * γ.D else s + cd * γ.D with hY
  set P := γ.signed (γ.D * t) 5 4 5 with hP
  set w := mul γ.c0 (Exp (γ.scale (t.natAbs ^ 2) >>> 6) 4 4).2 with hw
  set T := γ.signed (2 * Y + 1) 0 0 3 with hT
  have W : γ.weights A = γ.side T.2 (mul γ.gam T.2) (mul (mul γ.gam γ.lam) T.1) (mul w P.2) (mul (mul γ.gam P.2) P.2) cd ++
    γ.side T.2 (mul γ.gam T.2) (mul (mul γ.gam γ.lam) T.1) (mul w P.1) (mul (mul γ.gam P.1) P.1) cu := rfl
  have tn : t.natAbs ≤ γ.D + 2 := by omega
  have ta : |(t : ℝ)| = t.natAbs := by rw [Nat.cast_natAbs, Int.cast_abs]
  have tr : (t : ℝ) = 2 * s - γ.D := by rw [ht]; push_cast; ring
  have tb := (square_le F (t := t) (by rw [ta]; exact_mod_cast tn)).2.1
  obtain ⟨p, m⟩ := signed_near F (X := γ.D * t) (r := 5) (s := 4) (n := 5) (k := 1) (b := 0.64) (y := κ * (γ.D * t) / 2)
    (by rw [Int.natAbs_mul, Int.natAbs_natCast]; exact (square_nat F tn).2) (by norm_num) (by simp [forms]) (by push_cast; ring)
    (by rw [abs_div, abs_two]; linarith)
  obtain ⟨w1, a1⟩ := start_near F tn ta tr m
  obtain ⟨w2, a2⟩ := start_near F (t := -t) (Y := γ.D - s) (m := P.1) tn (by rw [abs_neg, ta]) (by rw [tr]; ring)
    (Rel.congr p (by congr 1; ring))
  have sr : (s : ℝ) ≤ γ.D + 1 := by exact_mod_cast sD.le
  have s0 : (0 : ℝ) ≤ s := by positivity
  have cdh : cd ≤ γ.h := min_le_right _ _
  have cuh : cu ≤ γ.h := min_le_right _ _
  have cdD : (cd : ℤ) * γ.D ≤ γ.h * γ.D := by gcongr
  have cuD : (cu : ℤ) * γ.D ≤ γ.h * γ.D := by gcongr
  have cd0 : (0 : ℤ) ≤ cd * γ.D := by positivity
  have cu0 : (0 : ℤ) ≤ cu * γ.D := by positivity
  have gap {τ} := gap_near F (Y := Y) (τ := τ) (by rw [hY]; split_ifs <;> omega) (by rw [hY, add_mul]; split_ifs <;> omega)
  have down := side_near F (cx := cd) (Y := s) (by linarith) sr cdh rfl rfl rfl w1 a1 (gam_near F) (lam_near F) fun c =>
    gap (by rw [hY, if_neg (by omega)]; push_cast; ring)
  have up := side_near F (cx := cu) (Y := γ.D - s) (by linarith) (by linarith) cuh rfl rfl rfl w2 a2 (gam_near F) (lam_near F) fun c =>
    gap (by rw [hY, if_pos c]; push_cast; ring)
  have Ar : (A : ℝ) = k0 * γ.D + s := by exact_mod_cast hs
  refine ⟨by rw [W, List.length_append, side_length, side_length, two_mul], fun i hi => ?_⟩
  rw [W, weight, nth, ← hk0, List.getElem!_eq_getElem?_getD]
  split_ifs with c
  · rw [List.getElem?_append_left (by rwa [side_length]), ← List.getElem!_eq_getElem?_getD]
    convert down i c using 3
    split_ifs with d
    · rw [point_eq γ (o := -1) (by omega), Ar]; push_cast; ring
    · rw [point_eq γ (o := 0) (by omega), Ar]; push_cast; ring
  · obtain ⟨j, rfl⟩ : ∃ j, i = γ.h + j := ⟨i - γ.h, by omega⟩
    rw [List.getElem?_append_right (by rw [side_length]; omega), side_length, Nat.add_sub_cancel_left, ← List.getElem!_eq_getElem?_getD]
    convert up j (by omega) using 3
    split_ifs with d
    · rw [point_eq γ (o := 1) (by omega), Ar]; push_cast; ring
    · rw [point_eq γ (o := 0) (by omega), Ar]; push_cast; ring
end Ogive.Ints
