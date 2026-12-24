import MoulinMajority.Live.Hints.Proof.CrossingTable
/-! # The chance of a crossing lies under a line in L² -/
noncomputable section
namespace MoulinMajority.Live.Hints.Cross
open Common Finset Classical Real
open scoped ENNReal
variable {P D : ℕ} {L : ℝ}
attribute [local irreducible] at' field win top lineA lineB cuts tail tau

def line (a : ℕ) (L : ℝ) : ℝ := lineA.getD a 0 / 2 ^ 40 + lineB.getD a 0 / 2 ^ 72 * L ^ 2
theorem fits_le {n a j x : ℕ} (h : fits n (lineA.getD a 0) (lineB.getD a 0) j x = true) (hj : 1023 / 16 * (j : ℝ) ≤ |L|) :
    unit * x ≤ n * line a L := by
  rw [fits, Nat.ble_eq, ← Nat.cast_le (α := ℝ)] at h
  have sq : (1023 / 16 * (j : ℝ)) ^ 2 ≤ L ^ 2 := by rw [← sq_abs L]; exact pow_le_pow_left₀ (by positivity) hj 2
  rw [line, unit]
  generalize lineA.getD a 0 = A at h ⊢
  generalize lineB.getD a 0 = B at h ⊢
  have := mul_le_mul_of_nonneg_left sq (mul_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n) (Nat.cast_nonneg B : (0 : ℝ) ≤ B))
  push_cast at h
  nlinarith
theorem θ_ge : 1023 / 2 ≤ θ := by norm_num [θ, q]
/-- The bound on the tail at the distance r from a boundary, moved by x. -/
def near (P : ℕ) (r x : ℝ) : ℝ := tail P (θ * r - 259 + x)
theorem near_le (H : Table P) {r k : ℕ} {x : ℝ} (h : 1023 / 16 * ((k : ℝ) - 2072 - 8 * r) ≤ x) : near P r x ≤ unit * tau P k :=
  tail_le H (by nlinarith [mul_le_mul_of_nonneg_right θ_ge (Nat.cast_nonneg r : (0 : ℝ) ≤ r)])
theorem far_le (H : Table P) {r x : ℝ} (hr : 903 ≤ r) (hx : -193012 ≤ x) : near P r x ≤ unit * field P 3440 := by
  have := tail_le (d := θ * r - 259 + x) (k := 3440) H (by push_cast; nlinarith [mul_le_mul_of_nonneg_right θ_ge (by linarith : (0 : ℝ) ≤ r)])
  rwa [tau, if_neg (lt_irrefl _)] at this
theorem near_top (r x : ℝ) : near P r x ≤ unit * top := (tail_le_one _).trans one_le_top
theorem near_abs (r L : ℝ) : near P r L + near P r (-L) = near P r |L| + near P r (-|L|) := by
  rcases abs_cases L with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e]
  rw [neg_neg, add_comm]
theorem exists_step (hL : |L| ≤ 193012) : ∃ j : ℕ, j < 3040 ∧ 1023 / 16 * (j : ℝ) ≤ |L| ∧ |L| ≤ 1023 / 16 * (j + 1 : ℝ) := by
  have a := Nat.floor_le (show 0 ≤ |L| * 16 / 1023 by positivity)
  have b := Nat.lt_floor_add_one (|L| * 16 / 1023)
  exact ⟨⌊|L| * 16 / 1023⌋₊, by exact_mod_cast (by linarith : ((⌊|L| * 16 / 1023⌋₊ : ℕ) : ℝ) < 3040), by linarith, by linarith⟩
section
variable (H : Table P) (hL : |L| ≤ 193012)
include H hL
theorem class_zero (h : one P (field P 3440) 0 = true) : near P 0 L + near P 1024 (-L) ≤ line 0 L := by
  simp only [one, force_eq, Bool.and_eq_true, Nat.ble_eq, if_true] at h
  obtain ⟨j, -, j1, j2⟩ := exists_step hL
  have far := far_le H (r := 1024) (x := -L) (by norm_num) (by linarith [le_abs_self L])
  rcases lt_or_ge j (32 * cuts.getD 0 0) with c | c
  · obtain ⟨room, fit⟩ := cells_sound h.1.2 c
    have a := near_le H (r := 0) (k := 2072 + 8 * 0 - (j + 1)) (x := L) (by
      rw [Nat.cast_sub room]; push_cast; linarith [neg_abs_le L])
    have b := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ).2 (tau_le H (k := 2072 + 8 * 0 - (j + 1)) (by omega))) unit_pos.le
    have := fits_le fit j1
    push_cast at this a b ⊢; linarith
  · have := fits_le (L := L) h.2 (le_trans (by gcongr) j1)
    have a := near_top (P := P) 0 L
    push_cast at this ⊢; linarith
theorem class_near {a : ℕ} (a0 : a ≠ 0) (a1 : a < 122) (h : one P (field P 3440) a = true) :
    near P a L + near P (1024 - a) (-L) + (near P (1024 - a) L + near P a (-L)) ≤ 2 * line a L := by
  simp only [one, force_eq, Bool.and_eq_true, Nat.ble_eq, if_neg a0] at h
  obtain ⟨j, -, j1, j2⟩ := exists_step hL
  have ar : (a : ℝ) ≤ 121 := by exact_mod_cast Nat.lt_succ_iff.1 a1
  have f1 := far_le H (r := 1024 - a) (x := -L) (by linarith) (by linarith [le_abs_self L])
  have f2 := far_le H (r := 1024 - a) (x := L) (by linarith) (by linarith [neg_abs_le L])
  have e := near_abs (P := P) a L
  have up (i : ℕ) (hi : i ≤ j) (lt : 2072 + 8 * a + i < 4400) : near P a |L| ≤ unit * field P (2072 + 8 * a + i) :=
    (near_le H (k := 2072 + 8 * a + i) (by
      have : (i : ℝ) ≤ j := by exact_mod_cast hi
      push_cast; linarith)).trans (mul_le_mul_of_nonneg_left (Nat.cast_le.2 (tau_le H lt)) unit_pos.le)
  rcases lt_or_ge j (32 * cuts.getD a 0) with c | c
  · obtain ⟨room, fit⟩ := cells_sound h.1.2 c
    have u := up j le_rfl (by omega)
    have v := (near_le H (r := a) (k := 2072 + 8 * a - (j + 1)) (x := -|L|) (by rw [Nat.cast_sub room]; push_cast; linarith)).trans
      (mul_le_mul_of_nonneg_left (Nat.cast_le.2 (tau_le H (by omega))) unit_pos.le)
    have := fits_le fit j1
    push_cast at this ⊢; linarith
  · have := fits_le (L := L) h.2 (le_trans (by gcongr) j1)
    have u := up _ c (by omega)
    have v := near_top (P := P) a (-|L|)
    push_cast at this ⊢; linarith
omit H hL in
theorem sum_tau (step : ∀ k < 3440, field P k + field D (k + 8) ≤ field D k) (zero : ∀ k, 3440 ≤ k → field D k = 0) :
    ∀ m k, ∑ r ∈ range m, tau P (k + 8 * r) ≤ field D k + m * field P 3440
  | 0, _ => Nat.zero_le _
  | m + 1, k => by
    have ih := sum_tau step zero m (k + 8)
    rw [sum_range_succ', Nat.add_mul m 1, one_mul]
    simp only [show ∀ r, k + 8 * (r + 1) = k + 8 + 8 * r from fun r => by ring, Nat.mul_zero, Nat.add_zero]
    unfold tau at ih ⊢
    split_ifs with c
    · have := step k c; omega
    · rw [zero _ (by omega : 3440 ≤ k + 8)] at ih; omega
theorem class_far (step : ∀ k < 3440, field P k + field D (k + 8) ≤ field D k) (zero : ∀ k, 3440 ≤ k → field D k = 0)
    (h : cells D 3048 95 (fun j u v => fits 781 (lineA.getD 122 0) (lineB.getD 122 0) j (u + v + 1562 * field P 3440)) = true) :
    ∑ r ∈ range 781, (near P (122 + r : ℕ) L + near P (122 + r : ℕ) (-L)) ≤ 781 * line 122 L := by
  obtain ⟨j, j0, j1, j2⟩ := exists_step hL
  obtain ⟨room, fit⟩ := cells_sound h (j := j) (by omega)
  have := fits_le fit j1
  have u := Nat.cast_le (α := ℝ).2 (sum_tau step zero 781 (3048 + j))
  have v := Nat.cast_le (α := ℝ).2 (sum_tau step zero 781 (3048 - (j + 1)))
  refine (sum_le_sum (g := fun r => unit * (tau P (3048 + j + 8 * r) + tau P (3048 - (j + 1) + 8 * r))) fun r _ => ?_).trans ?_
  · rw [near_abs, mul_add]
    exact add_le_add (near_le H (by push_cast; linarith)) (near_le H (by rw [Nat.cast_add, Nat.cast_sub room]; push_cast; linarith))
  · rw [← mul_sum, sum_add_distrib]
    generalize 3048 - (j + 1) = i at this v ⊢
    push_cast at this u v
    exact (mul_le_mul_of_nonneg_left (by linarith) unit_pos.le).trans this
end
theorem split (g : ℕ → ℝ) : ∑ n ∈ range 1024, g n = g 0 + ∑ a ∈ Ico 1 122, (g a + g (1024 - a)) + ∑ r ∈ range 781, g (122 + r) := by
  rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot (by norm_num), ← sum_Ico_consecutive g (by norm_num : 0 + 1 ≤ 122) (by norm_num : 122 ≤ 1024),
    ← sum_Ico_consecutive g (by norm_num : 122 ≤ 903) (by norm_num : 903 ≤ 1024), sum_add_distrib, sum_Ico_reflect g 1 (by norm_num : 122 ≤ 1024 + 1),
    sum_Ico_eq_sum_range g 122 903]
  ring
end MoulinMajority.Live.Hints.Cross
namespace MoulinMajority.Live.Hints
attribute [local irreducible] Cross.at' Cross.field Cross.win Cross.top lineA lineB Cross.cuts Cross.tail Cross.tau Cross.one Cross.cells Cross.allLt
open MoulinMajority.Live.Hints.Cross Common Finset Real in
theorem crossing : Crossing lineA lineB := by
  obtain ⟨P, D, h⟩ := build_sound checked
  simp only [check, force_eq, Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
  replace h6 : ∀ k, 3440 ≤ k → field D k = 0 := fun k hk => field_zero (Nat.le_zero.1 h6) hk
  have H : Cross.Table P := ⟨fun k hk => Nat.le_of_ble_eq_true (allLt_sound h1 k hk), fun k hk => Nat.le_of_ble_eq_true (allLt_sound h2 k hk), h3,
    fun k hk => Nat.le_of_ble_eq_true (allLt_sound h4 k hk)⟩
  refine ⟨fun r L => near P r.val L + near P (1024 - r.val) (-L), fun r x => ⟨add_nonneg (tail_nonneg _) (tail_nonneg _),
    (add_le_add (tail_le_one _) (tail_le_one _)).trans (by norm_num)⟩, fun r L κ => ?_, fun f L f0 hL => ?_⟩
  · refine ((tail_mixed H (θ * r.val - 259 + L) κ).add (tail_mixed H (θ * (1024 - r.val) - 259 + -L) (-κ)).neg).mono (fun z => ?_)
      (ENNReal.ofReal_add (tail_nonneg _) (tail_nonneg _)).ge
    rw [show ((-z : ℤ) : ℝ) - -κ = -(z - κ) by push_cast; ring, bell_neg, ← mul_add]
    exact mul_le_mul_right ((ind_mono fun c => c.imp (fun c => by linarith) fun c => by linarith).trans (ind_or_le _ _)) _
  let F (n : ℕ) : ℝ := f ((|(n : ℤ) - 512| - 390).toNat ^ 2)
  refine (Fin.sum_univ_eq_sum_range (fun n => F n * (near P n L + near P (1024 - n) (-L))) 1024).trans_le
    (le_of_le_of_eq ?_ (Fin.sum_univ_eq_sum_range (fun n => F n * line (min 122 (min n (1024 - n))) L) 1024).symm)
  rw [split, split]
  refine add_le_add (add_le_add (mul_le_mul_of_nonneg_left ?_ (f0 _)) (sum_le_sum fun a ha => ?_)) ?_
  · simpa using class_zero H hL (allLt_sound h7 0 (by norm_num))
  · obtain ⟨a0, a1⟩ := mem_Ico.1 ha
    have e : F (1024 - a) = F a := by simp only [F, abs_eq_max_neg]; congr 3; omega
    have := mul_le_mul_of_nonneg_left (class_near H hL (by omega) a1 (allLt_sound h7 a a1)) (f0 ((|(a : ℤ) - 512| - 390).toNat ^ 2))
    rw [e, show min 122 (min a (1024 - a)) = a by omega, show min 122 (min (1024 - a) (1024 - (1024 - a))) = a by omega,
      Nat.cast_sub (by omega), Nat.cast_ofNat, sub_sub_cancel]
    linarith
  · have e (r : ℕ) (hr : r ∈ range 781) : F (122 + r) = f 0 := by
      have := mem_range.1 hr
      simp only [F]; congr 1; rw [Int.toNat_eq_zero.2 (by rw [abs_eq_max_neg]; omega)]; rfl
    have turn : ∑ r ∈ range 781, near P (1024 - (122 + r : ℕ)) (-L) = ∑ r ∈ range 781, near P (122 + r : ℕ) (-L) := by
      rw [← sum_range_reflect]
      refine sum_congr rfl fun r hr => congrArg (near P · (-L)) ?_
      have := mem_range.1 hr
      rw [Nat.cast_add, Nat.cast_add, Nat.cast_sub (by omega)]; push_cast; ring
    rw [sum_congr rfl fun r hr => by rw [e r hr], sum_congr (f := fun r => F (122 + r) * _) rfl fun r hr => by
      rw [e r hr, show min 122 (min (122 + r) (1024 - (122 + r))) = 122 by have := mem_range.1 hr; omega], ← mul_sum, ← mul_sum,
      sum_add_distrib, turn, ← sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_left (class_far H hL (fun k hk => Nat.le_of_ble_eq_true (allLt_sound h5 k hk)) h6 h8) (f0 0)
end MoulinMajority.Live.Hints
