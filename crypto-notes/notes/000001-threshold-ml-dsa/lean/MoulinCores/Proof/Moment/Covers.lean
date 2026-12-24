import MoulinCores.Proof.Moment.Cells
import MoulinCores.Proof.Moment.RunA
import MoulinCores.Proof.Moment.RunB
import MoulinCores.Proof.Moment.RunC

/-! # The two kinds of cells are sound, and the whole line is covered -/
noncomputable section
namespace MoulinCores.Moment
open Common Common.Gauss Finset Real
open scoped ENNReal
set_option exponentiation.threshold 1200
set_option maxRecDepth 8000

theorem unit_cancel (a : ℕ) : U * (a / U) ≤ a := (mul_div_cancel₀ _ U_pos.ne').le
theorem unit_nonneg (a : ℕ) : 0 ≤ (a : ℝ) / U := div_nonneg (Nat.cast_nonneg _) U_pos.le
theorem dist_up (i : ℕ) : ((i : ℤ) - (28 : ℕ)).natAbs = dist i 28 := by unfold dist; omega
theorem dist_down (i : ℕ) : (((28 : ℕ) : ℤ) - i).natAbs = dist i 28 := by unfold dist; omega
theorem dist_le {i : ℕ} (h : i < 57) : dist i 28 ≤ 28 := by unfold dist; omega

/-- The last step of both kinds of cell. -/
theorem close_cell {lo w E S a₁ b₁ a₂ b₂ : ℕ} {u₁ d₁ u₂ d₂ : ℝ} (n : 0 ≤ u₁ ∧ 0 ≤ d₁ ∧ 0 ≤ u₂ ∧ 0 ≤ d₂)
    (c : U * u₁ ≤ a₁ ∧ U * d₁ ≤ b₁ ∧ U * u₂ ≤ a₂ ∧ U * d₂ ≤ b₂)
    (h : ∀ m : ℝ, (lo : ℝ) / 100 ≤ m → m ≤ (lo + w : ℕ) / 100 → Slopes m u₁ d₁ ∧ Slopes (-m) u₂ d₂ ∧
      U * (2 ^ 128 * U) * (exp (-(107 / 1620 * m ^ 2)) * ripple m) ≤ (E * S : ℕ)) :
    Cover (Set.Icc ((lo : ℝ) / 100) ((lo + w : ℕ) / 100)) (weigh w (E * S) (priceHi a₁ b₁ + priceHi a₂ b₂) / U) := by
  have u := U_pos
  have V : 0 < U * (2 ^ 128 * U) := by positivity
  obtain ⟨n1, n2, n3, n4⟩ := n
  obtain ⟨c1, c2, c3, c4⟩ := c
  refine (cover_cell (F := (E * S : ℕ) / (U * (2 ^ 128 * U))) (by push_cast; linarith [unit_nonneg 0, (Nat.cast_nonneg w : (0 : ℝ) ≤ w)])
    (by positivity) (price_nonneg u₁ d₁) (price_nonneg u₂ d₂) fun m h1 h2 => ?_).mono subset_rfl ?_
  · obtain ⟨s1, s2, s3⟩ := h m h1 h2
    rw [mul_comm, ← le_div_iff₀ V] at s3
    exact ⟨⟨_, _, n1, n2, s1, mul_le_mul_of_nonneg_right s3 (price_nonneg _ _)⟩,
      ⟨_, _, n3, n4, s2, by rw [neg_sq, ripple_neg]; exact mul_le_mul_of_nonneg_right s3 (price_nonneg _ _)⟩⟩
  · refine le_trans (le_of_eq ?_) (weigh_ge (add_nonneg (price_nonneg u₁ d₁) (price_nonneg u₂ d₂)) (mul_div_cancel₀ _ V.ne').le ?_)
    · congr 2; push_cast; ring
    · rw [mul_add, Nat.cast_add]; exact add_le_add (priceHi_ge n1 n2 c1 c2) (priceHi_ge n3 n4 c3 c4)

theorem ripple_range (m : ℝ) : ripple m = ∑ i ∈ range 57, wt ((i : ℤ) - (28 : ℕ)) * bell (i - 28 - m) :=
  (sum_Icc_up 28 _).trans (sum_congr rfl fun i _ => by push_cast; rfl)
theorem ripple_hi {lo hi : ℕ} {m : ℝ} (h : lo ≤ hi) (h1 : (lo : ℝ) / 100 ≤ m) (h2 : m ≤ hi / 100) : 2 ^ 128 * U * ripple m ≤
    total (fun i => wtHi (dist i 28) * times 1 ((lo + 2800 - 100 * i) + (100 * i - (hi + 2800)))) 57 0 := by
  have u := U_pos
  rw [ripple_range]
  refine total_ge fun i hi' => ?_
  have t := times_ge (a := 1) (d := lo + 2800 - 100 * i + (100 * i - (hi + 2800))) (x := 1) (y := i - 28 - m) (by simp) zero_le_one (by
    rcases le_total (100 * i) (lo + 2800) with p | p
    · have p' : (100 * i : ℝ) ≤ lo + 2800 := by exact_mod_cast p
      rw [Nat.sub_eq_zero_of_le (by omega : 100 * i ≤ hi + 2800), add_zero, Nat.cast_sub p]; push_cast; nlinarith
    · rw [Nat.sub_eq_zero_of_le p, zero_add]
      rcases le_total (100 * i) (hi + 2800) with p | p
      · rw [Nat.sub_eq_zero_of_le p]; simpa using sq_nonneg _
      · have p' : (hi + 2800 : ℝ) ≤ 100 * i := by exact_mod_cast p
        rw [Nat.cast_sub p]; push_cast; nlinarith)
  rw [Nat.cast_mul]
  refine le_trans (le_of_eq (by ring)) (mul_le_mul (wt_mem (dist_up i) (dist_le hi')).2 t ?_ (Nat.cast_nonneg _))
  have := bell_pos (i - 28 - m); positivity
theorem ripple_lo {lo hi : ℕ} {m : ℝ} (h1 : (lo : ℝ) / 100 ≤ m) (h2 : m ≤ hi / 100) :
    total (fun i => wtLo (dist i 28) * fallLo (9630 * (max (hi + 2800 - 100 * i) (100 * i - (lo + 2800)) *
      max (hi + 2800 - 100 * i) (100 * i - (lo + 2800))))) 57 0 ≤ 2 ^ 128 * U * ripple m := by
  rw [ripple_range]
  refine total_le fun i hi' => ?_
  have a := (le_sub_cast (hi + 2800) (100 * i)).trans (Nat.cast_le.2 (le_max_left _ (100 * i - (lo + 2800))))
  have b := (le_sub_cast (100 * i) (lo + 2800)).trans (Nat.cast_le.2 (le_max_right (hi + 2800 - 100 * i) _))
  generalize max (hi + 2800 - 100 * i) (100 * i - (lo + 2800)) = d at a b
  have t : fallLo (9630 * (d * d)) ≤ U * bell (i - 28 - m) := by
    refine fallLo_le ?_
    push_cast at a b ⊢
    have : (i - 28 - m) ^ 2 ≤ ((d : ℝ) / 100) ^ 2 := sq_le_sq' (by linarith) (by linarith)
    nlinarith
  rw [Nat.cast_mul]
  exact (mul_le_mul (wt_mem (dist_up i) (dist_le hi')).1 t (Nat.cast_nonneg _) (mul_nonneg (by positivity) (wt_nonneg _))).trans (le_of_eq (by ring))

theorem near_sound : Sound near := by
  intro lo w k e
  simp only [near, force_eq, Bool.and_eq_true, decide_eq_true_eq] at e
  obtain ⟨⟨⟨⟨s0, q1⟩, q2⟩, q3⟩, hk⟩ := e
  have u := U_pos
  have le1 {a : ℕ} (h : a ≤ one) : (a : ℝ) / U ≤ 1 := by rw [div_le_one u, ← one_cast]; exact_mod_cast h
  refine ⟨_, hk, close_cell ⟨unit_nonneg _, mul_nonneg (by norm_num) (unit_nonneg _), unit_nonneg _, mul_nonneg (by norm_num) (unit_nonneg _)⟩
    ⟨unit_cancel _, succ_ratio (c := 100) (d := 99) (by norm_num) (unit_cancel _), unit_cancel _,
      succ_ratio (c := 100) (d := 99) (by norm_num) (unit_cancel _)⟩ fun m h1 h2 => ?_⟩
  clear hk
  have a := ripple_lo h1 h2
  have b := ripple_hi (Nat.le_add_right lo w) h1 h2
  generalize total (fun i => wtLo (dist i 28) * fallLo (9630 * (max (lo + w + 2800 - 100 * i) (100 * i - (lo + 2800)) *
      max (lo + w + 2800 - 100 * i) (100 * i - (lo + 2800))))) 57 0 = s at s0 q1 q2 a ⊢
  generalize total (fun i => wtHi (dist i 28) * times 1 ((lo + 2800 - 100 * i) + (100 * i - (lo + w + 2800)))) 57 0 = S at b ⊢
  have q3 : ((lo + w : ℕ) : ℝ) ≤ 2900 := by exact_mod_cast q3
  have := near_slopes wt_le_top (lo := lo / 100) (hi := (lo + w : ℕ) / 100) (div_nonneg (Nat.cast_nonneg _) (by norm_num)) h1 h2 (by linarith)
    (by rw [div_le_iff₀ (by positivity), mul_comm]; exact a)
    ⟨unit_nonneg _, unit_nonneg _, unit_nonneg _, unit_nonneg _⟩ ⟨le1 q1, le1 q2⟩
    (rise_le (l := lo + 6099) (u := lo + w + 6100) s0 (by push_cast; ring) (by push_cast; ring))
    (fall_le (l := lo + 6099) (u := lo + w + 6100) s0 (by push_cast; ring) (by push_cast; ring))
    (rise_le (l := lo + 6100) (u := lo + w + 6101) s0 (by push_cast; ring) (by push_cast; ring))
    (fall_le (l := lo + 6100) (u := lo + w + 6101) s0 (by push_cast; ring) (by push_cast; ring))
  refine ⟨by simpa using this.1, by simpa using this.2, ?_⟩
  have e := envelope (k := 0) (y := 0) h1 (by simp)
  rw [add_zero, neg_zero, exp_zero, mul_one] at e
  rw [Nat.cast_mul, mul_mul_mul_comm]
  exact mul_le_mul e b (mul_pos (by positivity) (ripple_pos m)).le (Nat.cast_nonneg _)

theorem relExp_eq {g : ℕ} (hg : 2750 ≤ g) (j : ℕ) :
    (relExp g j : ℝ) / 275400000 = 107 / 306 * ((28 - ((((28 : ℕ) : ℤ) - j : ℤ) : ℝ)) * (2 * (g / 100) - (((28 : ℕ) : ℤ) - j : ℤ) - 28)) := by
  unfold relExp
  rcases Nat.eq_zero_or_pos j with rfl | h
  · simp
  · rw [Nat.cast_mul, Nat.cast_sub (by omega)]; push_cast; ring
theorem relHi_ge {g : ℕ} (hg : 2750 ≤ g) : 2 ^ 128 * U * relSum (g / 100) ≤ relHi g := by
  rw [relSum, show Icc (-28 : ℤ) 28 = Icc (-(28 : ℕ) : ℤ) (28 : ℕ) from rfl, sum_Icc_down]
  refine total_ge fun j hj => ?_
  rw [Nat.cast_mul]
  exact le_trans (le_of_eq (by rw [rel]; ring)) (mul_le_mul (wt_mem (dist_down j) (dist_le hj)).2 (fallHi_ge (relExp_eq hg j).le)
    (mul_pos U_pos (exp_pos _)).le (Nat.cast_nonneg _))
theorem meanHi_ge {g : ℕ} (hg : 2750 ≤ g) : 2 ^ 128 * U * relMean (g / 100) ≤ meanHi g := by
  rw [relMean, show Icc (-28 : ℤ) 28 = Icc (-(28 : ℕ) : ℤ) (28 : ℕ) from rfl, sum_Icc_down]
  refine total_ge fun j hj => ?_
  rw [Nat.cast_mul, Nat.cast_mul]
  exact le_trans (le_of_eq (by rw [rel]; push_cast; ring)) (mul_le_mul (mul_le_mul_of_nonneg_right (wt_mem (dist_down j) (dist_le hj)).2 (Nat.cast_nonneg j))
    (fallHi_ge (relExp_eq hg j).le) (mul_pos U_pos (exp_pos _)).le (by positivity))
theorem relLo_le {g : ℕ} (hg : 2750 ≤ g) : total (fun j => wtLo (dist j 28) * fallLo (relExp g j)) 57 0 ≤ 2 ^ 128 * U * relSum (g / 100) := by
  rw [relSum, show Icc (-28 : ℤ) 28 = Icc (-(28 : ℕ) : ℤ) (28 : ℕ) from rfl, sum_Icc_down]
  refine total_le fun j hj => ?_
  rw [Nat.cast_mul]
  exact (mul_le_mul (wt_mem (dist_down j) (dist_le hj)).1 (fallLo_le (relExp_eq hg j).ge) (Nat.cast_nonneg _)
    (mul_nonneg (by positivity) (wt_nonneg _))).trans (le_of_eq (by rw [rel]; ring))

theorem edge_sound : Sound edge := by
  intro lo w k e
  simp only [edge, force_eq, Bool.and_eq_true, decide_eq_true_eq] at e
  obtain ⟨⟨s0, q⟩, hk⟩ := e
  have u := U_pos
  have small : U * (1 / 280) ≤ (one / 280 + 1 : ℕ) := le_trans (by rw [one_cast]; exact le_of_eq (by norm_num; ring)) (le_div_succ one 280 (by norm_num))
  refine ⟨_, hk, close_cell ⟨unit_nonneg _, by norm_num, by norm_num, unit_nonneg _⟩ ⟨unit_cancel _, small, small, unit_cancel _⟩ fun m h1 h2 => ?_⟩
  clear hk
  have q' : (2800 : ℝ) ≤ lo := by exact_mod_cast q
  have pred : ((lo - 1 : ℕ) : ℝ) / 100 = lo / 100 - 1 / 100 := by rw [Nat.cast_sub (by omega)]; push_cast; ring
  have lo1 := relLo_le (g := lo + w) (by omega)
  generalize total (fun j => wtLo (dist j 28) * fallLo (relExp (lo + w) j)) 57 0 = s at s0 lo1 ⊢
  have s1 : (0 : ℝ) < s := by exact_mod_cast s0
  have E := le_div_succ (meanHi (lo - 1) * one) s s0
  rw [Nat.cast_mul, one_cast, div_le_iff₀ s1] at E
  have A := le_div_succ ((2 * (lo + w - 2800) + 1) * one) 200 (by norm_num)
  rw [Nat.cast_mul, one_cast, Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega)] at A
  have := edge_slopes (m := m) (E := (meanHi (lo - 1) * one / s + 1 : ℕ) / U) (by linarith) (fun t t1 t2 => behind_le ?_)
    (M := (107 * ((2 * (lo + w - 2800) + 1) * one / 200 + 1 + (meanHi (lo - 1) * one / s + 1)) / 153 + 1 : ℕ) / U) ?_
  · refine ⟨this.1, this.2, ?_⟩
    have e := envelope (k := 9630 * ((lo - 2800) * (lo - 2800))) (y := 107 / 306 * (m - 28) ^ 2) h1 (by
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub q]; push_cast
      have : (((lo : ℝ) - 2800) / 100) ^ 2 ≤ (m - 28) ^ 2 := by gcongr; linarith
      nlinarith)
    have r := (mul_le_mul_of_nonneg_left (relSum_anti (by rw [pred]; linarith : ((lo - 1 : ℕ) : ℝ) / 100 ≤ m)) (by positivity)).trans
      (relHi_ge (g := lo - 1) (by omega))
    rw [Nat.cast_mul, ripple_rel]
    refine le_trans (le_of_eq (by rw [bell]; ring)) (mul_le_mul e r ?_ (Nat.cast_nonneg _))
    exact mul_nonneg (by positivity) ((wt_nonneg _).trans (last_le_relSum m))
  · have a := (mul_le_mul_of_nonneg_left (relMean_anti (by rw [pred]; linarith : ((lo - 1 : ℕ) : ℝ) / 100 ≤ t)) (by positivity)).trans
      (meanHi_ge (g := lo - 1) (by omega))
    have b := lo1.trans (mul_le_mul_of_nonneg_left (relSum_anti (t2.trans h2)) (by positivity))
    generalize ((meanHi (lo - 1) * one / s + 1 : ℕ) : ℝ) = e at E
    have e0 : 0 ≤ e := nonneg_of_mul_nonneg_left (le_trans (mul_nonneg (Nat.cast_nonneg _) u.le) E) s1
    rw [div_mul_eq_mul_div, le_div_iff₀ u]
    refine le_of_mul_le_mul_left ?_ (by positivity : 0 < 2 ^ 128 * U)
    calc _ = 2 ^ 128 * U * relMean t * U := by ring
      _ ≤ e * s := (mul_le_mul_of_nonneg_right a u.le).trans E
      _ ≤ e * (2 ^ 128 * U * relSum t) := by gcongr
      _ = _ := by ring
  · rw [le_div_iff₀ u, mul_comm]
    refine le_trans (le_of_eq (by rw [Nat.cast_ofNat, Nat.cast_ofNat])) (succ_ratio (c := 107) (d := 153) (by norm_num) ?_)
    have two (a e : ℕ) (A : (2 * ((lo : ℝ) + w - 2800) + 1) * U / 200 ≤ a) : U * (m - 28 + e / U + 1 / 200) ≤ (a + e : ℕ) := by
      have : U * (e / U) = e := mul_div_cancel₀ _ u.ne'
      push_cast at h2 ⊢; nlinarith
    exact two _ _ (by simpa only [Nat.cast_add lo w, Nat.cast_ofNat, Nat.cast_one] using A)

/-- From 48 on. -/
theorem cover_far : Cover (Set.Ici 48) (1 / 2 ^ 97) := by
  have u := U_pos
  have one_le (t : ℝ) (ht : 47 ≤ t) : behind t ≤ 1 := by
    refine behind_le (le_of_mul_le_mul_left ?_ (by positivity : 0 < 2 ^ 128 * U))
    have a := meanHi_ge (g := 4700) (by norm_num)
    have b : (meanHi 4700 : ℝ) ≤ wtLo 28 * one := by exact_mod_cast (by decide +kernel : meanHi 4700 ≤ wtLo 28 * one)
    have c := (wt_mem (x := 28) (d := 28) rfl le_rfl).1
    rw [one_cast] at b
    calc _ ≤ 2 ^ 128 * U * relMean ((4700 : ℕ) / 100) := by gcongr; exact relMean_anti (by norm_num; exact ht)
      _ ≤ 2 ^ 128 * wt 28 * U := a.trans (b.trans (by gcongr))
      _ ≤ 2 ^ 128 * relSum t * U := by gcongr; exact last_le_relSum t
      _ = _ := by ring
  have key (m : ℝ) (hm : 48 ≤ m) (up dn : ℝ) (h0 : 0 ≤ up) (h0' : 0 ≤ dn) (h1 : up ≤ 0.7 * (m - 26.9)) (h2 : dn ≤ 0.7 * (m - 26.9)) :
      exp (-(107 / 1620 * m ^ 2)) * ripple m * price up dn ≤ 9 * exp (-73) * rho 4 m := by
    have p : price up dn ≤ exp (6.9 * (m - 26.8)) := by
      have sl : (1 : ℝ) / 2 ^ 100 ≤ 0.01 := by norm_num
      refine max_le ?_ ?_
      · rw [div_le_iff₀ (by norm_num)]
        have : exp (9.81 * (up + 1 / 2 ^ 100)) ≤ exp (6.9 * (m - 26.8)) := exp_le_exp.2 (by linarith)
        have : (0 : ℝ) ≤ 1 / 2 ^ 100 := by positivity
        unfold excess; nlinarith [exp_pos (6.9 * (m - 26.8))]
      · refine le_trans ?_ (quadratic_le_exp_of_nonneg (by linarith))
        have : (dn + 1 / 2 ^ 100) ^ 2 ≤ (6.9 * (m - 26.8)) ^ 2 := by gcongr; linarith
        linarith
    have r : ripple m ≤ bell (m - 28) * 9 := by
      calc _ ≤ ∑ _x ∈ Icc (-28 : ℤ) 28, 0.133 * bell (m - 28) := sum_le_sum fun x hx => by
            have : (x : ℝ) ≤ 28 := by exact_mod_cast (mem_Icc.1 hx).2
            exact mul_le_mul ((wt_le_top x).trans top_le) (bell_anti (by nlinarith)) (bell_pos _).le (by norm_num)
        _ ≤ _ := by simp; linarith [bell_pos (m - 28)]
    calc _ ≤ exp (-(107 / 1620 * m ^ 2)) * (bell (m - 28) * 9) * exp (6.9 * (m - 26.8)) := by
          have := price_nonneg up dn; have := bell_pos (m - 28); gcongr
      _ = 9 * (exp (-(107 / 1620 * m ^ 2)) * bell (m - 28) * exp (6.9 * (m - 26.8))) := by ring
      _ ≤ 9 * (exp (-73) * rho 4 m) := by
          rw [bell, rho, ← exp_add, ← exp_add, ← exp_add]
          exact mul_le_mul_of_nonneg_left (exp_le_exp.2 (by nlinarith)) (by norm_num)
      _ = _ := by ring
  refine ⟨fun m => 9 * exp (-73) * rho 4 m, fun m => by have := rho_pos 4 m; positivity, fun m hm => ?_, fun s c hs hs' => ?_⟩
  · have hm : 48 ≤ |m| := hm
    obtain ⟨a, b⟩ := edge_slopes (m := |m|) (E := 1) (M := 0.7 * (|m| - 26.9)) (by linarith) (fun t t1 _ => one_le t (by linarith)) (by linarith)
    rcases le_total 0 m with h | h
    · rw [abs_of_nonneg h] at a hm
      exact ⟨_, _, by linarith, by norm_num, a, key m hm _ _ (by linarith) (by norm_num) le_rfl (by linarith)⟩
    · rw [abs_of_nonpos h] at b hm
      have := key (-m) hm (1 / 280) (0.7 * (-m - 26.9)) (by norm_num) (by linarith) (by linarith) le_rfl
      rw [neg_neg] at b
      rw [neg_sq, ripple_neg, rho_neg] at this
      exact ⟨_, _, by norm_num, by linarith, b, this⟩
  · have s0 := abs_pos.2 hs
    have e (z : ℤ) : rho 4 (s * z + c) = rho (4 / |s|) (z - -c / s) := by
      rw [show s * z + c = s * (z - -c / s) by field_simp; ring, rho_mul hs, ← rho_abs, abs_div]; norm_num
    have w : 1 ≤ 4 / |s| := by rw [le_div_iff₀ s0]; linarith
    simp only [e]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun z => by have := rho_pos (4 / |s|) (z - -c / s); positivity)
      ((summable_rho (by linarith) _).mul_left _), tsum_mul_left]
    refine ENNReal.ofReal_le_ofReal ?_
    have t := (theta_mem one_pos w (-c / s)).2
    have d := delta_lt_one (a := 1) le_rfl
    have p : √(2 * π) ≤ 2.51 := sqrt_le_iff.2 ⟨by norm_num, by nlinarith [pi_lt_d6]⟩
    have x : exp (-73) ≤ 1 / 2 ^ 105 := by
      have h1 : (2.718 : ℝ) ^ 73 ≤ exp 73 := by
        rw [show (73 : ℝ) = (73 : ℕ) * 1 by norm_num, exp_nat_mul]; gcongr; linarith [exp_one_gt_d9]
      rw [exp_neg, inv_le_comm₀ (exp_pos _) (by norm_num)]; exact le_trans (by norm_num) h1
    calc _ ≤ 9 * (1 / 2 ^ 105) * (4 / |s| * 2.51 * 2) := by
          gcongr
          · exact (theta_pos (by linarith) _).le
          · exact t.trans (by have := delta_nonneg 1; gcongr; linarith)
      _ ≤ _ := by rw [le_div_iff₀ s0]; field_simp; norm_num

theorem cover_run {cell} (h : Sound cell) {w T n lo : ℕ} (e : run cell w (T * 2 ^ 421) n lo 0 = true) :
    Cover (Set.Ico ((lo : ℝ) / 100) ((lo + n * w : ℕ) / 100)) (T / 2 ^ 91) := by
  obtain ⟨K, -, k, c⟩ := run_sound h w _ n lo 0 e
  refine c.mono subset_rfl ?_
  rw [Nat.cast_zero, zero_div, zero_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at k
  exact k.trans (le_of_eq (by rw [U, show (2 : ℝ) ^ 512 = 2 ^ 91 * 2 ^ 421 by rw [← pow_add]]; field_simp))

/-- The whole line. -/
theorem cover_all : Cover (Set.Ici 0) (1 / 2 ^ 71) := by
  refine ((((((((((cover_run near_sound run_0).union (cover_run near_sound run_1000) (by positivity) (by positivity)).union
    (cover_run near_sound run_2200) (by positivity) (by positivity)).union (cover_run near_sound run_2400) (by positivity) (by positivity)).union
    (cover_run near_sound run_2600) (by positivity) (by positivity)).union (cover_run edge_sound run_2800) (by positivity) (by positivity)).union
    (cover_run edge_sound run_3100) (by positivity) (by positivity)).union (cover_run edge_sound run_3400) (by positivity) (by positivity)).union
    (cover_run edge_sound run_3700) (by positivity) (by positivity)).union cover_far (by positivity) (by positivity)).mono (fun m hm => ?_) (by norm_num)
  have hm : 0 ≤ m := hm
  simp only [Set.mem_union, Set.mem_Ico, Set.mem_Ici]
  norm_num
  by_contra h
  simp only [not_or, not_and, not_lt, not_le] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩ := h
  linarith [h9 (h8 (h7 (h6 (h5 (h4 (h3 (h2 (h1 hm))))))))]

end MoulinCores.Moment
