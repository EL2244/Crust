import Ml87.Glaze.Moulin.Proof.Engine.FactsMaps
import Ml87.Glaze.Moulin.Proof.Engine.FormNormBase
import Ml87.Glaze.Moulin.Proof.Engine.FormNormPair
import Ml87.Glaze.Moulin.Proof.Engine.FormProg
-- A copy of `Moulin.Proof.Engine.FormNorm`, cut to what is used here, with no constant changed.
noncomputable section
namespace Moulin.Engine.Hiding
open Classical Finset
open scoped ENNReal
variable {G : Setup} (D : Scene G) (R : Slot G → O) (c : Coin3)
attribute [local irreducible] co poly lenSq fold size len2
namespace Lengths

theorem cast_le {κ κ' : Type} [Fintype κ] [Fintype κ'] {v : κ → O} {w : κ' → O} {B : ℤ} (h : len2 v ≤ B * len2 w) :
    (len2 v : ℝ) ≤ (B : ℝ) * len2 w := by
  generalize len2 v = a at h ⊢
  generalize len2 w = b at h ⊢
  exact_mod_cast h
theorem cts_le (v : Fin 176 → O) : ∑ k ∈ D.cts, lenSq (v k) ≤ len2 v := by
  rw [len2_eq]; exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => lenSq_nonneg _

theorem cross_add (v w : Fin 4 → O) : cross R (v + w) = cross R v + cross R w := by
  funext r
  simp only [cross, Pi.add_apply, nth_add]
  split_ifs <;> ring
theorem keys_le (x y : O) : lenSq (x * y + y * x) ≤ 4 * 8192 * (lenSq x * lenSq y) := by
  linarith [lenSq_add_le (x * y) (y * x), lenSq_mul_le x y, lenSq_mul_le y x]
theorem four_le (a b e f g h k l : O) : lenSq (a * b + e * f + g * h + k * l) ≤
    4 * 8192 * (lenSq a * lenSq b + lenSq e * lenSq f + lenSq g * lenSq h + lenSq k * lenSq l) := by
  rw [add_assoc]
  linarith [lenSq_add_le (a * b + e * f) (g * h + k * l), lenSq_add_le (a * b) (e * f), lenSq_add_le (g * h) (k * l),
    lenSq_mul_le a b, lenSq_mul_le e f, lenSq_mul_le g h, lenSq_mul_le k l]
theorem cross_le (hR : D.Good R) (v : Fin 4 → O) : len2 (cross R v) ≤ 4 * 8192 * (4245 * 10 ^ 4) ^ 2 * len2 v := by
  have hk := good_keys D hR
  rw [len2_eq, len2_eq, Fin.sum_univ_two, Fin.sum_univ_four]
  have h0 : lenSq (cross R v 0) ≤ _ := keys_le (v 0) (R .sk)
  have h1 : lenSq (cross R v 1) ≤ _ := four_le (v 3) (R .sk) (R (.e1 0)) (v 0) (v 2) (R .uk) (R (.e0 0)) (v 1)
  have n := fun s => lenSq_nonneg (R s)
  have m {a b : ℤ} (i : Fin 4) (h : a ≤ b) := mul_le_mul_of_nonneg_left h (lenSq_nonneg (v i))
  generalize (4245 * 10 ^ 4 : ℤ) ^ 2 = L at hk ⊢
  have hs : lenSq (R .sk) ≤ L := by linarith [n .uk, n (.e0 0), n (.e1 0)]
  have hu : lenSq (R .uk) ≤ L := by linarith [n .sk, n (.e0 0), n (.e1 0)]
  have he : lenSq (R (.e0 0)) ≤ L := by linarith [n .sk, n .uk, n (.e1 0)]
  have hf : lenSq (R .sk) + lenSq (R (.e1 0)) ≤ L := by linarith [n .uk, n (.e0 0)]
  linarith [m 0 hf, m 1 he, m 2 hu, m 3 hs]

theorem cr_add (v w : Fin 176 → O) : cr D R (v + w) = cr D R v + cr D R w := by
  funext p
  simp only [cr, Scene.dot, Pi.add_apply]
  split_ifs <;> ring
theorem cr_le (hL : D.L.Fits D.t) (hR : D.Good R) (v : Fin 176 → O) :
    len2 (cr D R v) ≤ 4 * 8192 * (1378 * 10 ^ 18) ^ 2 * len2 v := by
  have n := fun k => lenSq_nonneg (v k)
  have n' := fun k => lenSq_nonneg (ph R k)
  have h1 : len2 (cr D R v) ≤ ∑ p ∈ D.pairs, 16384 * (lenSq (v (D.pair p).1) * lenSq (ph R (D.pair p).2) +
      lenSq (ph R (D.pair p).1) * lenSq (v (D.pair p).2)) := by
    rw [len2_eq, ← sum_ite_mem_eq D.pairs]
    refine sum_le_sum fun p _ => ?_
    unfold cr Scene.dot
    split_ifs
    · linarith [lenSq_add_le (dot (v (D.pair p).1) (ph R (D.pair p).2)) (dot (ph R (D.pair p).1) (v (D.pair p).2)),
        lenSq_dot_le (v (D.pair p).1) (ph R (D.pair p).2), lenSq_dot_le (ph R (D.pair p).1) (v (D.pair p).2)]
    · exact (by simpa using lenSq_intCast 0 : lenSq 0 = 0).le
  rw [← mul_sum, sum_add_distrib] at h1
  have h2 := mul_le_mul (cts_le D v) (good_ph D hR) (sum_nonneg fun k _ => n' k) (len2_nonneg v)
  linarith [pairs_mul_le D hL _ _ n n', pairs_mul_le D hL _ _ n' n]
def len (x : O) : ℝ := √(lenSq x)
theorem len_nonneg (x : O) : 0 ≤ len x := Real.sqrt_nonneg _
theorem len_sq (x : O) : len x ^ 2 = lenSq x := Real.sq_sqrt (by exact_mod_cast lenSq_nonneg x)
theorem digits_le {u : O} (hu : size u ≤ 22) (x y : O) :
    |(co (fold (dot u (dot x y))) 0 : ℝ)| ≤ 11586 * 22 * (len x * len y) := by
  have hb : ∀ j < 1, ∀ k < 16384, ‖embed4 u j k‖ ^ 2 ≤ (11586 * 22 : ℝ) ^ 2 := fun j _ k _ => by
    have h1 : (size u : ℝ) ^ 2 ≤ 22 ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hu) 2
    linarith [embed4_sq_le_size u j k]
  have h := const_dot_sq_le hb x y
  rw [show dot x (dot u y) = dot u (dot x y) from mul_left_comm _ _ _, ← len_sq, ← len_sq] at h
  refine abs_le_of_sq_le_sq' (le_of_le_of_eq h (by ring)) ?_ |> abs_le.2
  exact mul_nonneg (by norm_num) (mul_nonneg (len_nonneg x) (len_nonneg y))
theorem co_weigh (l d : ℕ) : ∃ dg : Fin 192 → O, ∃ P : Fin 176 → O, (∀ p, size (dg p) ≤ 22) ∧ (∀ k, 2 * size (P k) < q) ∧
    ∀ J n, co (D.weigh l d J n) 0 = ∑ p ∈ D.pairs, co (fold (dot (dg p) (J p))) 0 +
      if d = 0 then ∑ k ∈ D.cts, co (fold (dot (P k) (n k))) 0 else 0 := by
  obtain ⟨κ, hκ⟩ : ∃ κ : O →+ ℤ, ∀ x, co (fold x) 0 = κ x :=
    ⟨.mk' (fun x => co (fold x) 0) fun x y => by rw [fold_add, co_add], fun x => by rw [AddMonoidHom.mk'_apply]⟩
  refine ⟨fun p => onCo (digit55 d) (uncell fun c => 16384 * (nth D.lane l).1.1 (.inr (p, c))),
    fun k => uncell fun c => 16384 * (nth D.lane l).1.1 (.inl (k, c)), fun _ => size_digit55 _ _, fun _ => size_uncell _,
    fun J n => ?_⟩
  simp only [Scene.weigh, hκ, map_add, map_sum, apply_ite κ, map_zero]
  rfl
theorem crL_le (hL : D.L.Fits D.t) (hR : D.Good R) (v : Fin 176 → O) (z : Fin 24) :
    crL D R v z ^ 2 ≤ (5 * 11586 * 22 * (1379 * 10 ^ 18)) ^ 2 * len2 v := by
  obtain ⟨dg, P, hdg, hP, h⟩ := co_weigh D (z / 8) (z % 8)
  have n := fun k => lenSq_nonneg (v k)
  have n' := fun k => lenSq_nonneg (ph R k)
  have hv := cts_le D v; have h0 := len2_nonneg v
  have h1 : (∑ p ∈ D.pairs, co (fold (dot (dg p) (cr D R v p))) 0) ^ 2 ≤ (5 * 11586 * 22 * (1378 * 10 ^ 18)) ^ 2 * len2 v := by
    have hb := pairs_bilin D hL (fun k => len (v k)) fun k => len (ph R k)
    simp only [len_sq] at hb
    have ha : |((∑ p ∈ D.pairs, co (fold (dot (dg p) (cr D R v p))) 0 : ℤ) : ℝ)| ≤ 11586 * 22 *
        ∑ p ∈ D.pairs, (len (v (D.pair p).1) * len (ph R (D.pair p).2) + len (ph R (D.pair p).1) * len (v (D.pair p).2)) := by
      rw [Int.cast_sum, mul_sum]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p hp => ?_)
      rw [cr, if_pos hp, dot_add, fold_add, co_add, Int.cast_add, mul_add]
      exact (abs_add_le _ _).trans (add_le_add (digits_le (hdg p) _ _) (digits_le (hdg p) _ _))
    have hv' : ∑ k ∈ D.cts, (lenSq (v k) : ℝ) ≤ len2 v := by exact_mod_cast hv
    have hp' : ∑ k ∈ D.cts, (lenSq (ph R k) : ℝ) ≤ (1378 * 10 ^ 18) ^ 2 := by exact_mod_cast good_ph D hR
    have h0' : (0 : ℝ) ≤ len2 v := by exact_mod_cast h0
    have hm := mul_le_mul hv' hp' (sum_nonneg fun k _ => by exact_mod_cast n' k) h0'
    have hq := pow_le_pow_left₀ (abs_nonneg _) ha 2
    rw [sq_abs, mul_pow] at hq
    generalize ∑ p ∈ D.pairs, co (fold (dot (dg p) (cr D R v p))) 0 = x at hq ⊢
    generalize len2 v = V at hm ⊢
    have : (x : ℝ) ^ 2 ≤ (5 * 11586 * 22 * (1378 * 10 ^ 18)) ^ 2 * V := by nlinarith
    exact_mod_cast this
  have h2 : (∑ k ∈ D.cts, co (fold (dot (P k) (v k))) 0) ^ 2 ≤ 176 * (16384 * q ^ 2) * len2 v := by
    refine (sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun k _ => lenSq_nonneg (P k)) (fun k _ => n k)
      fun k _ => const_dot_sq_le_lenSq _ _).trans (mul_le_mul ?_ hv (sum_nonneg fun k _ => n k) (by positivity))
    refine (sum_le_card_nsmul _ _ (16384 * (q : ℤ) ^ 2) fun k _ => (lenSq_le (P k)).trans ?_).trans ?_
    · have : (size (P k) : ℤ) ≤ q := by have := hP k; omega
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) this 2) (by norm_num)
    · rw [nsmul_eq_mul]
      have : (#D.cts : ℤ) ≤ 176 := by exact_mod_cast (card_le_univ D.cts).trans_eq (Fintype.card_fin _)
      gcongr
  rw [crL, h]
  generalize ∑ p ∈ D.pairs, co (fold (dot (dg p) (cr D R v p))) 0 = x at h1 ⊢
  generalize ∑ k ∈ D.cts, co (fold (dot (P k) (v k))) 0 = y at h2 ⊢
  norm_num at h1 h2 ⊢
  split_ifs <;> nlinarith [sq_nonneg (x - 10000 * y)]
end Lengths
open Moulin.Engine.Hiding.Lengths

theorem paid_n1 (hL : D.L.Fits D.t) (hR : D.Good R) :
    Paid (fun _ : Fin 176 => 1) q 0.0035 (.wide 45 0) (fun _ : Fin 192 => 1) (cr D R) :=
  paid_of _ (2849060 * 10 ^ 67) (by exact_mod_cast squared_45.1) (by norm_num) squared_45.2 (by norm_num) (fun _ => one_dvd _)
    (fun _ => one_dvd _) (cr_add D R) (fun _ _ _ => In_all _) (fun v _ => cast_le (cr_le D R hL hR v)) (by norm_num)
theorem paid_n2 (hL : D.L.Fits D.t) (hR : D.Good R) :
    Paid (fun _ : Fin 176 => 1) q 0.0004 (.wide 51 0) (fun _ : Fin 24 => 16384) fun v r => (crL D R v r : ℤ) := by
  refine paid_of ((24 * (5 * 11586 * 22 * (1379 * 10 ^ 18)) ^ 2 : ℤ) : ℝ) (3062728 * 10 ^ 77) (by exact_mod_cast squared_51.1)
    (by norm_num) squared_51.2 (by norm_num) (fun _ => one_dvd _) (fun _ => dvd_rfl) (fun v w => funext fun r => ?_)
    (fun v _ r => In_intCast dvd_rfl _) (fun v _ => cast_le ?_) (by norm_num)
  · rw [Pi.add_apply, ← Int.cast_add, crL, crL, crL, cr_add, weigh_add, co_add]
  · have h := sum_le_card_nsmul univ _ _ fun z _ => crL_le D R hL hR v z
    rwa [card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, ← len2_intCast] at h
theorem paid_b0 (hR : D.Good R) : Paid (fun _ : Fin 4 => 1) 1 0.0006 (.wide 13 28143753123) (fun _ : Fin 2 => 1) (cross R) :=
  paid_of _ (8819928 * 10 ^ 14) (by exact_mod_cast squared_13.1) (by norm_num) squared_13.2 (by norm_num) (fun _ => one_dvd _)
    (fun _ => one_dvd _) (cross_add R) (fun _ _ _ => In_all _) (fun v _ => cast_le (cross_le D R hR v)) (by norm_num)
theorem paid_b1 (hR : D.Good R) :
    Paid (fun _ : Fin 4 => 1) 1 0.0006 (.wide 15 881438214802) (fun _ : Fin 2 => 1) fun b => -challenge c • cross R b := by
  refine paid_of ((1024 * (4 * 8192 * (4245 * 10 ^ 4) ^ 2) : ℤ) : ℝ) (9753910 * 10 ^ 17) (by exact_mod_cast squared_15.1)
    (by norm_num) squared_15.2 (by norm_num) (fun _ => one_dvd _) (fun _ => one_dvd _)
    (fun v w => by rw [cross_add, smul_add]) (fun _ _ _ => In_all _) (fun v _ => cast_le ?_) (by norm_num)
  have h : len2 (-challenge c • cross R v) = len2 (challenge c • cross R v) := by
    simp only [len2_eq, Pi.smul_apply, smul_eq_mul, neg_mul, lenSq_neg]
  linarith [len2_gamma c (cross R v), cross_le D R hR v]
theorem own_le (hL : D.L.Fits D.t) (x : FirstDraws G) (hx : (len2 (D.phase x) : ℝ) ≤ (2 ^ (59.05 : ℝ)) ^ 2) (l d : ℕ) :
    (co (D.weigh l d (ow D x) 0) 0).natAbs ≤ 15 * 2 ^ 134 := by
  obtain ⟨dg, P, hdg, -, h⟩ := co_weigh D l d
  have h1 := hx.trans (pow_le_pow_left₀ (by positivity) pow_le 2)
  have h2 : ∑ k ∈ D.cts, (lenSq (D.phase x k) : ℝ) ≤ len2 (D.phase x) := by exact_mod_cast cts_le D (D.phase x)
  have hb := pairs_bilin D hL (fun k => len (D.phase x k)) fun k => len (D.phase x k)
  simp only [len_sq, ← two_mul, ← mul_sum] at hb
  have hn : 0 ≤ ∑ k ∈ D.cts, (lenSq (D.phase x k) : ℝ) := sum_nonneg fun k _ => by exact_mod_cast lenSq_nonneg _
  have h3 : 2 * ∑ p ∈ D.pairs, len (D.phase x (D.pair p).1) * len (D.phase x (D.pair p).2) ≤
      5 * ∑ k ∈ D.cts, (lenSq (D.phase x k) : ℝ) := (abs_le_of_sq_le_sq' (le_of_le_of_eq hb (by ring)) (by positivity)).2
  have h4 : |((∑ p ∈ D.pairs, co (fold (dot (dg p) (ow D x p))) 0 : ℤ) : ℝ)| ≤
      11586 * 22 * ∑ p ∈ D.pairs, len (D.phase x (D.pair p).1) * len (D.phase x (D.pair p).2) := by
    rw [Int.cast_sum, mul_sum]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p _ => digits_le (hdg p) _ _)
  have h5 : co (fold 0) 0 = 0 := by rw [co_fold_zero, co_zero]
  simp only [h, Pi.zero_apply, mul_zero, h5, sum_const_zero, ite_self, add_zero]
  generalize ∑ p ∈ D.pairs, co (fold (dot (dg p) (ow D x p))) 0 = y at h4 ⊢
  have : |(y : ℝ)| ≤ 15 * 2 ^ 134 := by linarith
  zify
  exact_mod_cast this
end Moulin.Engine.Hiding
