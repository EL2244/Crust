import Block.Engine.Proof.FactsMaps
import Block.Engine.Proof.FormNormBase
import Block.Engine.Proof.FormNormPair
import Block.Engine.Proof.FormProg
import Moulin.Proof.Engine.FormNorm
noncomputable section
set_option maxRecDepth 4096
namespace MoulinBlock.Engine
export Moulin.Engine (Hiding.Lengths.cast_le Hiding.Lengths.digits_le Hiding.Lengths.four_le Hiding.Lengths.keys_le
  Hiding.Lengths.len Hiding.Lengths.len2_gamma Hiding.Lengths.len2_intCast Hiding.Lengths.len2_nonneg
  Hiding.Lengths.lenSq_add_le Hiding.Lengths.lenSq_intCast Hiding.Lengths.len_sq Hiding.Lengths.paid_of
  Hiding.Lengths.squared_13 Hiding.Lengths.squared_15 Hiding.Paid In_all In_intCast co_fold_zero co_zero
  const_dot_sq_le_lenSq dot_add lenSq_dot_le lenSq_le lenSq_neg nth_add size_digit55)
end MoulinBlock.Engine
namespace MoulinBlock.Engine.Hiding
open Classical Finset
open scoped ENNReal
variable {G : Setup} (D : Scene G) (R : Slot G → O) (c : Coin3)
attribute [local irreducible] co poly lenSq fold size len2
namespace Lengths

theorem cts_le (v : Fin 656 → O) : ∑ k ∈ D.cts, lenSq (v k) ≤ len2 v := by
  rw [len2_eq]; exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => lenSq_nonneg _

theorem cross_add (v w : Fin 4 → O) : cross R (v + w) = cross R v + cross R w := by
  funext r
  simp only [cross, Pi.add_apply, nth_add]
  split_ifs <;> ring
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

theorem cr_add (v w : Fin 656 → O) : cr D R (v + w) = cr D R v + cr D R w := by
  funext p
  simp only [cr, Scene.dot, Pi.add_apply]
  split_ifs <;> ring
theorem cr_le (hL : D.L.Fits D.t) (hR : D.Good R) (v : Fin 656 → O) :
    len2 (cr D R v) ≤ 4 * 8192 * restCap D.L.block ^ 2 * len2 v := by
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
theorem co_weigh (l d : ℕ) : ∃ dg : Fin 728 → O, ∃ P : Fin 656 → O, (∀ p, size (dg p) ≤ 22) ∧ (∀ k, 2 * size (P k) < q) ∧
    ∀ J n, co (D.weigh l d J n) 0 = ∑ p ∈ D.pairs, co (fold (dot (dg p) (J p))) 0 +
      if d = 0 then ∑ k ∈ D.cts, co (fold (dot (P k) (n k))) 0 else 0 := by
  obtain ⟨κ, hκ⟩ : ∃ κ : O →+ ℤ, ∀ x, co (fold x) 0 = κ x :=
    ⟨.mk' (fun x => co (fold x) 0) fun x y => by rw [fold_add, co_add], fun x => by rw [AddMonoidHom.mk'_apply]⟩
  refine ⟨fun p => onCo (digit55 d) (uncell fun c => 16384 * (nth D.lane l).1.1 (.inr (p, c))),
    fun k => uncell fun c => 16384 * (nth D.lane l).1.1 (.inl (k, c)), fun _ => size_digit55 _ _, fun _ => size_uncell _,
    fun J n => ?_⟩
  simp only [Scene.weigh, hκ, map_add, map_sum, apply_ite κ, map_zero]
  rfl
def normRest : Bool → ℤ | true => 42 * 2673 * 10 ^ 17 | false => 5 * 1378 * 10 ^ 18
theorem crL_le (hL : D.L.Fits D.t) (hR : D.Good R) (v : Fin 656 → O) (z : Fin 24) :
    crL D R v z ^ 2 ≤ (11586 * 22 * (normRest D.L.block + 4 * 10 ^ 18)) ^ 2 * len2 v := by
  obtain ⟨dg, P, hdg, hP, h⟩ := co_weigh D (z / 8) (z % 8)
  have n := fun k => lenSq_nonneg (v k)
  have n' := fun k => lenSq_nonneg (ph R k)
  have hv := cts_le D v; have h0 := len2_nonneg v
  have h1 : (∑ p ∈ D.pairs, co (fold (dot (dg p) (cr D R v p))) 0) ^ 2 ≤ (11586 * 22 * normRest D.L.block) ^ 2 * len2 v := by
    have hb := pairs_bilin D hL (fun k => len (v k)) fun k => len (ph R k)
    simp only [len_sq] at hb
    have ha : |((∑ p ∈ D.pairs, co (fold (dot (dg p) (cr D R v p))) 0 : ℤ) : ℝ)| ≤ 11586 * 22 *
        ∑ p ∈ D.pairs, (len (v (D.pair p).1) * len (ph R (D.pair p).2) + len (ph R (D.pair p).1) * len (v (D.pair p).2)) := by
      rw [Int.cast_sum, mul_sum]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p hp => ?_)
      rw [cr, if_pos hp, dot_add, fold_add, co_add, Int.cast_add, mul_add]
      exact (abs_add_le _ _).trans (add_le_add (digits_le (hdg p) _ _) (digits_le (hdg p) _ _))
    have hv' : ∑ k ∈ D.cts, (lenSq (v k) : ℝ) ≤ len2 v := by exact_mod_cast hv
    have hp' : ∑ k ∈ D.cts, (lenSq (ph R k) : ℝ) ≤ restCap D.L.block ^ 2 := by exact_mod_cast good_ph D hR
    have h0' : (0 : ℝ) ≤ len2 v := by exact_mod_cast h0
    have hm := mul_le_mul hv' hp' (sum_nonneg fun k _ => by exact_mod_cast n' k) h0'
    have hq := pow_le_pow_left₀ (abs_nonneg _) ha 2
    rw [sq_abs, mul_pow] at hq
    generalize ∑ p ∈ D.pairs, co (fold (dot (dg p) (cr D R v p))) 0 = x at hq ⊢
    generalize len2 v = V at hm ⊢
    have e (b : Bool) : (normRest b : ℝ) = normCap b * restCap b := by cases b <;> norm_num [normRest, normCap, restCap]
    have h3 := hb.trans ((mul_assoc _ _ _).trans_le (mul_le_mul_of_nonneg_left hm (sq_nonneg _)))
    have : (x : ℝ) ^ 2 ≤ (11586 * 22 * normRest D.L.block) ^ 2 * V :=
      hq.trans ((mul_le_mul_of_nonneg_left h3 (sq_nonneg _)).trans_eq (by rw [e]; ring))
    exact_mod_cast this
  have h2 : (∑ k ∈ D.cts, co (fold (dot (P k) (v k))) 0) ^ 2 ≤ 656 * (16384 * q ^ 2) * len2 v := by
    refine (sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun k _ => lenSq_nonneg (P k)) (fun k _ => n k)
      fun k _ => const_dot_sq_le_lenSq _ _).trans (mul_le_mul ?_ hv (sum_nonneg fun k _ => n k) (by positivity))
    refine (sum_le_card_nsmul _ _ (16384 * (q : ℤ) ^ 2) fun k _ => (lenSq_le (P k)).trans ?_).trans ?_
    · have : (size (P k) : ℤ) ≤ q := by have := hP k; omega
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) this 2) (by norm_num)
    · rw [nsmul_eq_mul]
      have : (#D.cts : ℤ) ≤ 656 := by exact_mod_cast (card_le_univ D.cts).trans_eq (Fintype.card_fin _)
      gcongr
  rw [crL, h]
  generalize ∑ p ∈ D.pairs, co (fold (dot (dg p) (cr D R v p))) 0 = x at h1 ⊢
  generalize ∑ k ∈ D.cts, co (fold (dot (P k) (v k))) 0 = y at h2 ⊢
  revert h1
  cases D.L.block <;> intro h1 <;> norm_num [normRest] at h1 h2 ⊢ <;> split_ifs <;> nlinarith [sq_nonneg (x - 10000 * y)]
end Lengths
open MoulinBlock.Engine.Hiding.Lengths

theorem paid_n1 (hL : D.L.Fits D.t) (hR : D.Good R) :
    Paid (fun _ : Fin 656 => 1) q 0.0035 (productMask D.L.block) (fun _ : Fin 728 => 1) (cr D R) := by
  have h (v) (_ : ∀ i, In 1 (v i)) := cast_le (cr_le D R hL hR v)
  revert h
  cases D.L.block <;> intro h
  · exact paid_of _ (2849060 * 10 ^ 67) (by exact_mod_cast Moulin.Engine.Hiding.Lengths.squared_45.1) (by norm_num)
      Moulin.Engine.Hiding.Lengths.squared_45.2 (by norm_num) (fun _ => one_dvd _) (fun _ => one_dvd _) (cr_add D R)
      (fun _ _ _ => In_all _) h (by norm_num [restCap])
  · exact paid_of _ (1400272 * 10 ^ 68) (by exact_mod_cast squared_45.1) (by norm_num) squared_45.2 (by norm_num)
      (fun _ => one_dvd _) (fun _ => one_dvd _) (cr_add D R) (fun _ _ _ => In_all _) h (by norm_num [restCap])
theorem paid_n2 (hL : D.L.Fits D.t) (hR : D.Good R) :
    Paid (fun _ : Fin 656 => 1) q 0.0004 (claimMask D.L.block) (fun _ : Fin 24 => 16384) fun v r => (crL D R v r : ℤ) := by
  have h1 (v w : Fin 656 → O) : (fun r => ((crL D R (v + w) r : ℤ) : O)) =
      (fun r => ((crL D R v r : ℤ) : O)) + fun r => ((crL D R w r : ℤ) : O) := funext fun r => by
    rw [Pi.add_apply, ← Int.cast_add, crL, crL, crL, cr_add, weigh_add, co_add]
  have h2 (v) (_ : ∀ i, In 1 (v i)) : (len2 fun r => ((crL D R v r : ℤ) : O) : ℝ) ≤
      (24 * (11586 * 22 * (normRest D.L.block + 4 * 10 ^ 18)) ^ 2 : ℤ) * len2 v := cast_le <| by
    have h := sum_le_card_nsmul univ _ _ fun z _ => crL_le D R hL hR v z
    rwa [card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, ← len2_intCast] at h
  revert h2
  cases D.L.block <;> intro h2
  · exact paid_of _ (3062728 * 10 ^ 77) (by exact_mod_cast Moulin.Engine.Hiding.Lengths.squared_51.1) (by norm_num)
      Moulin.Engine.Hiding.Lengths.squared_51.2 (by norm_num) (fun _ => one_dvd _) (fun _ => dvd_rfl) h1
      (fun v _ r => In_intCast dvd_rfl _) h2 (by norm_num [normRest])
  · exact paid_of _ (3004053 * 10 ^ 78) (by exact_mod_cast squared_51.1) (by norm_num) squared_51.2 (by norm_num)
      (fun _ => one_dvd _) (fun _ => dvd_rfl) h1 (fun v _ r => In_intCast dvd_rfl _) h2 (by norm_num [normRest])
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
theorem own_le (hL : D.L.Fits D.t) (x : FirstDraws G) (hx : Brief (D.phase x)) (l d : ℕ) :
    (co (D.weigh l d (ow D x) 0) 0).natAbs ≤ claimMargin D.L.block := by
  obtain ⟨dg, P, hdg, -, h⟩ := co_weigh D l d
  have h2 : ∑ k ∈ D.cts, (lenSq (D.phase x k) : ℝ) ≤ phaseTop D.L.block ^ 2 := by
    exact_mod_cast (brief_cts hL hx).trans (pow_le_pow_left₀ (phaseCap_pos _).le (phaseCap_le _) 2)
  have hb := pairs_bilin D hL (fun k => len (D.phase x k)) fun k => len (D.phase x k)
  simp only [len_sq, ← two_mul, ← mul_sum] at hb
  have hn : 0 ≤ ∑ k ∈ D.cts, (lenSq (D.phase x k) : ℝ) := sum_nonneg fun k _ => by exact_mod_cast lenSq_nonneg _
  have h3 : 2 * ∑ p ∈ D.pairs, len (D.phase x (D.pair p).1) * len (D.phase x (D.pair p).2) ≤
      normCap D.L.block * ∑ k ∈ D.cts, (lenSq (D.phase x k) : ℝ) :=
    (abs_le_of_sq_le_sq' (le_of_le_of_eq hb (by ring)) (mul_nonneg (normCap_pos _).le hn)).2
  have h4 : |((∑ p ∈ D.pairs, co (fold (dot (dg p) (ow D x p))) 0 : ℤ) : ℝ)| ≤
      11586 * 22 * ∑ p ∈ D.pairs, len (D.phase x (D.pair p).1) * len (D.phase x (D.pair p).2) := by
    rw [Int.cast_sum, mul_sum]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p _ => digits_le (hdg p) _ _)
  have h5 : co (fold 0) 0 = 0 := by rw [co_fold_zero, co_zero]
  simp only [h, Pi.zero_apply, mul_zero, h5, sum_const_zero, ite_self, add_zero]
  generalize ∑ p ∈ D.pairs, co (fold (dot (dg p) (ow D x p))) 0 = y at h4 ⊢
  have : |(y : ℝ)| ≤ claimMargin D.L.block := by
    revert h2 h3
    cases D.L.block <;> simp only [normCap, phaseTop, claimMargin] <;> push_cast <;> intro h2 h3 <;> linarith
  zify
  exact_mod_cast this
end MoulinBlock.Engine.Hiding
