import RangeKeys.Statement.FullFew
import RangeKeys.Proof.FewTop
import RangeKeys.Proof.FewRankQuantum
import RangeKeys.Proof.FullQuantum
import RangeKeys.Proof.Terms
import RangeKeys.Proof.AtRows
/-! # Few sessions, with identity keys -/
set_option exponentiation.threshold 1100
noncomputable section
namespace RangeKeys.Full
open Common Common.Hop ShortLived RangeKeys.Lists Classical Finset Function
variable {G : Setting} {E : Fin G.f ↪ Party G} {w m : ℕ}

theorem broken_split (hG : G.Fit E w) {Ev : Ending G → Prop} (hE : ∀ e, Ev e → e.Broken) (𝒜 : RangeKeys.Adversary G)
    (hm : ∀ i, Leaves (·.sigs.length ≤ m) (𝒜 i)) : RangeKeys.chance 𝒜 Ev ≤ outer 𝒜 m + (realGame G).chance 𝒜 := by
  refine le_trans ?_ (RangeKeys.Terms.outer_broken 𝒜 hG m hm)
  unfold RangeKeys.chance
  rw [lazy_map, lazy_map, ← mean_ind_true, ← mean_ind_true, mean_map, mean_map]
  exact ENNReal.toReal_mono (mean_ind_ne_top _ _) (mean_ind_mono _ fun e _ => hE e)
theorem unforgeableFew_of (H : Hops) (ranks : Ranks) (rc : RankCounts) : UnforgeableFew :=
  fun G X E w hG hX W eS μ fit 𝒜 n m u v Ev hE hA hN hv => by
  intro c
  let ℬ := Full.toBase E 𝒜
  let v' := v.under (max · 1) 0
  have hB : RangeKeys.Asks ℬ n m := Full.toBase_asks E hA
  have hvB : v'.Bounds RangeKeys.Move.isHash ℬ := Full.toBase_bounds (E := E) hA hv
  have a := broken_split hG hE ℬ hB.2
  have b := core_near_few H.reshares H.seals H.reads H.guards H.guesses H.counts G E w hG ℬ n m v' hB hvB
  have r := ranks G E w hG ℬ u (names_toBase E hN)
  have s : ∑ j ∈ range u, ShortLived.chance G.signer (toRank E ℬ j) ≤
      u * v'.set 2 (4 * G.L + 8 * m + 4 + G.extra w n m) G.L (G.L * μ) + latticeFew E ℬ u W eS := by
    refine (sum_le_sum fun j _ => H.one G.signer W eS μ fit _ m _ (rc G E w hG ℬ n m v' hB hvB j).2
      (rc G E w hG ℬ n m v' hB hvB j).1).trans (le_of_eq ?_)
    simp only [latticeFew, Rules.under, add_assoc, sum_add_distrib, sum_const, card_range, nsmul_eq_mul, one_mul]
    rfl
  have real : (realGame G).chance ℬ ≤ liftFew v' (G.extra w n m) (v'.collide 2 (G.extra w n m) (1 / 2 ^ 512) + v'.factor 1 (G.extra w n m) (2 ^ 512))
      (u * v'.set 2 (4 * G.L + 8 * m + 4 + G.extra w n m) G.L (G.L * μ) + latticeFew E ℬ u W eS) := by
    refine le_liftFew (chance_nonneg _ _) (b.trans (add_le_add (Real.sqrt_le_sqrt ?_) le_rfl))
    have := r.trans s
    linarith
  have base : RangeKeys.chance ℬ Ev ≤ outer ℬ m + liftFew v c (v.collide 2 c (1 / 2 ^ 512) + v.factor 1 c (2 ^ 512))
      (u * v.set 2 (4 * G.L + 8 * m + 4 + c) G.L (G.L * μ) + latticeFew E ℬ u W eS) := by
    refine a.trans (le_of_le_of_eq (add_le_add le_rfl real) ?_)
    simp only [c, liftFew, v', Rules.under, Gains.under, mul_zero, add_zero, max_self, show max 2 1 = 2 from rfl]
  have nb := near_few (Ev := Ev) hG hX hA hv.1
  refine le_liftFew ENNReal.toReal_nonneg (nb.trans (add_le_add (Real.sqrt_le_sqrt ?_) le_rfl))
  simp only [add_zero]; linarith
theorem classicallyFew_of (H : Hops) (ranks : Ranks) (rc : RankCounts) : ClassicallyFew :=
  fun G X E w hG hX W eS μ fit 𝒜 k n m u Ev hE hA hN hk => by
  intro c
  have hv := (rulesMeet _ _ _ _ _).1 𝒜 k hk
  let ℬ := Full.toBase E 𝒜
  let v' := (Rules.counted k).under (max · 1) 0
  have hB : RangeKeys.Asks ℬ n m := Full.toBase_asks E hA
  have hvB : v'.Bounds RangeKeys.Move.isHash ℬ := Full.toBase_bounds (E := E) hA hv
  have a := broken_split hG hE ℬ hB.2
  have b := core_near_few H.reshares H.seals H.reads H.guards H.guesses H.counts G E w hG ℬ n m v' hB hvB
  have r := ranks G E w hG ℬ u (names_toBase E hN)
  have s : ∑ j ∈ range u, ShortLived.chance G.signer (toRank E ℬ j) ≤
      u * v'.set 2 (4 * G.L + 8 * m + 4 + G.extra w n m) G.L (G.L * μ) + latticeFew E ℬ u W eS := by
    refine (sum_le_sum fun j _ => H.one G.signer W eS μ fit _ m _ (rc G E w hG ℬ n m v' hB hvB j).2
      (rc G E w hG ℬ n m v' hB hvB j).1).trans (le_of_eq ?_)
    simp only [latticeFew, Rules.under, add_assoc, sum_add_distrib, sum_const, card_range, nsmul_eq_mul, one_mul]
    rfl
  have nb := near_few (Ev := Ev) hG hX hA hv.1
  have s0 : 0 ≤ ∑ τ, ShortLived.chance G.signer (toOne E ℬ τ) := sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  have c0 : 0 ≤ RangeKeys.chance ℬ Ev := ENNReal.toReal_nonneg
  simp only [v', Rules.under, Gains.under, Rules.counted, Gains.counted, mul_zero, add_zero, max_self, show max 2 1 = 2 from rfl,
    Nat.cast_one, one_mul, Nat.cast_ofNat, Nat.cast_pow, Nat.cast_add, Nat.cast_mul, Nat.cast_zero] at b s nb
  have pair (j : ℕ) : (0 : ℝ) ≤ j * (j - 1) := by rcases j with _ | j <;> simp; positivity
  have n1 := pair (2 * k + G.extra w n m); have n2 := pair (k + G.extra w n m)
  push_cast at n1 n2
  have k0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have e0 : (0 : ℝ) ≤ G.extra w n m := Nat.cast_nonneg _
  have q0 : (0 : ℝ) < (q : ℝ) ^ 17 := by norm_num [q]
  have m1 : 0 ≤ (2 * (k : ℝ) + G.extra w n m) * (2 * k + G.extra w n m - 1) / 2 * (1 / 2 ^ 512) :=
    mul_nonneg (div_nonneg n1 (by norm_num)) (by positivity)
  have m2 : 0 ≤ ((k : ℝ) + G.extra w n m) * (k + G.extra w n m - 1) / 2 / 2 ^ 512 := div_nonneg (div_nonneg n2 (by norm_num)) (by positivity)
  have m3 : 0 ≤ ((k : ℝ) + G.extra w n m) * (1 / (q : ℝ) ^ 17) := by positivity
  have m4 : 0 ≤ (k : ℝ) * (1 / (q : ℝ) ^ 17) := by positivity
  rw [Real.sqrt_le_sqrt_iff (by linarith)] at b
  rw [Real.sqrt_le_sqrt_iff (by linarith)] at nb
  have t1 : (2 * k + G.extra w n m) * (2 * k + G.extra w n m - 1) / 2 * (1 / 2 ^ 512) +
      (k + G.extra w n m) * (k + G.extra w n m - 1) / 2 / 2 ^ 512 ≤ c ^ 2 / (2 : ℝ) ^ 512 := by
    rw [mul_one_div, ← add_div]; refine div_le_div_of_nonneg_right ?_ (by positivity)
    simp only [c]; nlinarith
  have t2 : ((k : ℝ) + G.extra w n m) * (1 / (q : ℝ) ^ 17) + k * (1 / (q : ℝ) ^ 17) ≤ 2 * c / (q : ℝ) ^ 17 := by
    rw [mul_one_div, mul_one_div, ← add_div]; refine div_le_div_of_nonneg_right ?_ q0.le
    simp only [c]; linarith
  have t3 : (u : ℝ) * ((2 * k + (4 * G.L + 8 * m + 4 + G.extra w n m)) * (G.L * μ)) =
      u * G.L * (c + 4 * G.L + 8 * m + 4) * μ := by simp only [c]; ring
  linarith
theorem atRowsFew_of (hC : ClassicallyFew) : AtRowsFew := by
  intro G X E w hG hX r hr 𝒜 k n m u Ev hE hA hN hk hU hc
  obtain ⟨fit, -, -, fac⟩ := Rows.rowsFit r hr.1 G.L
  rw [← hr.signer] at fit fac
  have h := hC G X E w hG hX _ _ _ fit 𝒜 k n m u Ev hE hA hN hk
  have l : latticeFew E (toBase E 𝒜) u r.widths (1 / 2 ^ 77) ≤ 1.004 * stockFew E (toBase E 𝒜) u r.widths := by
    refine le_of_le_of_eq ?_ (mul_sum ..).symm
    exact sum_le_sum fun τ _ => Rows.lattice_le (fac hr.2.2.2.2.2.2) _ (Rows.stmsis_nonneg _)
  have m1 : m ≤ G.extra w n m := by unfold Setting.extra; nlinarith [Nat.zero_le (2 * G.N * G.Λ + G.N * w), Nat.zero_le n]
  have c0 : (2 * k + G.extra w n m : ℝ) ≤ 2 ^ 130 := by exact_mod_cast hc
  have c1 : (m : ℝ) ≤ 2 ^ 130 := by exact_mod_cast m1.trans ((Nat.le_add_left _ _).trans hc)
  have c2 : (G.L : ℝ) ≤ 4640 := by exact_mod_cast hr.2.2.2.2.2.2.trans (Rows.cap_le r hr.1)
  have c3 : (u : ℝ) ≤ 2 ^ 40 := by exact_mod_cast hU
  have t1 : (2 * k + G.extra w n m : ℝ) ^ 2 / 2 ^ 512 ≤ (2 ^ 130) ^ 2 / 2 ^ 512 := by gcongr
  have t2 : 2 * (2 * k + G.extra w n m : ℝ) / (q : ℝ) ^ 17 ≤ 2 * 2 ^ 130 / (q : ℝ) ^ 17 := by gcongr
  have t3 : (u : ℝ) * G.L * ((2 * k + G.extra w n m : ℝ) + 4 * G.L + 8 * m + 4) * (16 / 2 ^ 1000) ≤
      2 ^ 40 * 4640 * (2 ^ 130 + 4 * 4640 + 8 * 2 ^ 130 + 4) * (16 / 2 ^ 1000) := by gcongr
  have t4 : ((2 : ℝ) ^ 130) ^ 2 / 2 ^ 512 + 2 * 2 ^ 130 / (q : ℝ) ^ 17 +
      2 ^ 40 * 4640 * (2 ^ 130 + 4 * 4640 + 8 * 2 ^ 130 + 4) * (16 / 2 ^ 1000) ≤ 1 / 2 ^ 249 := by norm_num [q]
  simp only at h
  linarith
theorem solversFew : SolversFew := fun _ _ E _ hG W m j =>
  ⟨fun _ _ h => rank_cut (toBase_asks E h).2 j, after_of E (rank_key hG W m j), after_of E (rank_sis hG W m j)⟩
end RangeKeys.Full
