import RangeKeys.Proof.FewNames
import RangeKeys.Proof.FewCore
import RangeKeys.Proof.ListsInner
/-! # Few sessions among many names: the hops with no term for the number of names -/
set_option exponentiation.threshold 1100
noncomputable section
namespace RangeKeys.Lists
open Common Common.Hop ShortLived Classical Finset Function
variable {G : Setting} {X : Full.Dealing G} {E : Fin G.f ↪ Party G} {w n m : ℕ}

theorem near_few {Ev : Ending G → Prop} (hG : G.Fit E w) (hX : X.Fit) {𝒜 : Full.Adversary G X} {v : Gains} (hA : Full.Asks 𝒜 n m)
    (hv : v.Bounds Full.Move.isHash 𝒜) :
    √(Full.chance 𝒜 Ev) ≤ √(RangeKeys.chance (Full.toBase E 𝒜) Ev + v.hideE 1 0 (1 / q ^ 17)) + v.hideX 1 0 (1 / q ^ 17) := by
  have b := (Hop.passes _ _ _ _ _ _ _ _ _ _ _ _ (Full.seeding_profile (Ev := Ev) E)).1 ⟨((0, 0), Classical.arbitrary _), .empty, ∅⟩ 𝒜 v 0
    (Full.seeding_own E hA.1) hv
  have k := Hop.keysApart Op (Label G) (Label G) (fun _ => X.Bits × Op) Eq (Full.drawLaw X) ((Full.seeding E X Ev).run 𝒜)
    (v.under (max · 1) 0) (fun _ _ _ a b => a.trans b.symm) (by convert b using 2 with x; cases x <;> rfl)
  have a := Full.late_le (E := E) (Ev := Ev) hX 𝒜
  simp only [Near, Gains.under, card_op, Nat.cast_one, max_self, mul_zero, add_zero] at k
  exact (Real.sqrt_le_sqrt (Full.chance_early hG 𝒜)).trans (k.trans (add_le_add (Real.sqrt_le_sqrt (by linarith)) le_rfl))
theorem le_liftFew {v : Rules} {c : ℕ} {y x z : ℝ} (hz : 0 ≤ z)
    (h : √z ≤ √(x + y + v.hideE 1 c (1 / q ^ 17)) + v.hideX 1 c (1 / q ^ 17)) : z ≤ liftFew v c y x := by
  rw [← Real.sq_sqrt hz]; unfold liftFew; exact pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
theorem few_of (H : Hops) (ranks : Ranks) (rc : RankCounts) : FewSessions := fun G X E w hG hX W eS μ fit 𝒜 n m u v hA hN hv => by
  let ℬ := Full.toBase E 𝒜
  let v' := v.under (max · 1) 0
  have hB : RangeKeys.Asks ℬ n m := Full.toBase_asks E hA
  have hvB : v'.Bounds RangeKeys.Move.isHash ℬ := Full.toBase_bounds (E := E) hA hv
  have a := session_split ℬ hB.2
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
  have base : RangeKeys.chance ℬ InSession ≤ innerFew E ℬ u W eS μ w n m v := by
    refine a.trans (le_of_le_of_eq (add_le_add le_rfl real) ?_)
    simp only [innerFew, twiceLift, liftFew, v', Rules.under, Gains.under, mul_zero, add_zero, max_self, show max 2 1 = 2 from rfl]
  have nb := near_few (Ev := InSession) hG hX hA hv.1
  refine le_liftFew ENNReal.toReal_nonneg (nb.trans (add_le_add (Real.sqrt_le_sqrt ?_) le_rfl))
  simp only [add_zero]; linarith
theorem few_gains (H : Hops) (ranks : Ranks) (rc : RankCounts) (G : Setting) (X : Full.Dealing G) (E w) (hG : G.Fit E w) (hX : X.Fit)
    (W eS μ) (fit : G.signer.Fit W eS μ) (𝒜 : Full.Adversary G X) (k n m u : ℕ) (hA : Full.Asks 𝒜 n m)
    (hN : ∀ i, Names askedFull (𝒜 i) u) (hv : (Rules.counted k).Bounds Full.Move.isHash 𝒜) : let c : ℝ := 2 * k + G.extra w n m
    Full.chance 𝒜 InSession ≤ (if m ≤ 1 then 0 else World.rom.msis65 (toMsis (Full.toBase E 𝒜))) + latticeFew E (Full.toBase E 𝒜) u W eS
      + c ^ 2 / 2 ^ 512 + 2 * c / q ^ 17 + u * G.L * (c + 4 * G.L + 8 * m + 4) * μ := by
  intro c
  let ℬ := Full.toBase E 𝒜
  let v' := (Rules.counted k).under (max · 1) 0
  have hB : RangeKeys.Asks ℬ n m := Full.toBase_asks E hA
  have hvB : v'.Bounds RangeKeys.Move.isHash ℬ := Full.toBase_bounds (E := E) hA hv
  have a := session_split ℬ hB.2
  have b := core_near_few H.reshares H.seals H.reads H.guards H.guesses H.counts G E w hG ℬ n m v' hB hvB
  have r := ranks G E w hG ℬ u (names_toBase E hN)
  have s : ∑ j ∈ range u, ShortLived.chance G.signer (toRank E ℬ j) ≤
      u * v'.set 2 (4 * G.L + 8 * m + 4 + G.extra w n m) G.L (G.L * μ) + latticeFew E ℬ u W eS := by
    refine (sum_le_sum fun j _ => H.one G.signer W eS μ fit _ m _ (rc G E w hG ℬ n m v' hB hvB j).2
      (rc G E w hG ℬ n m v' hB hvB j).1).trans (le_of_eq ?_)
    simp only [latticeFew, Rules.under, add_assoc, sum_add_distrib, sum_const, card_range, nsmul_eq_mul, one_mul]
    rfl
  have nb := near_few (Ev := InSession) hG hX hA hv.1
  have s0 : 0 ≤ ∑ τ, ShortLived.chance G.signer (toOne E ℬ τ) := sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  have c0 : 0 ≤ RangeKeys.chance ℬ InSession := ENNReal.toReal_nonneg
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
  simp only [twiceLift] at a
  linarith
theorem few_counted (H : Hops) (ranks : Ranks) (rc : RankCounts) : FewClassically := fun G X E w hG hX W eS μ fit 𝒜 k n m u hA hN hk =>
  few_gains H ranks rc G X E w hG hX W eS μ fit 𝒜 k n m u hA hN ((rulesMeet _ _ _ _ _).1 𝒜 k hk)
end RangeKeys.Lists
