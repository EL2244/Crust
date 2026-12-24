import DealtWrap.Protocol.Statement
import DealtWrap.Protocol.Proof.Algebra
import Common.Tools.RingSlots
import Gyre.Async.Proof.Binding.Norm
import Gyre.Online.Proof.RateFail
import Gyre.Online.Corollary
/-! # A second short key is rare, and the sizes of the fields -/
noncomputable section
namespace DealtWrap.Protocol
open Common Finset Classical Function
open Common.Slots (zeros reach add_app)
open scoped ENNReal

/-- A nonzero vector with coefficients of size at most 8 vanishes at 77 roots at most. -/
theorem zeros_le {d : Vec 5 ℤ} (hd : ∀ i, |d i| ≤ 8) (ne : d ≠ 0) : #(zeros (modq d)) ≤ 77 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 ne
  have := Gyre.Async.Base.Bind.pow_le_of_vanish (a := Slots.elt d i.divNat) (S := zeros (modq d)) (w := 16384)
    (fun e => hi ((congrArg d (Negacyclic.pair_div_mod i)).symm.trans (congrFun e i.modNat)))
    (fun k hk => (mem_filter.1 hk).2 i.divNat)
    ((sum_le_card_nsmul _ _ 64 fun k _ => by
      have := hd (finProdFinEquiv (i.divNat, k))
      exact (sq_abs _).symm.trans_le ((pow_le_pow_left₀ (abs_nonneg _) this 2).trans (by norm_num))).trans (by simp))
  by_contra n
  exact absurd ((Nat.pow_le_pow_right (by norm_num [q]) (show 78 ≤ _ by omega)).trans this) (by decide +kernel)

theorem short_rate (c : Fq) : mean (unif Fq) (fun a => ind ((c + a).valMinAbs.natAbs ≤ 4)) ≤ (9 : ℕ) / (q : ℕ) := by
  refine (mean_unif_equiv (Equiv.addLeft c) fun a => ind (a.valMinAbs.natAbs ≤ 4)).trans_le ?_
  refine (mean_unif_set {a : Fq | a.valMinAbs.natAbs ≤ 4} 9 ?_).trans_eq (by rw [ZMod.card])
  refine (Set.encard_le_encard (t := ((Icc (-4 : ℤ) 4).image (Int.cast : ℤ → Fq) : Finset Fq)) fun a ha => ?_).trans ?_
  · exact mem_coe.2 (mem_image.2 ⟨a.valMinAbs, mem_Icc.2 (by have : a.valMinAbs.natAbs ≤ 4 := ha; omega), by simp⟩)
  · rw [Set.encard_coe_eq_coe_finsetCard]
    exact_mod_cast card_image_le.trans (by decide)

/-- The places that the count reads. -/
def Counted (k : Fin (6 * 256)) : Prop := k.val < 512 ∧ 77 ≤ k.val % 256
instance : DecidablePred Counted := fun _ => instDecidableAnd
theorem one_vector (c : Vec 6 Fq) {v : Vec 5 Fq} (hv : #(zeros v) ≤ 77) :
    mean (unif Mat) (fun A => ind (∀ k, Counted k → ((c + A.app v) k).valMinAbs.natAbs ≤ 4)) ≤ ((9 : ℕ) / (q : ℕ)) ^ 358 := by
  choose B hB using reach v
  calc _ = mean (unif (Vec 6 Fq)) fun x => mean (unif Mat) fun A =>
        ind (∀ k, Counted k → ((c + A.app v) k + x k).valMinAbs.natAbs ≤ 4) := by
        refine (mean_const _ _).symm.trans (congrArg _ (funext fun x => ?_))
        rw [← mean_unif_equiv (Equiv.addRight (B x))]
        refine congrArg _ (funext fun A => ind_congr (forall₂_congr fun k hk => ?_))
        rw [Equiv.coe_addRight, add_app, ← add_assoc, Pi.add_apply _ ((B x).app v), hB x k (hv.trans hk.2)]
    _ ≤ _ := by
      rw [mean_comm]
      refine mean_le _ fun A _ => ?_
      rw [unif_pi, Gyre.Online.mean_each_all _ fun k a => Counted k → ((c + A.app v) k + a).valMinAbs.natAbs ≤ 4,
        ← show #{k | Counted k} = 358 by decide +kernel, ← prod_const, prod_filter]
      refine prod_le_prod' fun k _ => ?_
      split_ifs with h
      · simpa only [h, true_imp_iff] using short_rate _
      · exact mean_ind_le_one _ _

theorem secondRare : SecondRare := by
  intro s h1 h2
  let lift (e : Vec 5 (Fin 9)) : Vec 5 ℤ := fun i => (e i).val - 4
  obtain ⟨U, hU, c⟩ : ∃ U : Finset (Vec 5 (Fin 9)), (∀ e, e ∈ U) ∧ #U = 9 ^ 1280 :=
    ⟨univ, mem_univ, (Fintype.card_fun ..).trans (congrArg₂ _ (Fintype.card_fin _) (Fintype.card_fin _))⟩
  calc _ = mean (unif Mat) fun A => ind (Second A s) := (mean_ind _ _).symm
    _ ≤ mean (unif Mat) fun A => ind (∃ e ∈ U, s.1 - lift e ≠ 0 ∧
        ∀ k, Counted k → ((modq s.2 + A.app (modq (s.1 - lift e))) k).valMinAbs.natAbs ≤ 4) := by
        refine mean_mono _ fun A _ => ind_mono ?_
        rintro ⟨s', ne, h⟩
        have b (i) : (s' i).valMinAbs.natAbs ≤ 4 := h (.inl i)
        obtain ⟨e', e⟩ : ∃ e', modq (lift e') = s' := ⟨fun i => ⟨((s' i).valMinAbs + 4).toNat, by have := b i; omega⟩, funext fun i => by
          have := b i
          simp only [modq, lift]
          rw [Int.toNat_of_nonneg (by omega), add_sub_cancel_right, ZMod.coe_valMinAbs]⟩
        refine ⟨e', hU e', fun z => ne (e.symm.trans (congrArg modq (sub_eq_zero.1 z).symm)), fun k hk => ?_⟩
        have := h (.inr ⟨k.val, hk.1⟩)
        rw [modq_sub, e, app_sub]
        have q' : modq s.2 + (A.app (modq s.1) - A.app s') = image A s - A.app s' := by rw [Common.image]; abel
        rw [q']
        exact this
    _ ≤ ∑ e ∈ U, ((9 : ℕ) / (q : ℕ) : ℝ≥0∞) ^ 358 := by
        refine (mean_ind_exists_le ..).trans (sum_le_sum fun e _ => ?_)
        by_cases z : s.1 - lift e = 0
        · exact (mean_le _ fun A _ => (ind_neg fun h => h.1 z).le).trans zero_le
        · refine (mean_mono _ fun A _ => ind_mono And.right).trans (one_vector _ (zeros_le (fun i => ?_) z))
          have := abs_le.1 (size_le_iff_abs.1 h1 i)
          have := (e i).2
          simp only [Pi.sub_apply, lift]
          rw [abs_le]; push_cast at *; omega
    _ < _ := by
        have n : 9 ^ 1280 * 9 ^ 358 * 2 ^ 3000 < q ^ 358 := by decide +kernel
        rw [sum_const, c, nsmul_eq_mul, div_eq_mul_inv, mul_pow, ← mul_assoc, ← ENNReal.inv_pow, ← ENNReal.inv_pow,
          ← Nat.cast_pow, ← Nat.cast_mul, ← Nat.cast_pow, ← div_eq_mul_inv,
          ENNReal.div_lt_iff (.inl (Nat.cast_ne_zero.2 (Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) n)))) (.inl (ENNReal.natCast_ne_top _)),
          ← ENNReal.div_eq_inv_mul, ENNReal.lt_div_iff_mul_lt (.inl (pow_ne_zero _ two_ne_zero)) (.inl (ENNReal.pow_ne_top (by simp)))]
        generalize 9 ^ 1280 * 9 ^ 358 = x at n
        generalize q ^ 358 = y at n
        have := (Nat.cast_lt (α := ℝ≥0∞)).2 n
        rwa [Nat.cast_mul, Nat.cast_pow] at this

theorem secondMean : SecondMean := by
  unfold SecondMean second
  rw [expect_comm, expect_congr rfl fun rho _ => Gyre.Online.expect_seed
    (fun A => (Stock.key.toOuterMeasure {s | Second A s}).toReal) rho, expect_const univ_nonempty]
  have h : mean (unif Mat) (fun A => Stock.key.toOuterMeasure {s | Second A s}) ≤ 2⁻¹ ^ 3000 := by
    simp only [← mean_ind]
    rw [mean_comm]
    exact mean_le _ fun s hs => (mean_ind _ _).trans_le (secondRare s (Stock.key_short hs).1 (Stock.key_short hs).2).le
  have := ENNReal.toReal_mono (ENNReal.pow_ne_top (by simp)) h
  rwa [mean_unif, ENNReal.toReal_div, ENNReal.toReal_sum fun _ _ => event_ne_top _ _, ENNReal.toReal_natCast, ← card_univ,
    ← expect_eq_sum_div_card, ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat, inv_pow, ← one_div] at this

theorem sizes : Sizes := by
  refine ⟨by norm_num [q], ?_, primeM.out⟩
  have n : 2 ^ 21999 < (M ^ 11) ^ 100 := by decide +kernel
  refine lt_of_pow_lt_pow_left₀ 100 (by positivity) ?_
  rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two, show (219.99 : ℝ) * (100 : ℕ) = (21999 : ℕ) by norm_num, Real.rpow_natCast]
  have := (Nat.cast_lt (α := ℝ)).2 n
  rwa [Nat.cast_pow, Nat.cast_pow, Nat.cast_pow] at this
end DealtWrap.Protocol
