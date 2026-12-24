import Pingo.Scores.Proof.Exact
import Pingo.Coin.Proof.Window
import JointTest.Proof.Steering
import Common.Smoothing.Proof.Image

/-! # Pingo meets the premises of the game on attempts -/
noncomputable section
namespace Pingo.Scores.Proof
open MeasureTheory Finset Classical JointTest JointTest.Proof Pingo.Coin Pingo.Relation
open Common
open scoped ENNReal

theorem indep_map {ι α β : Type} [Fintype ι] (p : ι → PMF α) (f : α → β) :
    indep (fun i => (p i).map f) = (indep p).map fun a i => f (a i) := by
  ext b
  simp only [indep_apply, PMF.map_apply]
  rw [← tsum_pi_prod]
  refine tsum_congr fun a => ?_
  split_ifs with h
  · exact prod_congr rfl fun i _ => if_pos (congrFun h i)
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 h
    exact prod_eq_zero (mem_univ i) (if_neg hi)

section
variable {d m : ℕ} {H W : Type} [Fintype H] [Finite W] {I : Images d W} {η B : ℝ} {P : H → Glaze.Party d m}
  {μ : H → Measure (Glaze.Vec (m + 1))} [∀ i, IsProbabilityMeasure (μ i)]

theorem attempt_fixed (h1 : η < 1) (h : AllHonest I η B P fun _ i => (P i).chal) : attempt I P (fun _ i => (P i).chal) μ =
    (indep fun i => signer I (P i) (μ i)).map fun x => (fun i => (x i).1, fun i => (x i).2) := by
  ext ⟨y, n⟩
  rw [attempt_apply h1 h]
  exact ((map_equiv_apply (Equiv.arrowProdEquivProdArrow H (fun _ => Fin d → ℤ) fun _ => ℤ) _ (y, n)).trans (indep_apply _ _)).symm

end

theorem evenMass_eq (A : Mat) (w : Vec 6 Fq) : evenMass (images A) w = inside w := by
  rw [inside_eq A (good_nonempty A), PMF.uniformOfFinset_apply, evenMass]

variable {Γ : Family} {C : Finset (Party Γ)} {A : Team Γ} {e : Party Γ → Option Early} {ω : Party Γ → Γ.tw.W} {c : Challenge}

theorem provable_finite (j : Party Γ) : (provable e ω c j).Finite := by
  unfold provable; split_ifs
  exacts [Set.finite_empty, (Relation.confined _ _ _ _ _).1]

theorem between {n : Party Γ → ℤ} (h : ∀ j ∈ A.1 ∩ C, n j ∈ provable e ω c j) :
    bottom C A e ω c ≤ ∑ j ∈ A.1 ∩ C, n j ∧ ∑ j ∈ A.1 ∩ C, n j ≤ top C A e ω c :=
  ⟨sum_le_sum fun j hj => csInf_le (provable_finite j).bddBelow (h j hj),
    sum_le_sum fun j hj => le_csSup (provable_finite j).bddAbove (h j hj)⟩

theorem tsum_tilt : tsum (tilt C A e c) = 1 + mean (unif (Party Γ → Γ.tw.W)) fun ω => ∑' v, lackAt C A e ω c v := by
  rw [ENNReal.tsum_prod', ← mean_const (unif (Party Γ → Γ.tw.W)) 1, ← mean_add, mean]
  exact tsum_congr fun ω => by simp only [tilt, ENNReal.tsum_mul_left, ENNReal.tsum_add, PMF.tsum_coe]

theorem total_eq (h : Handed Γ) (some : 0 < Γ.row.active) (A : Team Γ) :
    (test Γ C h some).total A = flaggedTotal Γ.row (honest C A) := ext_mean fun g => by
  simp only [flaggedTotal, mean_bind', mean_pure']
  exact mean_comm _ _ _

theorem cut_ge : 1 ≤ cutFactor * (1 + 2⁻¹ ^ 110) := bounded_nonneg (μ := latent' 257 (.refl _ _) 0) (latentFloor.2 _ _)
theorem smooth_ge : 1 ≤ smoothFactor (1 / 2 ^ 110) := by rw [smoothFactor, one_le_div (by norm_num)]; norm_num

theorem meets : Meets := by
  rintro ⟨r, places, tw, draws, X, deal, rules⟩ C h some Z α t hr (rfl : draws = exact r tw) hC hZ a2 a28 ht lacks tails
  let Γ : Family := ⟨r, places, tw, exact r tw, X, deal, rules⟩
  change (test Γ C h some).Meets (Good Γ C h) (figures r Z α t)
  obtain ⟨-, -, fa, a17, -⟩ := row_facts r hr
  obtain ⟨v1, v2⟩ := variances_ge hr
  have h1 : (1 / 2 ^ 110 : ℝ) < 1 := by norm_num
  have k1 := one_le_mul_of_one_le_of_one_le cut_ge smooth_ge
  have card : ∀ A : Team Γ, #(A.1 \ C) ≤ r.active := fun A => (card_le_card sdiff_subset).trans_eq A.2
  -- the signers of an attempt
  let P (κ : Dealt Γ) (A : Team Γ) (c : ↥(A.1 \ C) → Chal) (i : ↥(A.1 \ C)) := (κ.2 i A.1).party r (c i)
  let μ (A : Team Γ) (s : ↥(A.1 \ C) → tw.W) (i : ↥(A.1 \ C)) := latent' 257 (tw.turn (s i)) (tw.shift (s i))
  have hb : ∀ A s i, Bounded (cutFactor * (1 + 2⁻¹ ^ 110)) (μ A s i) := fun A s i => latentFloor.2 _ _
  have hon : ∀ κ k, Good Γ C h κ k → ∀ A c, (∀ i, Fit (c i)) →
      AllHonest (images k.1.2) (1 / 2 ^ 110) (dev r) (P κ A c) fun _ i => (P κ A c i).chal := fun κ k g A c hc _ i =>
    ⟨rfl, honest_of hr g.2 (g.1.passes A i (mem_sdiff.1 i.2).1) (hc i)⟩
  have joint : ∀ κ k, Good Γ C h κ k → ∀ A s c, (∀ i, Fit (c i)) → (test Γ C h some).joint κ k A s c =
      (withCoin r (attempt (images k.1.2) (P κ A c) (fun _ i => (P κ A c i).chal) (μ A s))).map
        fun x => (fun i => parts (x.1 i), x.2) := fun κ k g A s c hc => by
    haveI := fun i => (hb A s i).1
    have both : ∀ i : ↥(A.1 \ C), (do
        let d ← (test Γ C h some).draw κ k A i (s i)
        pure (d.2, (← (test Γ C h some).score κ k A i d.1 (c i)).1) : PMF _) =
        (signer (images k.1.2) (P κ A c i) (μ A s i)).map fun z => (parts z.1, z.2) := fun i => ext_mean fun φ => by
      simp only [mean_bind', mean_pure', mean_map', mean_map]
      exact mean_both h1 (hon κ k g A c hc (fun _ => 0) i).2 (s i) fun y n => φ (parts y, n)
    rw [Test.joint, funext both, indep_map, attempt_fixed h1 (hon κ k g A c hc)]
    exact ext_mean fun φ => by simp only [withCoin, mean_bind', mean_pure', mean_map]; rfl
  refine ⟨⟨k1, hZ, one_lt_two.trans_le a2, Real.one_le_exp (by positivity), ht, by simp [figures], by norm_num [figures],
    Real.le_sqrt_of_sq_le (by linarith), Real.le_sqrt_of_sq_le (by linarith)⟩, fun A => ⟨?_, card A⟩, fun κ k g A => g.1.rests A,
    fun κ k g => Smoothing.Even.mono g.2 ?_ ?_, fun κ k g A i hi s w => ?_, fun κ k g A s c hc w v => ?_, fun κ k g A s c hc => ?_,
    fun A e c hc => ?_, fun A e c hc ω v => ?_⟩
  · refine card_pos.1 (lt_of_lt_of_le ?_ (le_card_sdiff C A.1))
    rw [A.2]; exact Nat.sub_pos_of_lt (hC.trans_lt fa)
  · rw [le_div_iff₀ (by positivity)]
    refine Real.le_sqrt_of_sq_le ?_
    rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]; linarith
  · rw [le_div_iff₀ (by positivity)]
    refine Real.le_sqrt_of_sq_le ?_
    rw [mul_pow, Real.sq_sqrt (by norm_num)]; linarith
  · -- the image
    have z := honest_zero hr g.2 (g.1.passes A i (mem_sdiff.1 hi).1)
    haveI := (latentFloor.2 (tw.turn s) (tw.shift s)).1
    rw [← mean_ind_eq]
    simp only [mean_bind', mean_pure', mean_map]
    refine (mean_drawn h1 z.2.1 z.2.2 s fun y => ind (image k.1.2 (parts y) = w)).trans_le ?_
    refine (lintegral_mono fun g => ?_).trans ((lintegral_const _).trans_le (by rw [measure_univ, mul_one]))
    have f := (JointTest.Proof.imageFlat _ _ _ _ _ _ g (good_nonempty k.1.2) h1 z.2.1 z.2.2).1 w
    rw [← mean_ind_eq, mean_map, ← inside_eq] at f
    exact f.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_mul_of_one_le_left (zero_le_one.trans smooth_ge) cut_ge)) _)
  · -- images and the sum
    haveI := fun i => (hb A s i).1
    rw [joint κ k g A s c hc, PMF.map_comp, total_eq, ← Fintype.card_coe]
    simp only [← evenMass_eq k.1.2]
    exact (shown _ _ _ _ _ _ _ _ _ _ _ r h1 (hon κ k g A c hc) (hb A s)).2.1 w v
  · -- a release
    haveI := fun i => (hb A s i).1
    have hh := hon κ k g A (fun _ => c) fun _ => hc
    obtain ⟨Ξ, small, mass⟩ := release _ _ _ _ _ _ _ _ _ (by norm_num) (by
      rw [Fintype.card_coe]; exact ((card A).trans a17).trans (by norm_num)) hh
    let E : (↥(A.1 \ C) → Nonce) ≃ (↥(A.1 \ C) → Pair) := Equiv.piCongrRight fun _ => partsEquiv ℤ
    have Q : ∀ w, (test Γ C h some).onCosets κ k A c w =
        (released (images k.1.2) (P κ A fun _ => c) (fun _ i => (P κ A (fun _ => c) i).chal) w).map E := fun w => by
      rw [Test.onCosets, released]
      exact (congrArg indep (funext fun i : ↥(A.1 \ C) => (onCoset_pairs hr k.1.2 (κ.2 i A.1) c (w i)).symm)).trans (indep_map _ _)
    refine ⟨fun y v => .ofReal (Ξ (E.symm y) v), fun w v => ?_, fun y v => ?_⟩
    · rw [Q, mean_map]
      simp only [Equiv.symm_apply_apply]
      exact (small w v).2.2.2 α a2 a28
    · obtain ⟨y, rfl⟩ := E.surjective y
      intro w
      have e := map_equiv_apply (E.prodCongr (Equiv.refl (ℤ × Bool))) (withCoin r (attempt (images k.1.2) (P κ A fun _ => c)
        (fun _ i => (P κ A (fun _ => c) i).chal) (μ A s))) (E y, v, true)
      rw [joint κ k g A s _ fun _ => hc, Q, map_equiv_apply, ← Fintype.card_coe]
      simp only [Equiv.prodCongr_symm, Equiv.prodCongr_apply, Prod.map_apply, Equiv.symm_apply_apply, Equiv.refl_symm,
        Equiv.refl_apply] at e ⊢
      refine e.trans_le ?_
      simp only [← evenMass_eq k.1.2]
      exact mass _ _ r (hb A s) y v
  · -- the tail
    refine le_trans (mean_mono _ fun ω _ => ?_) (tails A e c hc)
    rw [total_eq]
    simp only [flaggedTotal, Row.flagged, flagged, mean_bind', mean_pure', mean_map]
    refine mean_mono _ fun n _ => mean_le _ fun b _ => ind_mono fun ⟨⟨π, hπ, win⟩, no⟩ => ⟨fun j hj => ⟨_, hπ j hj⟩, fun small => no ?_⟩
    obtain ⟨lo, hi⟩ := between hπ
    have u1 := abs_le.1 (Coin.Proof.units_le small.1)
    have u2 := abs_le.1 (Coin.Proof.units_le small.2)
    rw [add_assoc] at win
    obtain ⟨f, val⟩ := Coin.Proof.window_int (r := Γ.row) (Coin.Proof.apart_of (Coin.Proof.rowValues r hr) (Coin.Proof.rowSizes.2 r hr)) b (x := n + ∑ j ∈ A.1 ∩ C, π j) (by omega) (by omega) win
    obtain ⟨w0, w1⟩ := win
    have w0' := (Nat.cast_le (α := ℤ)).2 w0; have w1' := (Nat.cast_lt (α := ℤ)).2 w1
    simp only [Row.coin] at val
    rw [val] at w0' w1'
    exact ⟨decide_eq_true f, fun j hj => ⟨_, hπ j hj⟩, by omega, by omega⟩
  · -- the tilted draw
    have s1 : tsum (tilt C A e c) ≤ .ofReal Z := by
      rw [tsum_tilt, show Z = 1 + (Z - 1) by ring, ENNReal.ofReal_add zero_le_one (sub_nonneg.2 hZ), ENNReal.ofReal_one]
      exact add_le_add_right (lacks A e c hc) 1
    have s0 : tsum (tilt C A e c) ≠ 0 := by rw [tsum_tilt]; simp
    have st := ne_top_of_le_ne_top ENNReal.ofReal_ne_top s1
    have key : tilt C A e c (ω, v) ≤ .ofReal Z * (test Γ C h some).tilted A e c (ω, v) := by
      have : (test Γ C h some).tilted A e c = .normalize _ s0 st := dif_pos (And.intro s0 st)
      rw [this, PMF.normalize_apply, mul_left_comm]
      refine le_mul_of_one_le_right' ?_
      rw [← ENNReal.mul_inv_cancel s0 st]; exact mul_le_mul_left s1 _
    refine ⟨le_trans ?_ key, fun safe => le_trans ?_ key⟩
    · rw [total_eq, map_fst_flaggedTotal]; exact mul_le_mul_right le_self_add _
    · refine mul_le_mul_right ?_ _
      simp only [lackAt, if_pos safe.1]
      exact ((Coin.Proof.lack r _).1 _ _).1 v safe.2.1 safe.2.2

end Pingo.Scores.Proof
