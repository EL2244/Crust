import ExactSeeds.Proof.OneTotalRates
import Common.Tools.Norm
/-! # The total mass of refused views

The total is `1 - a' + b`, where `a'` is the chance that all places pass with at most 55 hints and `b` the chance that all places
pass and a part overflows. A passing view of the atomic attempt's simulation is such a draw, so `a ≤ a'`. -/
noncomputable section
namespace ExactSeeds.Proof.One
open Classical Finset Common Common.Regularity Online
open LowerBounds.Exact (law fixedHash Plain cAt ctAt)
open scoped BigOperators ENNReal

theorem clearY_iff (σ : Slots) (l : Leak 5) :
    σ.ClearY l ↔ AllPass l ∧ ¬ σ.kept.Over (near (keptOf l)) ∧ ¬ σ.fresh.Over (near (freshOf l)) := by
  rw [AllPass, forall_parts (fun x => ¬ Refused x) l, Slots.ClearY, Sorting.Clear, Sorting.Clear]
  tauto

/-- The total on one draw. -/
theorem refusedMass_one (S : Setting) (t : Vec 6 Fq) (c : Tops → Chal) (x : Draw) :
    refusedMass S t c (fun _ => 1) x +
        ind (AllPass (leakW x.2 0) ∧ AllPass (leakY x.1 0) ∧ Few t (tops x.2) (c (tops x.2)) (lowPart x.2 0)) =
      1 + ind (AllPass (leakW x.2 0) ∧ AllPass (leakY x.1 0) ∧ S.σ.Over (leakW x.2 0) (leakY x.1 0)) := by
  have e : Good S t c 0 0 x ↔ AllPass (leakW x.2 0) ∧ AllPass (leakY x.1 0) ∧ ¬ S.σ.Over (leakW x.2 0) (leakY x.1 0) ∧
      Few t (tops x.2) (c (tops x.2)) (lowPart x.2 0) := by
    simp only [Good, Pi.zero_apply, clearY_iff, Sorting.Clear, Slots.Over, not_or]
    exact ⟨fun ⟨⟨a, b⟩, ⟨c, d, e⟩, f⟩ => ⟨b, c, ⟨a, d, e⟩, f⟩, fun ⟨b, c, ⟨a, d, e⟩, f⟩ => ⟨⟨a, b⟩, ⟨c, d, e⟩, f⟩⟩
  rw [refusedMass, mul_one, mul_one, ind_congr (not_congr e)]
  generalize AllPass (leakW x.2 0) = P
  generalize AllPass (leakY x.1 0) = Q
  generalize S.σ.Over (leakW x.2 0) (leakY x.1 0) = O
  generalize Few t (tops x.2) (c (tops x.2)) (lowPart x.2 0) = F
  by_cases P <;> by_cases Q <;> by_cases O <;> by_cases F <;> simp [ind, *]

/-- A passing pattern on `(z, u)` passes at all places, has the standard's high bits and at most 55 hints. -/
theorem of_passes (hL : LowTest) (hY : NonceTest) (hH : HintRule) (t : Vec 6 Fq) (o : Out) (z : Vec 5 ℤ) (u : Vec 6 Fq)
    (hz : ∀ i, -524287 ≤ z i ∧ z i ≤ 524288)
    (h : LowerBounds.Exact.Passes (LowerBounds.Exact.pattern (modq z) u (scale (sampleInBall o) (modq (low t))))) :
    tops u = highBits u ∧ AllPass (leakW u 0) ∧ AllPass (leakY z 0) ∧ Few t (tops u) (sampleInBall o) (lowPart u 0) := by
  have hl := LowerBounds.Exact.low_of_passes h
  obtain ⟨h1, -, h3⟩ := LowerBounds.Exact.passes_pattern.1 h
  have low : ∀ k, ¬ Refused (leakAt (kindW (u k)) (distW (u k)) 0) ∧ top (u k) = useHint false (u k) ∧
      kappa (u k) + 0 = 261888 - (decompose (u k)).2 := fun k => by
    obtain ⟨b1, b2⟩ := hL (u k) 0 (by norm_num)
    simp only [Int.cast_zero, sub_zero] at b1 b2
    have n : ¬ Refused (leakAt (kindW (u k)) (distW (u k)) 0) := fun hr => b1.1 hr (hl k)
    exact ⟨n, (b2 n).1, (b2 n).2.2.1⟩
  refine ⟨funext fun k => (low k).2.1, fun k => (low k).1, fun i hr => ?_, ?_⟩
  · refine (hY (z i) 0 (hz i).1 (hz i).2 (by norm_num)).1 hr ?_
    have a := (Common.size_lt_iff (by norm_num)).1 h1 i
    have b : (modq z i).valMinAbs = z i := centred_of rfl (by have := hz i; omega) (by have := hz i; omega)
    simp only [centred, b] at a
    rw [add_zero, Int.abs_eq_natAbs]
    omega
  · refine le_trans (card_le_card fun k hk => ?_) h3
    simp only [mem_filter, mem_univ, true_and] at hk ⊢
    have hr := hH (u k) (scale (sampleInBall o) (Common.low t) k) (hl k) (abs_scale_low o t k)
    rw [← (low k).2.1, ← (low k).2.2] at hr
    have hne := hr.1 hk
    rw [(low k).2.1] at hne
    rw [scale_modq]
    simp only [makeHint_form, highBits_form, Pi.add_apply, Pi.neg_apply, modq, add_neg_cancel_right, decide_eq_true_eq]
    exact hne

theorem ofReal_chanceOf {β : Type} (d : Plain β) (P : β → Prop) :
    ENNReal.ofReal (LowerBounds.Exact.chanceOf d P) = mean (law d) fun b => ind (P b) := by
  rw [LowerBounds.Exact.chanceOf, LowerBounds.Exact.Pr', ENNReal.ofReal_toReal (LowerBounds.Exact.prob_ne_top _), LowerBounds.Exact.prob_bind]
  refine tsum_congr fun b => congrArg _ ?_
  rw [LowerBounds.Exact.prob_pure_bool]
  by_cases h : P b <;> simp [ind, h]

/-- The simulated view of the atomic attempt passes no more often than a middle draw passes with few hints. -/
theorem passRate_le (hL : LowTest) (hY : NonceTest) (hH : HintRule) (H : Bytes → Out) (t : Vec 6 Fq) (mu : Bytes) :
    .ofReal (passRate H t mu) ≤ mean middleDraw fun x =>
      ind (AllPass (leakW x.2 0) ∧ AllPass (leakY x.1 0) ∧ Few t (tops x.2) (cAt H mu (tops x.2)) (lowPart x.2 0)) := by
  rw [passRate, ofReal_chanceOf, mean_middle_draw]
  simp only [LowerBounds.Exact.simulate, challengeOf, fixedHash, LowerBounds.Exact.prog_pure_bind, LowerBounds.Exact.law_sample_bind,
    LowerBounds.Exact.law_pure, mean_bind, mean_pure]
  refine mean_mono _ fun z hz => mean_mono _ fun u _ => ind_mono fun h => ?_
  obtain ⟨e, rest⟩ := of_passes hL hY hH t _ z u (fun i => by have := boxInt_range hz i; omega) h
  rw [cAt, ctAt]
  rw [← e] at rest
  exact rest

theorem total_of (hL : LowTest) (hY : NonceTest) (hH : HintRule) (hO : LowOver) (hN : MiddleNonce) : Total := by
  intro H S t mu
  have key := congrArg (mean middleDraw) (funext (refusedMass_one S t (cAt H mu)))
  rw [mean_add, mean_add, mean_const] at key
  have lo := passRate_le hL hY hH H t mu
  have hi := (mean_ind_mono middleDraw fun x _ (h : AllPass (leakW x.2 0) ∧ AllPass (leakY x.1 0) ∧
    Few t (tops x.2) (cAt H mu (tops x.2)) (lowPart x.2 0)) => And.intro h.1 h.2.1).trans (all_pass_le hO hN)
  have hov := all_pass_over_le hO hN S.σ
  have a0 : 0 ≤ passRate H t mu := (LowerBounds.Exact.Pr'_range _).1
  have a1 : passRate H t mu ≤ 0.1954 := LowerBounds.Exact.seldom H t mu
  have d0 : 0 ≤ S.σ.delta := add_nonneg (add_nonneg (rate_nonneg' _ (by norm_num) (by norm_num))
    (rate_nonneg' _ (by norm_num) (by norm_num))) (rate_nonneg' _ (by norm_num) (by norm_num))
  constructor
  · refine (ENNReal.add_le_add_iff_right (a := .ofReal 0.1954) ENNReal.ofReal_ne_top).1 ?_
    refine le_trans ?_ ((le_self_add.trans key.ge).trans (add_le_add le_rfl hi))
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num), ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  · refine (ENNReal.add_le_add_iff_right (a := .ofReal (passRate H t mu)) ENNReal.ofReal_ne_top).1 ?_
    refine ((add_le_add le_rfl lo).trans (key.le.trans (add_le_add le_rfl hov))).trans ?_
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (mul_nonneg (by norm_num) d0),
      ← ENNReal.ofReal_add (mul_nonneg (by linarith) (by linarith)) a0]
    refine ENNReal.ofReal_le_ofReal ?_
    nlinarith [mul_le_mul_of_nonneg_left a1 d0]
end ExactSeeds.Proof.One
