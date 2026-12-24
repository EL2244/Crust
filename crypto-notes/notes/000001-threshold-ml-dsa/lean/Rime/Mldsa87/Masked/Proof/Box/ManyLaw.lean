import Rime.Mldsa87.Masked.Proof.Box.LoopBase
import Rime.Mldsa87.Masked.Proof.Box.ManyLawCompare
open Common.Hop Common.Hop.Moment Rime.Constants Rime.Mldsa87.MaskedForm.Constants
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Core.Many
open Classical Finset Function Shared.Games Shared.GamesRime Common
open Rime.Mldsa87.MaskedForm.Constants (Picked pickLaw)
open scoped ENNReal
variable {ρ : Row} {W : World ρ.n} {φ : Figures} {y top : ℝ}

theorem picked {g : Constants.Table} {hidden key mu C o} {p : Pick} (h : pickOn g hidden key mu C o = some p) : Constants.Picked p.c := by
  unfold pickOn at h
  obtain ⟨j, hj, e⟩ := Option.map_eq_some_iff.1 h
  have : p.c = sampleInBall (g (B.take 64 (o j))) := by rw [← e, pickAt]
  have a := choose_admissible hj
  exact ⟨⟨_, this⟩, by rw [this, a]⟩
theorem elim_pick (mu C o) (c : Fin 8 → Challenge) (f : Challenge → ℝ≥0∞) (p : Option (Fin 8)) :
    ((p.map (pickAt mu C o c)).elim 0 fun p => f p.c) = (p.map c).elim 0 f := by cases p <;> rfl
theorem avg_pick (g : Constants.Table) (hidden key mu C) (f : Challenge → ℝ≥0∞) :
    Common.avg (unif _) (fun o => (pickOn g hidden key mu C o).elim 0 fun p => f p.c) = Constants.avg (Constants.pickLaw g hidden key C) (·.elim 0 f) := by
  have := avg_take fun x => ((choose hidden key C fun j => sampleInBall (g (x j))).map fun j => sampleInBall (g (x j))).elim 0 f
  have e : Constants.avg (Constants.pickLaw g hidden key C) (·.elim 0 f) = Common.avg (Constants.pickLaw g hidden key C) (·.elim 0 f) := rfl
  rw [e, Constants.pickLaw, Hop.avg_map, comp_def, ← this]
  refine congrArg _ (funext fun o => ?_)
  unfold pickOn
  exact elim_pick mu C o (fun j => sampleInBall (g (B.take 64 (o j)))) f _
theorem avg_sum {β ι : Type} (p : PMF β) (s : Finset ι) (f : ι → β → ℝ≥0∞) : Common.avg p (fun b => ∑ i ∈ s, f i b) = ∑ i ∈ s, Common.avg p (f i) := by
  simp only [Common.avg, mul_sum]; exact Summable.tsum_finsetSum fun _ _ => ENNReal.summable
theorem le_gamma {h : ℕ} (h1 : ρ.t - #W.C ≤ h) (h2 : h ≤ most ρ W) : (h : ℝ) / rowM ρ ^ h ≤ gamma ρ W :=
  le_ciSup (f := fun h : Finset.Icc (ρ.t - #W.C) (most ρ W) => ((h : ℕ) : ℝ) / rowM ρ ^ (h : ℕ)) (Set.finite_range _).bddAbove
    ⟨h, mem_Icc.2 ⟨h1, h2⟩⟩
theorem gamma_nonneg (hM : 0 < rowM ρ) : 0 ≤ gamma ρ W := Real.iSup_nonneg fun _ => by positivity
variable (ρ W φ y top) in
def release : ℝ := gamma ρ W * (1 + y) ^ (φ.a * most ρ W) * Real.exp (most ρ W * top) * φ.mean
theorem release_nonneg (H : φ.HoldsMasked ρ y top) : 0 ≤ release ρ W φ y top := by
  have := gamma_nonneg (W := W) (one_pos.trans H.above.1); have := H.above.2.1; have := H.common.signs.2.2.2.2.2.2
  unfold release; positivity
theorem le_release (H : φ.HoldsMasked ρ y top) {h : ℕ} (h1 : ρ.t - #W.C ≤ h) (h2 : h ≤ most ρ W) :
    ((1 + y) ^ φ.a / rowM ρ) ^ h * Real.exp (h * top) * (h * φ.mean) ≤ release ρ W φ y top := by
  obtain ⟨hM, hy, ht⟩ := H.above
  have hm := H.common.signs.2.2.2.2.2.2
  have ha : 0 ≤ φ.a := by linarith [H.common.order]
  have h3 : (h : ℝ) ≤ most ρ W := by exact_mod_cast h2
  have g := le_gamma h1 h2
  have g0 := gamma_nonneg (W := W) (one_pos.trans hM)
  have e1 : ((1 + y) ^ φ.a) ^ h ≤ (1 + y) ^ (φ.a * most ρ W) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (mul_le_mul_of_nonneg_left h3 ha)
  have e2 : Real.exp (h * top) ≤ Real.exp (most ρ W * top) := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right h3 ht)
  calc _ = h / rowM ρ ^ h * ((1 + y) ^ φ.a) ^ h * Real.exp (h * top) * φ.mean := by rw [div_pow]; ring
    _ ≤ _ := by unfold release; gcongr
theorem charges_real (H : φ.HoldsMasked ρ y top) :
    Charges ρ W φ .real .ideal φ.a (φ.a * Real.log φ.e) φ.fF (most ρ W * φ.fF + release ρ W φ y top) := by
  have ha : 1 < φ.a := by linarith [H.common.order]
  have he := H.common.e.1
  have hF := H.common.signs.2.2.2.2.2.1
  have hr := release_nonneg (W := W) H
  refine ⟨ha, ⟨mul_nonneg (by linarith) (Real.log_nonneg he), hF, by linarith⟩, fun A g => ?_, fun A N c w g k p => ?_,
    fun k g g' key mu C h h0 h1 h2 N w hN => ?_⟩
  · exact (moment_of_le ha fun x => (H.common.flat A g ρ.V rfl 1 le_rfl 0 x).1).trans (ex_log (by linarith) _).le
  · obtain ⟨_, -, s, -⟩ := H.step N k
    exact ((moment_one ..).symm.trans_le (s A g c p w).1).trans (ENNReal.ofReal_le_ofReal (by linarith [Real.add_one_le_exp φ.fF]))
  · choose x hx s m using fun j => H.step (N j) (hN j)
    set κ : ℝ := ((1 + y) ^ φ.a / rowM ρ) ^ h * Real.exp (h * top) with hκ
    have κ0 : 0 ≤ κ := by have := H.above.1; have := H.above.2.1; positivity
    refine (Moment.avg_mono_on (g := fun o => ex (h * φ.fF) + .ofReal κ * ∑ j, (pickOn k.g ρ.hidden key mu C o).elim 0 fun p =>
      .ofReal (x j p.c)) fun o _ => ?_).trans ?_
    · unfold one
      rcases e : pickOn k.g ρ.hidden key mu C o with _ | p
      · exact (moment_same ha _).le.trans ((ex_zero.ge.trans (ex_mono (by positivity))).trans le_self_add)
      · exact (moment_map ha _ _ _ 1).trans (plan_real ha H.above.1 H.above.2.1 (fun j => x j p.c) (fun j => hx j p.c) fun j =>
          have := s j k.A g p.c (picked e) (w j); ⟨this.1, this.2.2.1, this.2.2.2⟩)
    · rw [avg_add, avg_const, avg_mul', avg_sum]
      have hm := H.common.signs.2.2.2.2.2.2
      have b : ∑ j, Common.avg (unif (Fin 8 → Out)) (fun o => (pickOn k.g ρ.hidden key mu C o).elim 0 fun p => .ofReal (x j p.c)) ≤
          .ofReal (h * φ.mean) := by
        refine (sum_le_card_nsmul _ _ (.ofReal φ.mean) fun j _ =>
          (avg_pick k.g ρ.hidden key mu C fun c => .ofReal (x j c)).trans_le (m j k.g g' key C)).trans (le_of_eq ?_)
        rw [card_univ, Fintype.card_fin, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      refine (add_le_add le_rfl (mul_le_mul_right b _)).trans ?_
      rw [← ENNReal.ofReal_mul κ0, ← ENNReal.ofReal_add (Real.exp_pos _).le (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have r := le_release H h1 h2
      have h3 : (h : ℝ) ≤ most ρ W := by exact_mod_cast h2
      have e1 : Real.exp (h * φ.fF) ≤ Real.exp (most ρ W * φ.fF) := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right h3 hF)
      have e2 : 1 ≤ Real.exp (most ρ W * φ.fF) := Real.one_le_exp (by positivity)
      have e3 := Real.add_one_le_exp (release ρ W φ y top)
      rw [Real.exp_add]
      nlinarith [mul_le_mul_of_nonneg_left e3 (zero_le_one.trans e2), mul_le_mul_of_nonneg_right e2 hr]
theorem rejects : Rejects := fun ρ W C' φ y top B weak _ _ H => by
  refine (compare C' (charges_real H) weak B).trans (le_of_eq ?_)
  congr 3; unfold lam release; ring
end Rime.Mldsa87.MaskedForm.Core.Many
