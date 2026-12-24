import Graupel.Proof.Tamper.Gate
open Common.Hop Graupel.Rejection
/-! # Graupel after a tampered key generation: the rounding error of Γ is forgotten beside a short move -/
noncomputable section
namespace Graupel.Tamper
open Classical Function Common Graupel.Proof Graupel.Proof.Sign Phase
open Graupel (Key)
open Graupel.Proof.Hops.Core (avg_bind' avg_mul avg_add avg_le_of_le)
open Graupel.Proof.Two.Sign (avg_holders)
open Graupel.Proof.Actual (proved)
open scoped ENNReal
attribute [local irreducible] Signer.least offsetPoint firstGood
namespace Phase

/-- The vector r, moved by d. -/
def drifted (d : Near) (r : Fin 128 → ℝ) (k : Fin 128) : ℝ := r k + d.1 k
theorem tilt_le {c : Challenge} (hc : GoodChallenge c) (d : Near) :
    Real.exp (-Rejection.slope * ∑ k, autocorrelation c k * (d.1 k : ℝ)) ≤ 1.001 := by
  have one (k) : |(d.1 k : ℝ)| ≤ 11900 := by
    have : d.1 k ^ 2 ≤ 11900 ^ 2 := (Finset.single_le_sum (fun i _ => sq_nonneg (d.1 i)) (Finset.mem_univ k)).trans d.2
    exact abs_le_of_sq_le_sq' (by exact_mod_cast this) (by norm_num) |> abs_le.2
  have sum : |∑ k, (autocorrelation c k : ℝ) * d.1 k| ≤ 128 * (12 * 11900) := by
    refine (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_card_nsmul _ _ (12 * 11900) fun k _ => ?_).trans_eq (by simp))
    rw [abs_mul]; exact mul_le_mul (Gamma.weight_le hc k) (one k) (abs_nonneg _) (by norm_num)
  have small : |-Rejection.slope * ∑ k, (autocorrelation c k : ℝ) * d.1 k| ≤ 0.0004 := by
    rw [abs_mul, abs_neg, abs_of_pos Gamma.slope_pos]
    exact (mul_le_mul_of_nonneg_left sum Gamma.slope_pos.le).trans (by norm_num [Rejection.slope])
  linarith [(abs_le.1 (Real.abs_exp_sub_one_le (small.trans (by norm_num)))).2]
/-- The move changes the rate at each challenge by a factor near 1, so the factor of the unmoved case holds. -/
theorem drift {E : Sign.Engine} {N bits : ℕ} (hN : N ≤ 2 ^ 60) (hb : 11 ≤ bits) (hg : ∀ l, 0 < E.g l ∧ E.g l ≤ 0.5675) (d : Near)
    (a) (P) : avg (roundedGamma a) (fun γ => Gamma.worth E N P (drifted d fun k => γ k - a k) 0) ≤
      .ofReal (2 ^ (0.0001 : ℝ)) * avg (gridGaussian bits) fun r => Gamma.worth E N P (drifted d r) 0 := by
  have := Gamma.adapt (E := E) (N := N) (((roundedGamma a).map fun γ k => γ k - a k).map (drifted d))
    ((gridGaussian bits).map (drifted d)) (.ofReal (2 ^ (0.0001 : ℝ)))
    (fun n w => Gamma.Curved (n * (3.11 * (12 * Rejection.slope) ^ 2)) (n * (4e-7 * (12 * Rejection.slope) ^ 2)) fun r => w (drifted d r))
    (fun n w hn ⟨f, hf⟩ => by
      rw [Hops.Core.avg_map, Hops.Core.avg_map (gridGaussian bits)]
      refine Gamma.Curved.ratio ⟨f, fun y hy => ⟨(hf y hy).1, fun k => ((hf y hy).2 k).mono ?_ ?_⟩⟩ hb a
      all_goals
        have : (n : ℝ) ≤ 2 ^ 60 := by exact_mod_cast hn.trans hN
        exact (mul_le_mul_of_nonneg_right this (by positivity)).trans (by norm_num [Rejection.slope]))
    (fun n w c l b hc hw => by
      have := hw.step (E := { E with g := fun l => E.g l * Real.exp (-Rejection.slope * ∑ k, autocorrelation c k * (d.1 k : ℝ)) })
        (fun l => (mul_le_mul (hg l).2 (tilt_le hc d) (Real.exp_pos _).le (by norm_num)).trans (by norm_num)) hc l b
      simp only [Nat.cast_succ, add_mul, one_mul]
      convert this using 3 with r
      simp only [Gamma.shows, drifted, mul_add, Finset.sum_add_distrib, Real.exp_add]
      congr 2; ring) P 0 (fun _ => 1)
    (Nat.zero_le _) ⟨fun _ => 1, fun _ _ => ⟨ENNReal.ofReal_one.symm, fun _ => by
      simpa using Gamma.between_up (A := 1) (b := 0) zero_le_one⟩⟩
  simpa only [one_mul, Hops.Core.avg_map] using this
theorem fired_flags (E : Sign.Engine) (g k q r) : Phase.fired caps E g (E.mock r) k q = Gamma.worth E caps.tries
    (Prod.fst <$> (Phase.environment caps g k q).serve (flagging caps E) ([], [])) r 0 :=
  (Phase.fired_eq ..).trans ((flagged ..).trans (val_map (flagLaw caps E) Prod.fst (fun b _ => indB b) _ (r, 0)).symm)
theorem rates (l) : 0 < engine.g l ∧ engine.g l ≤ 0.5675 := by
  have := Gamma.capped Lem.Rejection.bare _ _ _ _ Head.certified l
  rw [rate_eq, ← Lem.Rejection.rate_eq]; exact this
/-- The run against the simulator, with the vector r moved by the change. -/
def simulating (k : Holder) (B : Phase.Caller) (r : Fin 128 → ℝ) : Prog Inner Inner.Ans Bool :=
  running call (fun d => shooting caps engine.toEngine (engine.mock (drifted d r)) k) k.pk (B k.given)
theorem plain_eq (B) : plain.chance B = (avg (unif Mat) fun A => avg (Stock.key.map (image A)) fun T => avg (unif Key) fun rho =>
    avg (gridGaussian caps.bits) fun r => lazy Inner.dist (simulating (bare rho A T) B r) (fun _ => none) true).toReal := by
  refine ((congrArg (fun Γ => Game.chance Γ B) (show plain = _ from rfl)).trans (chance_phases Inner.dist
    (sample (unif Mat) >>= fun A => sample (Stock.key.map (image A)) >>= fun T => sample (plains caps (A, T))) Sign.Plain.given
    (fun k => (k, Tries.start, fun _ => none)) (Sign.hosting caps (simulated caps engine.toEngine call) (·.pk))
    (fun o s => (simulated caps engine.toEngine call s.1).forges s.1.pk o s.2) _
    (fun (d : Near) s => ({ s.1 with r := fun k => s.1.r k + d.1 k }, s.2)) (early call) (fun k x hx => ?_) (early_rest _) B)).trans ?_
  · rcases x with z | _ | _ <;> try cases hx
    exact (mm ..).trans (congrArg (_ <$> ·) (reading_none call z))
  refine congrArg _ ((bind_true ..).trans (congrArg _ (funext fun A => (bind_true ..).trans (congrArg _ (funext fun T => ?_)))))
  refine (bind_true ..).trans ((avg_bind' ..).trans (congrArg _ (funext fun rho => (Hops.Core.avg_map ..).trans ?_)))
  refine congrArg _ (funext fun r => congrArg (fun k' => lazy Inner.dist (phases _ k' false _) _ true)
    (funext fun d => funext fun q => ?_))
  exact (congrArg (· >>= _) (serve_hosting ..)).trans (bm ..)
theorem mean_le {Z β γ : Type} {V : Z → Type} [∀ z, Countable (V z)] (ν : (z : Z) → PMF (V z)) {μ : PMF β} {μ' : PMF γ}
    {f : β → Prog Z V Bool} {f' : γ → Prog Z V Bool} {c : ℝ≥0∞}
    (h : ∀ g, avg μ (fun b => fixed g (f b) true) ≤ c * avg μ' fun b => fixed g (f' b) true) :
    avg μ (fun b => lazy ν (f b) (fun _ => none) true) ≤ c * avg μ' fun b => lazy ν (f' b) (fun _ => none) true := by
  have := lazy_le ν (sample μ >>= f) (sample μ' >>= f') (pure false) c 0 fun g =>
    ((bind_true ..).trans_le ((h g).trans_eq (congrArg _ (bind_true ..).symm))).trans (le_self_add.trans le_self_add)
  simp only [lazy_pure, PMF.pure_apply, Bool.true_eq_false, if_false, add_zero] at this
  exact (bind_true ..).symm.trans_le (this.trans_eq (congrArg _ (bind_true ..)))
theorem forgets (k : Holder) (B) (a) : avg (roundedGamma a) (fun γ => lazy Inner.dist (simulating k B fun i => γ i - a i)
    (fun _ => none) true) ≤ .ofReal (2 ^ (0.0001 : ℝ)) *
      avg (gridGaussian caps.bits) fun r => lazy Inner.dist (simulating k B r) (fun _ => none) true := by
  refine mean_le _ fun g => ?_
  simp only [simulating, fixed_running]
  rw [upto_avg, upto_avg]
  refine (upto_le _ (e := 0) fun d q => le_of_le_of_eq ?_ (add_zero _).symm).trans_eq (add_zero _)
  have := drift (E := engine.toEngine) (N := caps.tries) (bits := caps.bits) le_rfl (by decide) rates d a
    (Prod.fst <$> (Phase.environment caps g k q).serve (flagging caps engine.toEngine) ([], []))
  simp only [← fired_flags] at this
  exact this
end Phase

theorem hop15 : Hop15 := fun B => by
  have fr : 0 ≤ proved.Fρ := Real.rpow_nonneg zero_le_two _
  have ps : 0 ≤ keyTestRate⁻¹ := inv_nonneg.2 ENNReal.toReal_nonneg
  have top : (avg (unif Mat) fun A => avg (Stock.key.map (image A)) fun T => avg (unif Key) fun rho =>
      avg (gridGaussian caps.bits) fun r => lazy Inner.dist (Phase.simulating (bare rho A T) B r) (fun _ => none) true) ≠ ⊤ :=
    top_of fun _ => avg_le_one fun _ => avg_le_one fun _ => avg_le_one fun _ => PMF.coe_le_one _ _
  rw [tried_eq _ fun _ => rfl, Phase.plain_eq, show proved.eγ = 0 from rfl, zero_add, ← ENNReal.toReal_ofReal (mul_nonneg fr ps),
    ← ENNReal.toReal_mul]
  refine ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top top) ?_
  rw [avg_holders, Sign.avg_comm, ← avg_mul]
  refine avg_le_avg fun A _ => ?_
  rw [Hops.Core.avg_map, Sign.avg_comm Stock.key, ← avg_mul]
  refine avg_le_avg fun rho _ => ?_
  rw [ENNReal.ofReal_mul fr, mul_assoc]
  refine le_trans ?_ (mul_le_mul_right (avg_le_of_le keyed_le _) _)
  rw [← avg_mul]
  refine avg_le_avg fun s _ => le_of_eq_of_le (congrArg _ (funext fun γ => ?_)) (forgets (bare rho A (image A s)) B (engine.centre s))
  refine Eq.trans (congrArg _ (funext fun D => ?_)) (avg_const Lock.secrets _)
  refine congrArg (fun c => lazy Inner.dist (running call c _ _) _ true) (funext fun d => ?_)
  refine congrArg (fun r => shooting caps engine.toEngine (engine.mock r) (bare rho A (image A s))) (funext fun i => ?_)
  simp only [Sign.Engine.rounding, drifted, Near.move, Pi.add_apply, Int.cast_add]
  ring
end Graupel.Tamper
