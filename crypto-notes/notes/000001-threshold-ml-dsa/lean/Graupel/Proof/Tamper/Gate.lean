import Graupel.Proof.Fit.Join
import Graupel.Proof.Tamper.Phases
open Common.Hop Graupel.Rejection
/-! # Graupel after a tampered key generation: the rejection test at the moved Γ -/
noncomputable section
namespace Graupel.Tamper
open Classical Function Common Graupel.Proof Graupel.Proof.Sign Phase
open Graupel.Proof.Hops.Core (avg_mul avg_add)
open Graupel.Proof.Two.Sign (holders_mem)
open Graupel.Proof.Actual (proved)
open scoped ENNReal
attribute [local irreducible] Signer.least offsetPoint firstGood
namespace Phase

/-! ## The game on attempts at a fixed table -/
section
variable {Q Z τ : Type} {R : Q → Type} {V : Z → Type} (g : (z : Z) → V z)
def settled : (y : Q ⊕ Z) → Prog Q R (Two R V y) | .inl x => call x | .inr z => pure (g z)
theorem val_settled (H : (x : Q) → τ → PMF (R x × τ)) (p : Prog (Q ⊕ Z) (Two R V) Bool) (t) :
    val H (fun b _ => indB b) (p.via (settled g)) t = fixed g (Prod.fst <$> p.serve (drawing H) t) true := by
  induction p generalizing t with
  | ret a => exact (val_ret ..).trans (pure_true a).symm
  | draw q k ih => exact (val_draw ..).trans ((congrArg _ (funext fun b => ih b t)).trans (bind_true ..).symm)
  | ask y k ih =>
    rcases y with x | z
    · exact (val_ask ..).trans ((congrArg (avg (H x t)) (funext fun r => ih r.1 r.2)).trans (bind_true ..).symm)
    · exact ih _ t
end
variable (C : Caps) (E : Sign.Engine) (g : (z : Inner) → z.Ans) (shot : E.Shot) (k : Holder)
  (p : Prog (Sign.Call Inner (Fin 8)) InReply Sign.Output)
def environment : Prog Rejection.Call Rejection.Call.Reply Bool :=
  (run (aiming C k) C k.pk ((aiming C k).forges k.pk) p (.start, fun _ => none)).via (settled g)
def fired : ℝ≥0∞ := fixed g (run (shooting C E shot k) C k.pk ((shooting C E shot k).forges k.pk) p (.start, fun _ => none)) true
theorem fired_eq : fired C E g shot k p = val (answers C E shot) (fun b _ => indB b) (environment C g k p) ([], []) := by
  rw [environment, val_settled, fired, run, run, fixed_run, fixed_nest]
  refine val_eq_rel (Sign.Joined E) (fun o s u h => ?_) (joined_step C E shot k g) _ _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, .slnil⟩
  have y := yields_read (ev := (fixed g : Prog Inner Inner.Ans Bool → _)) (Yields.call g) s.2
  rw [(yields_forges _ _ o s y).fixed, fixed_map, h.set, h.mus]
  have := yields_forges (aiming C k) k.pk o u.1 (under_read (δ := Bool) C E shot g u.2 u.1.2) pure
  rw [bind_pure] at this
  exact congrArg (· true) ((congrArg (PMF.map Prod.fst) this).trans (PMF.pure_map ..)).symm

/-! ## The bound at the moved Γ -/
theorem moved_near {a : Fin 128 → ℝ} {γ : Gamma} (h : γ ∈ (roundedGamma a).support) (d : Near) :
    ∑ k, (((γ + d.1) k : ℤ) - a k) ^ 2 ≤ (109000 : ℝ) ^ 2 := by
  have near : ∑ k, (d.1 k : ℝ) ^ 2 ≤ 11900 ^ 2 := by exact_mod_cast d.2
  have one (k) : (((γ + d.1) k : ℤ) - a k) ^ 2 ≤ 2 * 27 ^ 2 + 2 * (d.1 k : ℝ) ^ 2 := by
    have := sq_le_sq' (abs_le.1 (Plan.cut_meets (Plan.each_meets h k))).1 (abs_le.1 (Plan.cut_meets (Plan.each_meets h k))).2
    rw [Pi.add_apply, Int.cast_add]
    nlinarith [sq_nonneg ((γ k : ℝ) - a k - d.1 k)]
  refine (Finset.sum_le_sum fun k _ => one k).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast; linarith
section
variable {K : ℕ} (Z : Band K) (dS : Fin K → ℂ)
theorem attempts_at (answer : Answer) :
    Rejection.attempts C.blocks C.tries answer = completes C (Two.Actual.engine Z dS).toEngine answer := by
  unfold Rejection.attempts Sign.completes
  congr 1
  funext x s
  rcases x with nb | x
  · rfl
  · dsimp only
    rw [attemptsHost]
    cases h : s.1[x.no]? <;> (erw [h]; try rfl)
theorem mock_eq (s Γ) : let E := Two.Actual.engine Z dS
    Rejection.simulated E.P0 E.g (fun k => Γ k - gammaCentre s k) = E.mock (E.rounding s Γ) := rfl
theorem engine_P0 : (Two.Actual.engine Z dS).P0 = bandDistribution Z dS := by simp only [Two.Actual.engine]
theorem engine_g : (Two.Actual.engine Z dS).g = fun l : Fin P4 => TestPlan.acceptedMass signingPlan noiseChance l /
    bandDensity signingPlan Z dS l := by simp only [Two.Actual.engine]
end
theorem value_eq : engine.P0 = valueDistribution := engine_P0 ..
theorem rate_eq : engine.g = acceptRate := engine_g ..
theorem gate_moved {s : Pair} (hs : s ∈ testedKey.support) {γ : Gamma} (h : γ ∈ (roundedGamma (gammaCentre s)).support) (d : Near) (B) :
    (completes caps engine.toEngine (engine.shot s (γ + d.1))).chance B ≤ proved.CG *
      (completes caps engine.toEngine (engine.mock (engine.rounding s (γ + d.1)))).chance B ^ (449 / 450 : ℝ) + proved.est := by
  have run := Fit.claim.2.2.2.2.2.2.2.2.2.2 s (γ + d.1) (Plan.given_meets ⟨0, Plan.zero_passes⟩ hs)
    (Fit.nearCovered s _ (moved_near h d)) caps.blocks caps.tries B
  obtain ⟨n1, n2⟩ := Lem.Rejection.fullCount caps.blocks caps.tries le_rfl
  rw [attempts_at caps lowBand bandDamping, attempts_at caps lowBand bandDamping, ← value_eq, ← rate_eq] at run
  erw [mock_eq] at run
  exact run.trans (add_le_add (mul_le_mul_of_nonneg_right n1 (Real.rpow_nonneg ENNReal.toReal_nonneg _)) n2)

/-! ## A power lies under its tangents -/
theorem tangent {θ t b : ℝ} (θ0 : 0 ≤ θ) (θ1 : θ ≤ 1) (t0 : 0 < t) (b0 : 0 ≤ b) :
    b ^ θ ≤ θ / t ^ (1 - θ) * b + (1 - θ) * t / t ^ (1 - θ) := by
  have := Real.geom_mean_le_arith_mean2_weighted θ0 (sub_nonneg.2 θ1) b0 t0.le (add_sub_cancel ..)
  rw [div_mul_eq_mul_div, ← add_div, le_div_iff₀ (Real.rpow_pos_of_pos t0 _)]
  exact this
theorem of_tangents {θ a b c e : ℝ} (θ0 : 0 ≤ θ) (b0 : 0 ≤ b) (c0 : 0 ≤ c)
    (h : ∀ t, 0 < t → a ≤ c * (θ / t ^ (1 - θ)) * b + (c * ((1 - θ) * t / t ^ (1 - θ)) + e)) : a ≤ c * b ^ θ + e := by
  have lim : Filter.Tendsto (fun δ => c * (b + δ) ^ θ + e) (nhdsWithin 0 (Set.Ioi 0)) (nhds (c * (b + 0) ^ θ + e)) :=
    ((((Real.continuous_rpow_const θ0).comp (continuous_const.add continuous_id)).const_mul c).add
      continuous_const).continuousWithinAt
  rw [add_zero] at lim
  refine ge_of_tendsto lim (eventually_nhdsWithin_of_forall fun δ (hδ : 0 < δ) => (h (b + δ) (by positivity)).trans ?_)
  have t0 : 0 < b + δ := by positivity
  have p := Real.rpow_pos_of_pos t0 (1 - θ)
  have e' : (b + δ) ^ θ = (b + δ) / (b + δ) ^ (1 - θ) := by
    rw [eq_div_iff p.ne', ← Real.rpow_add t0, add_sub_cancel, Real.rpow_one]
  rw [e', mul_assoc, ← add_assoc, ← mul_add, div_mul_eq_mul_div, ← add_div]
  exact add_le_add_left (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by nlinarith [mul_nonneg θ0 hδ.le]) p.le) c0) _
end Phase

theorem hop14 : Hop14 := fun B => by
  have cg : 0 ≤ proved.CG := Real.rpow_nonneg zero_le_two _
  have es : 0 ≤ proved.est := Real.rpow_nonneg zero_le_two _
  rw [tried_eq _ fun _ => rfl, tried_eq _ fun _ => rfl, show (1 - 1 / 450 : ℝ) = 449 / 450 by norm_num]
  refine of_tangents (by norm_num) ENNReal.toReal_nonneg cg fun t t0 => ?_
  have p := Real.rpow_pos_of_pos t0 (1 - 449 / 450)
  generalize hc : proved.CG * (449 / 450 / t ^ (1 - 449 / 450 : ℝ)) = c
  generalize he : proved.CG * ((1 - 449 / 450) * t / t ^ (1 - 449 / 450 : ℝ)) + proved.est = e
  have c0 : 0 ≤ c := by rw [← hc]; positivity
  have e0 : 0 ≤ e := by rw [← he]; positivity
  have lift {a b : ℝ≥0∞} (ha : a ≠ ⊤) (hb : b ≠ ⊤) : a.toReal ≤ c * b.toReal + e ↔ a ≤ .ofReal c * b + .ofReal e := by
    simpa only [Real.rpow_one, ENNReal.rpow_one] using lift_bound ha hb c0 e0 zero_le_one
  rw [lift (Phase.worth_top _ B) (Phase.worth_top _ B), ← avg_mul, ← avg_const (Two.Sign.holders engine) (.ofReal e), ← avg_add]
  refine avg_le_avg fun k hk => ?_
  refine (lazy_le _ _ (running call (fun d => code caps engine.toEngine .sim (d.move k)) k.pk (B k.given)) (pure false)
    (.ofReal c) (.ofReal e) fun g => ?_).trans (by simp [lazy_pure, Phase.worth])
  refine le_trans ?_ (add_le_add_left le_self_add _)
  rw [fixed_running, fixed_running]
  refine upto_le _ fun d q => (lift (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).1 ?_
  have := gate_moved (holders_mem engine hk).1 (holders_mem engine hk).2 d fun _ => Phase.environment caps g (d.move k) q
  rw [completes_eq, completes_eq, ← Phase.fired_eq, ← Phase.fired_eq] at this
  refine this.trans ?_
  rw [← hc, ← he, ← add_assoc, mul_assoc, ← mul_add]
  exact add_le_add_left (mul_le_mul_of_nonneg_left (tangent (by norm_num) (by norm_num) t0 ENNReal.toReal_nonneg) cg) _
end Graupel.Tamper
