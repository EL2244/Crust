import Graupel.Proof.IdealKeygen.GammaCut
import Graupel.Proof.IdealKeygen.LowSet
import Graupel.Proof.Tamper.Release.Core
open Common.Hop Graupel.Rejection
/-! # Graupel after the ideal key generation: the rejection test at the drawn and moved Γ -/
noncomputable section
namespace Graupel.IdealKeygen
open Classical Function Common Graupel.Proof Graupel.Proof.Sign
open Graupel (Key)
open Graupel.Tamper (Named upto upto_le upto_avg mm)
open Graupel.Tamper.Phase (phases early heard early_rest reading_none)
open Graupel.Release (testing noting Freed listed fixed_serving)
open Graupel.Proof.Hops.Core (avg_bind' avg_mul avg_add avg_le_of_le)
open Graupel.Proof.Two.Sign (avg_holders holders_mem)
open Graupel.Proof.Actual (proved)
open scoped ENNReal
attribute [local irreducible] Signer.least offsetPoint firstGood
namespace Gate
variable {β γ : Type}

abbrev Caller := Sign.Given → Prog (Sign.Call Inner (Fin 8) ⊕ Drift) (Named InReply Drift) Sign.Output
/-- The run against the code c, which is made from a value that the change draws. -/
def running (μ : Drift → PMF γ) (c : Drift → γ → Sign.Code Inner.Ans Inner.Ans β (Fin 8) Unit Cover) (pk : PK) :
    Prog (Sign.Call Inner (Fin 8) ⊕ Drift) (Named InReply Drift) Sign.Output → Prog Inner Inner.Ans Bool :=
  phases (early call) (fun d q => sample (μ d) >>= fun b => testing caps (c d b) pk q) false
theorem fixed_running (g : (z : Inner) → z.Ans) (μ : Drift → PMF γ)
    (c : Drift → γ → Sign.Code Inner.Ans Inner.Ans β (Fin 8) Unit Cover) (pk p) : fixed g (running μ c pk p) true =
      upto (heard g) (fun d q => avg (μ d) fun b => fixed g (testing caps (c d b) pk q) true) p :=
  (Tamper.Phase.fixed_phases g (Tamper.Phase.fixed_early fun _ => rfl) ..).trans
    (congrArg (upto _ · p) (funext₂ fun _ _ => bind_true ..))
def against (m : Mode) (B : Caller) (k : Holder) : Prog Inner Inner.Ans Bool :=
  running (fun d => cutGamma k.s d.1) (fun d γ => code caps engine.toEngine m (d.set γ k)) k.pk (B k.given)
def worth (m : Mode) (B : Caller) (k : Holder) : ℝ≥0∞ := lazy Inner.dist (against m B k) (fun _ => none) true
theorem tried_eq (m : Mode) (reads : ∀ k, (code caps engine.toEngine m k).ora = reading call) (B) :
    Game.chance (tried m) B = (avg (Two.Sign.holders engine) (worth m B)).toReal := by
  refine (Cells.tried_drawn ..).trans ((chance_phases Inner.dist (sample (Two.Sign.holders engine)) Holder.given
    (fun k => ((k, Tries.start, fun _ => none), Freed.start)) (noting caps (code caps engine.toEngine m) (·.pk)) _ _
    Cells.law Cells.turning (early call) (fun k x hx => ?_) (early_rest _) B).trans
      (congrArg _ ((bind_true ..).trans (congrArg _ (funext fun k => ?_)))))
  · rcases x with z | _ | _ <;> try cases hx
    refine (mm ..).trans ((mm ..).trans ?_)
    rw [reads, reading_none]; rfl
  · refine congrArg (fun k' => lazy Inner.dist (phases _ k' false _) _ true) (funext₂ fun d q => bind_congr fun γ => ?_)
    refine (Graupel.Release.run_noting caps (code caps engine.toEngine m) (·.pk) (fun o s => (· && @decide True (propDecidable _)) <$>
      (code caps engine.toEngine m s.1.1).forges s.1.1.pk o (Graupel.Release.read s)) (d.set γ k) q (.start, fun _ => none)).trans ?_
    simp only [decide_true, Bool.and_true, id_map']; rfl
theorem worth_top (m B) : avg (Two.Sign.holders engine) (worth m B) ≠ ⊤ := top_of fun _ => PMF.coe_le_one _ _
theorem avg_affine {μ : PMF γ} {F F' : γ → ℝ≥0∞} {c e : ℝ≥0∞} (h : ∀ b ∈ μ.support, F b ≤ c * F' b + e) :
    avg μ F ≤ c * avg μ F' + e := by
  rw [← avg_mul, ← avg_const μ e, ← avg_add]; exact avg_le_avg h
theorem worth_early (B k) (T : k.T = image k.pk.A k.s) (G : Smooth k.pk.A) :
    worth .hidden B k ≤ .ofReal phi ^ caps.tries * worth .early B k := by
  refine (lazy_le _ _ (against .early B k) (pure false) (.ofReal phi ^ caps.tries) 0 fun g => ?_).trans (by simp [lazy_pure, worth])
  refine le_trans ?_ (le_self_add.trans le_self_add)
  rw [against, against, fixed_running, fixed_running, ← add_zero (_ * _)]
  refine upto_le _ fun d q => avg_affine fun γ _ => ?_
  rw [add_zero, testing, testing, Graupel.Release.running, Graupel.Release.running, fixed_run, fixed_run]
  refine val_le_scaled (fun s s' : _ × Freed => Twins engine.toEngine s.1 s'.1 ∧ s.2 = s'.2) (fun s => Sign.left caps engine.toEngine s.1)
    (fun o s t h => ?_) (fun x s t F F' h u => ?_) _ _ _ ⟨⟨rfl, rfl, rfl, rfl, fun _ => trivial⟩, rfl⟩
  · have y (s : Cover) := yields_read (ev := (fixed g : Prog Inner Inner.Ans Bool → _)) (Yields.call g) s
    rw [(yields_forges _ _ o (listed s) (y s.1.2)).fixed, (yields_forges _ _ o (listed t) (y t.1.2)).fixed, h.1.set,
      show (listed s).1.mus = (listed t).1.mus from congrArg Freed.freed h.2]
    exact le_mul_of_one_le_left' (one_le_pow₀ (ENNReal.one_le_ofReal.2 one_le_phi))
  · rw [fixed_serving, fixed_serving, avg_map, avg_map]
    exact twins_step caps engine.toEngine g (d.set γ k) T G x _ _ _ _ h.1 fun r a b w =>
      u r (a, _) (b, _) ⟨w, h.2 ▸ s.2.next_alike h.1.stage w.mus x⟩

/-! ## The bound of the rejection test -/
theorem moved_near {s : Pair} {γ : Gamma} (d : Drift) (h : γ ∈ (cutGamma s d.1).support) :
    ∑ k, (((γ + d.2.1) k : ℤ) - gammaCentre s k) ^ 2 ≤ (109000 : ℝ) ^ 2 := by
  have near : ∑ k, (d.2.1 k : ℝ) ^ 2 ≤ 11900 ^ 2 := by exact_mod_cast d.2.2
  have one (k) : (((γ + d.2.1) k : ℤ) - gammaCentre s k) ^ 2 ≤ 2 * 29 ^ 2 + 2 * (d.2.1 k : ℝ) ^ 2 := by
    have a := abs_le.1 (Cut.cut_meets (Plan.each_meets h k))
    have b := abs_le.1 (d.1.2 k)
    have : ((γ k : ℝ) - gammaCentre s k) ^ 2 ≤ 29 ^ 2 := sq_le_sq' (by linarith) (by linarith)
    rw [Pi.add_apply, Int.cast_add]
    nlinarith [sq_nonneg ((γ k : ℝ) - gammaCentre s k - d.2.1 k)]
  refine (Finset.sum_le_sum fun k _ => one k).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast; linarith
theorem gate_near {s : Pair} (hs : s ∈ testedKey.support) {γ : Gamma} (h : ∑ k, ((γ k : ℤ) - gammaCentre s k) ^ 2 ≤ (109000 : ℝ) ^ 2)
    (B) : (completes caps engine.toEngine (engine.shot s γ)).chance B ≤ proved.CG *
      (completes caps engine.toEngine (engine.mock (engine.rounding s γ))).chance B ^ (449 / 450 : ℝ) + proved.est := by
  have run := Fit.claim.2.2.2.2.2.2.2.2.2.2 s γ (Plan.given_meets ⟨0, Plan.zero_passes⟩ hs) (Fit.nearCovered s _ h)
    caps.blocks caps.tries B
  obtain ⟨n1, n2⟩ := Lem.Rejection.fullCount caps.blocks caps.tries le_rfl
  rw [Tamper.Phase.attempts_at caps lowBand bandDamping, Tamper.Phase.attempts_at caps lowBand bandDamping,
    ← Tamper.Phase.value_eq, ← Tamper.Phase.rate_eq] at run
  erw [Tamper.Phase.mock_eq] at run
  exact run.trans (add_le_add (mul_le_mul_of_nonneg_right n1 (Real.rpow_nonneg ENNReal.toReal_nonneg _)) n2)

/-! ## The rounding error of Γ is forgotten beside the coset and the move -/
/-- The vector r, moved by the coset and the move. -/
def drifted (d : Drift) (r : Fin 128 → ℝ) (k : Fin 128) : ℝ := r k + (d.1.1 k + d.2.1 k)
theorem tilt_le {c : Challenge} (hc : GoodChallenge c) (d : Drift) :
    Real.exp (-Rejection.slope * ∑ k, autocorrelation c k * (d.1.1 k + d.2.1 k : ℝ)) ≤ 1.001 := by
  have one (k) : |(d.1.1 k + d.2.1 k : ℝ)| ≤ 11901 := by
    have : d.2.1 k ^ 2 ≤ 11900 ^ 2 := (Finset.single_le_sum (fun i _ => sq_nonneg (d.2.1 i)) (Finset.mem_univ k)).trans d.2.2
    have : |(d.2.1 k : ℝ)| ≤ 11900 := abs_le_of_sq_le_sq' (by exact_mod_cast this) (by norm_num) |> abs_le.2
    exact (abs_add_le ..).trans (by linarith [d.1.2 k])
  have sum : |∑ k, (autocorrelation c k : ℝ) * (d.1.1 k + d.2.1 k)| ≤ 128 * (12 * 11901) := by
    refine (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_card_nsmul _ _ (12 * 11901) fun k _ => ?_).trans_eq (by simp))
    rw [abs_mul]; exact mul_le_mul (Gamma.weight_le hc k) (one k) (abs_nonneg _) (by norm_num)
  have small : |-Rejection.slope * ∑ k, (autocorrelation c k : ℝ) * (d.1.1 k + d.2.1 k)| ≤ 0.0004 := by
    rw [abs_mul, abs_neg, abs_of_pos Gamma.slope_pos]
    exact (mul_le_mul_of_nonneg_left sum Gamma.slope_pos.le).trans (by norm_num [Rejection.slope])
  linarith [(abs_le.1 (Real.abs_exp_sub_one_le (small.trans (by norm_num)))).2]
theorem drift {E : Sign.Engine} {N bits : ℕ} (hN : N ≤ 2 ^ 60) (hb : 11 ≤ bits) (hg : ∀ l, 0 < E.g l ∧ E.g l ≤ 0.5675) (d : Drift)
    (a : Fin 128 → ℝ) (P) : avg (each 128 fun k => Cut.round28 (a k)) (fun γ => Gamma.worth E N P (drifted d fun k => γ k - a k) 0) ≤
      .ofReal (2 ^ (0.0001 : ℝ)) * avg (gridGaussian bits) fun r => Gamma.worth E N P (drifted d r) 0 := by
  have := Gamma.adapt (E := E) (N := N) (((each 128 fun k => Cut.round28 (a k)).map fun γ k => γ k - a k).map (drifted d))
    ((gridGaussian bits).map (drifted d)) (.ofReal (2 ^ (0.0001 : ℝ)))
    (fun n w => Gamma.Curved (n * (3.11 * (12 * Rejection.slope) ^ 2)) (n * (4e-7 * (12 * Rejection.slope) ^ 2)) fun r => w (drifted d r))
    (fun n w hn ⟨f, hf⟩ => by
      rw [Hops.Core.avg_map, Hops.Core.avg_map (gridGaussian bits)]
      refine Cut.ratio ⟨f, fun y hy => ⟨(hf y hy).1, fun k => ((hf y hy).2 k).mono ?_ ?_⟩⟩ hb a
      all_goals
        have : (n : ℝ) ≤ 2 ^ 60 := by exact_mod_cast hn.trans hN
        exact (mul_le_mul_of_nonneg_right this (by positivity)).trans (by norm_num [Rejection.slope]))
    (fun n w c l b hc hw => by
      have := hw.step
        (E := { E with g := fun l => E.g l * Real.exp (-Rejection.slope * ∑ k, autocorrelation c k * (d.1.1 k + d.2.1 k : ℝ)) })
        (fun l => (mul_le_mul (hg l).2 (tilt_le hc d) (Real.exp_pos _).le (by norm_num)).trans (by norm_num)) hc l b
      simp only [Nat.cast_succ, add_mul, one_mul]
      convert this using 3 with r
      simp only [Gamma.shows, drifted, mul_add (autocorrelation c _ : ℝ) (r _), Finset.sum_add_distrib, mul_add (-Rejection.slope),
        Real.exp_add]
      congr 2; ring) P 0 (fun _ => 1)
    (Nat.zero_le _) ⟨fun _ => 1, fun _ _ => ⟨ENNReal.ofReal_one.symm, fun _ => by
      simpa using Gamma.between_up (A := 1) (b := 0) zero_le_one⟩⟩
  simpa only [one_mul, Hops.Core.avg_map] using this
/-- The run against the simulator, with the vector r moved by the change. -/
def simulating (k : Holder) (B : Caller) (r : Fin 128 → ℝ) : Prog Inner Inner.Ans Bool :=
  phases (early call) (fun d q => testing caps (shooting caps engine.toEngine (engine.mock (drifted d r)) k) k.pk q) false (B k.given)
theorem plain_eq (B) : plain.chance B = (avg (unif Mat) fun A => avg (Stock.key.map (image A)) fun T => avg (unif Key) fun rho =>
    avg (gridGaussian caps.bits) fun r => lazy Inner.dist (simulating (Sign.bare rho A T) B r) (fun _ => none) true).toReal := by
  refine ((congrArg (fun Γ => Game.chance Γ B) (show plain = _ from rfl)).trans (Tamper.Phase.chance_phases Inner.dist
    (sample (unif Mat) >>= fun A => sample (Stock.key.map (image A)) >>= fun T => sample (plains caps (A, T))) Sign.Plain.given
    (fun k => ((k, Tries.start, fun _ => none), Freed.start)) (noting caps (Sign.simulated caps engine.toEngine call) (·.pk))
    (fun o s => (Sign.simulated caps engine.toEngine call s.1.1).forges s.1.1.pk o (Graupel.Release.read s)) _
    (fun (d : Drift) s => (({ s.1.1 with r := drifted d s.1.1.r }, s.1.2), s.2)) (early call) (fun k x hx => ?_)
    (early_rest _) B)).trans ?_
  · rcases x with z | _ | _ <;> try cases hx
    exact (mm ..).trans ((mm ..).trans (congrArg (_ <$> ·) (reading_none call z)))
  refine congrArg _ ((bind_true ..).trans (congrArg _ (funext fun A => (bind_true ..).trans (congrArg _ (funext fun T => ?_)))))
  refine (bind_true ..).trans ((avg_bind' ..).trans (congrArg _ (funext fun rho => (Hops.Core.avg_map ..).trans ?_)))
  refine congrArg _ (funext fun r => congrArg (fun k' => lazy Inner.dist (phases _ k' false _) _ true)
    (funext fun d => funext fun q => ?_))
  exact Graupel.Release.run_noting caps (Sign.simulated caps engine.toEngine call) (·.pk)
    (fun o s => (Sign.simulated caps engine.toEngine call s.1.1).forges s.1.1.pk o (Graupel.Release.read s)) ..
theorem forgets (μ : PMF γ) (k : Holder) (B : Caller) (s : Pair) : avg μ (fun _ => lazy Inner.dist (running (fun d => cutGamma s d.1)
    (fun d γ => shooting caps engine.toEngine (engine.mock (drifted d fun i => γ i - (gammaCentre s i + d.1.1 i))) k) k.pk (B k.given))
    (fun _ => none) true) ≤ .ofReal (2 ^ (0.0001 : ℝ)) *
      avg (gridGaussian caps.bits) fun r => lazy Inner.dist (simulating k B r) (fun _ => none) true := by
  refine Tamper.Phase.mean_le _ fun g => ?_
  have e (r) : fixed g (simulating k B r) true = _ := Tamper.Phase.fixed_phases g (Tamper.Phase.fixed_early fun _ => rfl) ..
  simp only [e]
  rw [avg_const, fixed_running, upto_avg]
  refine (upto_le _ (e := 0) fun d q => le_of_le_of_eq ?_ (add_zero _).symm).trans_eq (add_zero _)
  have := drift (E := engine.toEngine) (N := caps.tries) (bits := caps.bits) le_rfl (by decide) Tamper.Phase.rates d
    (fun i => gammaCentre s i + d.1.1 i)
    (Prod.fst <$> (Tamper.Release.Gate.environment caps g k q).serve (flagging caps engine.toEngine) ([], []))
  simp only [← Tamper.Release.Gate.fired_flags] at this
  exact this
end Gate

theorem hop13 : Hop13 := fun B => by
  have pos : 0 ≤ eSmooth := by unfold eSmooth; positivity
  have fin := ENNReal.mul_ne_top (ENNReal.pow_ne_top (n := caps.tries) (ENNReal.ofReal_ne_top (r := phi))) (Gate.worth_top .early B)
  rw [Gate.tried_eq _ fun _ => rfl, Gate.tried_eq _ fun _ => rfl, ← ENNReal.toReal_ofReal pos, ← ENNReal.toReal_ofReal phi_nonneg,
    ← ENNReal.toReal_pow, ← ENNReal.toReal_mul, ← ENNReal.toReal_add fin ENNReal.ofReal_ne_top]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨fin, ENNReal.ofReal_ne_top⟩) ?_
  have bad : avg (Two.Sign.holders engine) (fun k => rough k.pk.A) ≤ .ofReal eSmooth := by
    rw [avg_holders]; simp only [avg_const]
    refine le_of_eq_of_le ?_ smooth_few
    rw [chance, PMF.toOuterMeasure_apply]
    exact tsum_congr fun A => by by_cases s : Smooth A <;> simp [s, rough]
  refine le_trans ?_ (add_le_add_right bad _)
  rw [← avg_mul, ← avg_add, avg_holders, avg_holders]
  refine avg_le_avg fun rho _ => avg_le_avg fun A _ => avg_le_avg fun s _ => avg_le_avg fun γ _ => avg_le_avg fun D _ => ?_
  unfold rough; split_ifs with G
  exacts [(Gate.worth_early B _ rfl G).trans le_self_add, (PMF.coe_le_one ..).trans le_add_self]
theorem hop14 : Hop14 := fun B => by
  have cg : 0 ≤ proved.CG := Real.rpow_nonneg zero_le_two _
  have es : 0 ≤ proved.est := Real.rpow_nonneg zero_le_two _
  rw [Gate.tried_eq _ fun _ => rfl, Gate.tried_eq _ fun _ => rfl, show (1 - 1 / 450 : ℝ) = 449 / 450 by norm_num]
  refine Tamper.Phase.of_tangents (by norm_num) ENNReal.toReal_nonneg cg fun t t0 => ?_
  have p := Real.rpow_pos_of_pos t0 (1 - 449 / 450)
  generalize hc : proved.CG * (449 / 450 / t ^ (1 - 449 / 450 : ℝ)) = c
  generalize he : proved.CG * ((1 - 449 / 450) * t / t ^ (1 - 449 / 450 : ℝ)) + proved.est = e
  have c0 : 0 ≤ c := by rw [← hc]; positivity
  have e0 : 0 ≤ e := by rw [← he]; positivity
  have lift {a b : ℝ≥0∞} (ha : a ≠ ⊤) (hb : b ≠ ⊤) : a.toReal ≤ c * b.toReal + e ↔ a ≤ .ofReal c * b + .ofReal e := by
    simpa only [Real.rpow_one, ENNReal.rpow_one] using lift_bound ha hb c0 e0 zero_le_one
  rw [lift (Gate.worth_top _ B) (Gate.worth_top _ B), ← avg_mul, ← avg_const (Two.Sign.holders engine) (.ofReal e), ← avg_add]
  refine avg_le_avg fun k hk => ?_
  refine (lazy_le _ _ (Gate.against .sim B k) (pure false)
    (.ofReal c) (.ofReal e) fun g => ?_).trans (by simp [lazy_pure, Gate.worth])
  refine le_trans ?_ (add_le_add_left le_self_add _)
  rw [Gate.against, Gate.against, Gate.fixed_running, Gate.fixed_running]
  refine upto_le _ fun d q => Gate.avg_affine fun γ hγ => (lift (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).1 ?_
  have := Gate.gate_near (holders_mem engine hk).1 (Gate.moved_near d hγ) fun _ =>
    Tamper.Release.Gate.environment caps g (d.set γ k) q
  rw [completes_eq, completes_eq, ← Tamper.Release.Gate.fired_eq, ← Tamper.Release.Gate.fired_eq] at this
  refine this.trans ?_
  rw [← hc, ← he, ← add_assoc, mul_assoc, ← mul_add]
  exact add_le_add_left (mul_le_mul_of_nonneg_left (Tamper.Phase.tangent (by norm_num) (by norm_num) t0 ENNReal.toReal_nonneg) cg) _
theorem hop15 : Hop15 := fun B => by
  have fr : 0 ≤ proved.Fρ := Real.rpow_nonneg zero_le_two _
  have ps : 0 ≤ keyTestRate⁻¹ := inv_nonneg.2 ENNReal.toReal_nonneg
  have top : (avg (unif Mat) fun A => avg (Stock.key.map (image A)) fun T => avg (unif Key) fun rho =>
      avg (gridGaussian caps.bits) fun r => lazy Inner.dist (Gate.simulating (Sign.bare rho A T) B r) (fun _ => none) true) ≠ ⊤ :=
    top_of fun _ => avg_le_one fun _ => avg_le_one fun _ => avg_le_one fun _ => PMF.coe_le_one _ _
  rw [Gate.tried_eq _ fun _ => rfl, Gate.plain_eq, show proved.eγ = 0 from rfl, zero_add, ← ENNReal.toReal_ofReal (mul_nonneg fr ps),
    ← ENNReal.toReal_mul]
  refine ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top top) ?_
  rw [avg_holders, Sign.avg_comm, ← avg_mul]
  refine avg_le_avg fun A _ => ?_
  rw [Hops.Core.avg_map, Sign.avg_comm Stock.key, ← avg_mul]
  refine avg_le_avg fun rho _ => ?_
  rw [ENNReal.ofReal_mul fr, mul_assoc]
  refine le_trans ?_ (mul_le_mul_right (avg_le_of_le keyed_le _) _)
  rw [← avg_mul]
  refine avg_le_avg fun s _ => le_of_eq_of_le (congrArg _ (funext fun γ => ?_))
    (Gate.forgets (roundedGamma (engine.centre s)) (Sign.bare rho A (image A s)) B s)
  refine Eq.trans (congrArg _ (funext fun D => ?_)) (avg_const Lock.secrets _)
  refine congrArg (fun c => lazy Inner.dist (Gate.running _ c _ _) _ true) (funext₂ fun d γ' => ?_)
  refine congrArg (fun r => shooting caps engine.toEngine (engine.mock r) (Sign.bare rho A (image A s))) (funext fun i => ?_)
  show ((γ' + d.2.1) i : ℤ) - gammaCentre s i = _
  simp only [Gate.drifted, Pi.add_apply, Int.cast_add]
  ring
end Graupel.IdealKeygen
