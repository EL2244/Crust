import Graupel.Proof.Release.SignCore
import Graupel.Proof.Tamper.Drift
import Graupel.Proof.Tamper.Release.Plan
open Common.Hop Graupel.Rejection
/-! # Graupel after a tampered key generation: the rejection test, for the count at a true release -/
noncomputable section
namespace Graupel.Tamper.Release
open Classical Function Common Graupel.Proof Graupel.Proof.Sign
open Graupel (Key)
open Graupel.Tamper.Phase (phases early heard settled drifted early_rest reading_none)
open Graupel.Release (testing noting Freed listed fixed_serving)
open Graupel.Proof.Hops.Core (avg_bind' avg_mul avg_add avg_le_of_le)
open Graupel.Proof.Two.Sign (avg_holders holders_mem)
open Graupel.Proof.Actual (proved)
open scoped ENNReal
attribute [local irreducible] Signer.least offsetPoint firstGood
namespace Gate
variable {β : Type}

/-- The run against the code c, which is made after the change. -/
def running (c : Near → Sign.Code Inner.Ans Inner.Ans β (Fin 8) Unit Cover) (pk : PK) :
    Prog (Sign.Call Inner (Fin 8) ⊕ Near) (Named InReply Near) Sign.Output → Prog Inner Inner.Ans Bool :=
  phases (early call) (fun d q => testing caps (c d) pk q) false
theorem fixed_running (g : (z : Inner) → z.Ans) (c : Near → Sign.Code Inner.Ans Inner.Ans β (Fin 8) Unit Cover) (pk p) :
    fixed g (running c pk p) true = upto (heard g) (fun d q => fixed g (testing caps (c d) pk q) true) p :=
  Phase.fixed_phases g (Phase.fixed_early fun _ => rfl) ..
def worth (m : Mode) (B : Phase.Caller) (k : Holder) : ℝ≥0∞ :=
  lazy Inner.dist (running (fun d => code caps engine.toEngine m (d.move k)) k.pk (B k.given)) (fun _ => none) true
theorem tried_eq (m : Mode) (reads : ∀ k, (code caps engine.toEngine m k).ora = reading call) (B) :
    (tried m).chance B = (avg (Two.Sign.holders engine) (worth m B)).toReal := by
  refine (Phase.chance_phases Inner.dist (sample (Two.Sign.holders engine)) Holder.given
    (fun k => ((k, Tries.start, fun _ => none), Freed.start)) (noting caps (code caps engine.toEngine m) (·.pk)) _ _
    (fun (d : Near) s => ((d.move s.1.1, s.1.2), s.2)) (early call) (fun k x hx => ?_) (early_rest _) B).trans
      (congrArg _ ((bind_true ..).trans (congrArg _ (funext fun k => ?_))))
  · rcases x with z | _ | _ <;> try cases hx
    refine (mm ..).trans ((mm ..).trans ?_)
    rw [reads, reading_none]; rfl
  · refine congrArg (fun k' => lazy Inner.dist (phases _ k' false _) _ true) (funext fun d => funext fun q => ?_)
    refine (Graupel.Release.run_noting caps (code caps engine.toEngine m) (·.pk) (fun o s => (· && @decide True (propDecidable _)) <$>
      (code caps engine.toEngine m s.1.1).forges s.1.1.pk o (Graupel.Release.read s)) (d.move k) q (.start, fun _ => none)).trans ?_
    simp only [decide_true, Bool.and_true, id_map']; rfl
theorem worth_top (m B) : avg (Two.Sign.holders engine) (worth m B) ≠ ⊤ := top_of fun _ => PMF.coe_le_one _ _
theorem worth_early (B k) (T : k.T = image k.pk.A k.s) (G : Smooth k.pk.A) :
    worth .hidden B k ≤ .ofReal phi ^ caps.tries * worth .early B k := by
  refine (lazy_le _ _ (running (fun d => code caps engine.toEngine .early (d.move k)) k.pk (B k.given)) (pure false)
    (.ofReal phi ^ caps.tries) 0 fun g => ?_).trans (by simp [lazy_pure, worth])
  refine le_trans ?_ (le_self_add.trans le_self_add)
  rw [fixed_running, fixed_running, ← add_zero (_ * _)]
  refine upto_le _ fun d q => ?_
  rw [add_zero, testing, testing, Graupel.Release.running, Graupel.Release.running, fixed_run, fixed_run]
  refine val_le_scaled (fun s s' : _ × Freed => Twins engine.toEngine s.1 s'.1 ∧ s.2 = s'.2) (fun s => Sign.left caps engine.toEngine s.1)
    (fun o s t h => ?_) (fun x s t F F' h u => ?_) _ _ _ ⟨⟨rfl, rfl, rfl, rfl, fun _ => trivial⟩, rfl⟩
  · have y (s : Cover) := yields_read (ev := (fixed g : Prog Inner Inner.Ans Bool → _)) (Yields.call g) s
    rw [(yields_forges _ _ o (listed s) (y s.1.2)).fixed, (yields_forges _ _ o (listed t) (y t.1.2)).fixed, h.1.set,
      show (listed s).1.mus = (listed t).1.mus from congrArg Freed.freed h.2]
    exact le_mul_of_one_le_left' (one_le_pow₀ (ENNReal.one_le_ofReal.2 one_le_phi))
  · rw [fixed_serving, fixed_serving, avg_map, avg_map]
    exact twins_step caps engine.toEngine g (d.move k) T G x _ _ _ _ h.1 fun r a b w =>
      u r (a, _) (b, _) ⟨w, h.2 ▸ s.2.next_alike h.1.stage w.mus x⟩
section
variable (C : Caps) (E : Sign.Engine) (g : (z : Inner) → z.Ans) (shot : E.Shot) (k : Holder)
  (p : Prog (Sign.Call Inner (Fin 8)) InReply Sign.Output)
def environment : Prog Rejection.Call Rejection.Call.Reply Bool := (testing C (aiming C k) k.pk p).via (settled g)
def fired : ℝ≥0∞ := fixed g (testing C (shooting C E shot k) k.pk p) true
theorem fired_eq : fired C E g shot k p = val (answers C E shot) (fun b _ => indB b) (environment C g k p) ([], []) := by
  rw [environment, Phase.val_settled, fired, testing, testing, Graupel.Release.running, Graupel.Release.running, fixed_run, fixed_nest]
  refine val_eq_rel (fun (s : _ × Freed) (u : (_ × Freed) × _) => Sign.Joined E s.1 (u.1.1, u.2) ∧ s.2 = u.1.2)
    (fun o s u h => ?_) (fun x s u F F' h e => ?_) _ _ _ ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, .slnil⟩, rfl⟩
  · have y := yields_read (ev := (fixed g : Prog Inner Inner.Ans Bool → _)) (Yields.call g) s.1.2
    rw [(yields_forges _ _ o (listed s) y).fixed, fixed_map, h.1.set,
      show (listed s).1.mus = (listed u.1).1.mus from congrArg Freed.freed h.2]
    have := yields_forges (aiming C k) k.pk o (listed u.1) (under_read (δ := Bool) C E shot g u.2 u.1.1.2) pure
    rw [bind_pure] at this
    exact congrArg (· true) ((congrArg (PMF.map Prod.fst) this).trans (PMF.pure_map ..)).symm
  · rw [fixed_serving, avg_map]
    refine (joined_step C E shot k g x _ (u.1.1, u.2) _ (fun r => F' (r.1, (r.2.1, u.1.2.next u.1.1.1 r.2.1.1 x), r.2.2)) h.1
      fun r a b w => e r (a, _) ((b.1, _), b.2) ⟨w, h.2 ▸ s.2.next_congr h.1.stage w.mus x⟩).trans ?_
    refine Eq.trans ?_ (congrArg (fun p => avg (PMF.map _ p) F') (under_map C E shot g u.2 _ _)).symm
    rw [avg_map, avg_map, avg_map]; rfl
end
theorem fired_flags (E : Sign.Engine) (g k q r) : fired caps E g (E.mock r) k q = Gamma.worth E caps.tries
    (Prod.fst <$> (environment caps g k q).serve (flagging caps E) ([], [])) r 0 :=
  (fired_eq ..).trans ((flagged ..).trans (val_map (flagLaw caps E) Prod.fst (fun b _ => indB b) _ (r, 0)).symm)
def simulating (k : Holder) (B : Phase.Caller) (r : Fin 128 → ℝ) : Prog Inner Inner.Ans Bool :=
  running (fun d => shooting caps engine.toEngine (engine.mock (drifted d r)) k) k.pk (B k.given)
theorem plain_eq (B) : plain.chance B = (avg (unif Mat) fun A => avg (Stock.key.map (image A)) fun T => avg (unif Key) fun rho =>
    avg (gridGaussian caps.bits) fun r => lazy Inner.dist (simulating (bare rho A T) B r) (fun _ => none) true).toReal := by
  refine ((congrArg (fun Γ => Game.chance Γ B) (show plain = _ from rfl)).trans (Phase.chance_phases Inner.dist
    (sample (unif Mat) >>= fun A => sample (Stock.key.map (image A)) >>= fun T => sample (plains caps (A, T))) Sign.Plain.given
    (fun k => ((k, Tries.start, fun _ => none), Freed.start)) (noting caps (simulated caps engine.toEngine call) (·.pk))
    (fun o s => (simulated caps engine.toEngine call s.1.1).forges s.1.1.pk o (Graupel.Release.read s)) _
    (fun (d : Near) s => (({ s.1.1 with r := fun k => s.1.1.r k + d.1 k }, s.1.2), s.2)) (early call) (fun k x hx => ?_)
    (early_rest _) B)).trans ?_
  · rcases x with z | _ | _ <;> try cases hx
    exact (mm ..).trans ((mm ..).trans (congrArg (_ <$> ·) (reading_none call z)))
  refine congrArg _ ((bind_true ..).trans (congrArg _ (funext fun A => (bind_true ..).trans (congrArg _ (funext fun T => ?_)))))
  refine (bind_true ..).trans ((avg_bind' ..).trans (congrArg _ (funext fun rho => (Hops.Core.avg_map ..).trans ?_)))
  refine congrArg _ (funext fun r => congrArg (fun k' => lazy Inner.dist (phases _ k' false _) _ true)
    (funext fun d => funext fun q => ?_))
  exact Graupel.Release.run_noting caps (simulated caps engine.toEngine call) (·.pk)
    (fun o s => (simulated caps engine.toEngine call s.1.1).forges s.1.1.pk o (Graupel.Release.read s)) ..
theorem forgets (k : Holder) (B) (a) : avg (roundedGamma a) (fun γ => lazy Inner.dist (simulating k B fun i => γ i - a i)
    (fun _ => none) true) ≤ .ofReal (2 ^ (0.0001 : ℝ)) *
      avg (gridGaussian caps.bits) fun r => lazy Inner.dist (simulating k B r) (fun _ => none) true := by
  refine Phase.mean_le _ fun g => ?_
  simp only [simulating, fixed_running]
  rw [upto_avg, upto_avg]
  refine (upto_le _ (e := 0) fun d q => le_of_le_of_eq ?_ (add_zero _).symm).trans_eq (add_zero _)
  have := Phase.drift (E := engine.toEngine) (N := caps.tries) (bits := caps.bits) le_rfl (by decide) Phase.rates d a
    (Prod.fst <$> (environment caps g k q).serve (flagging caps engine.toEngine) ([], []))
  simp only [← fired_flags] at this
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
  refine Phase.of_tangents (by norm_num) ENNReal.toReal_nonneg cg fun t t0 => ?_
  have p := Real.rpow_pos_of_pos t0 (1 - 449 / 450)
  generalize hc : proved.CG * (449 / 450 / t ^ (1 - 449 / 450 : ℝ)) = c
  generalize he : proved.CG * ((1 - 449 / 450) * t / t ^ (1 - 449 / 450 : ℝ)) + proved.est = e
  have c0 : 0 ≤ c := by rw [← hc]; positivity
  have e0 : 0 ≤ e := by rw [← he]; positivity
  have lift {a b : ℝ≥0∞} (ha : a ≠ ⊤) (hb : b ≠ ⊤) : a.toReal ≤ c * b.toReal + e ↔ a ≤ .ofReal c * b + .ofReal e := by
    simpa only [Real.rpow_one, ENNReal.rpow_one] using lift_bound ha hb c0 e0 zero_le_one
  rw [lift (Gate.worth_top _ B) (Gate.worth_top _ B), ← avg_mul, ← avg_const (Two.Sign.holders engine) (.ofReal e), ← avg_add]
  refine avg_le_avg fun k hk => ?_
  refine (lazy_le _ _ (Gate.running (fun d => code caps engine.toEngine .sim (d.move k)) k.pk (B k.given)) (pure false)
    (.ofReal c) (.ofReal e) fun g => ?_).trans (by simp [lazy_pure, Gate.worth])
  refine le_trans ?_ (add_le_add_left le_self_add _)
  rw [Gate.fixed_running, Gate.fixed_running]
  refine upto_le _ fun d q => (lift (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).1 ?_
  have := Phase.gate_moved (holders_mem engine hk).1 (holders_mem engine hk).2 d fun _ => Gate.environment caps g (d.move k) q
  rw [completes_eq, completes_eq, ← Gate.fired_eq, ← Gate.fired_eq] at this
  refine this.trans ?_
  rw [← hc, ← he, ← add_assoc, mul_assoc, ← mul_add]
  exact add_le_add_left (mul_le_mul_of_nonneg_left (Phase.tangent (by norm_num) (by norm_num) t0 ENNReal.toReal_nonneg) cg) _
theorem hop15 : Hop15 := fun B => by
  have fr : 0 ≤ proved.Fρ := Real.rpow_nonneg zero_le_two _
  have ps : 0 ≤ keyTestRate⁻¹ := inv_nonneg.2 ENNReal.toReal_nonneg
  have top : (avg (unif Mat) fun A => avg (Stock.key.map (image A)) fun T => avg (unif Key) fun rho =>
      avg (gridGaussian caps.bits) fun r => lazy Inner.dist (Gate.simulating (bare rho A T) B r) (fun _ => none) true) ≠ ⊤ :=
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
  refine avg_le_avg fun s _ => le_of_eq_of_le (congrArg _ (funext fun γ => ?_)) (Gate.forgets (bare rho A (image A s)) B (engine.centre s))
  refine Eq.trans (congrArg _ (funext fun D => ?_)) (avg_const Lock.secrets _)
  refine congrArg (fun c => lazy Inner.dist (Gate.running c _ _) _ true) (funext fun d => ?_)
  refine congrArg (fun r => shooting caps engine.toEngine (engine.mock r) (bare rho A (image A s))) (funext fun i => ?_)
  simp only [Sign.Engine.rounding, drifted, Near.move, Pi.add_apply, Int.cast_add]
  ring
end Graupel.Tamper.Release
