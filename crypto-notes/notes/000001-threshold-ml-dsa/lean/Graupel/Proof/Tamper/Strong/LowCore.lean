import Graupel.Proof.IdealKeygen.LowCore
import Graupel.Proof.Strong.Release.SignCore
import Graupel.Proof.Tamper.Strong.LowBase
open Common.Hop Graupel.Rejection
/-! # Graupel after a steered key generation: the rejection test at the new Γ, with the record of picked points -/
noncomputable section
namespace Graupel.Tamper.Strong
open Classical Function Common Graupel.Proof Graupel.Proof.Sign
open Graupel (Key)
open Graupel.Tamper.Phase (phases early heard settled early_rest reading_none)
open Graupel.Release.Marks (testing noting ending Points fixed_serving yields_beaten picks_step run_noting)
open Graupel.Tamper.Strong.Below (reset lawAt turning)
open Graupel.Proof.Hops.Core (avg_bind' avg_mul avg_add avg_le_of_le)
open Graupel.Proof.Two.Sign (avg_holders holders_mem)
open Graupel.Proof.Actual (proved)
open scoped ENNReal
attribute [local irreducible] Signer.least offsetPoint firstGood
namespace Gate
variable {β γ D : Type} (law : D → Pair → Gamma → PMF Gamma) (shift : D → Fin 128 → ℝ)

abbrev Caller (D : Type) := Sign.Given → Prog (Sign.Call Inner (Fin 8) ⊕ D) (Named InReply D) Sign.Output
/-- The run against the code c, which is made from a value that the change draws. -/
def running (μ : D → PMF γ) (c : γ → Sign.Code Inner.Ans Inner.Ans β (Fin 8) Unit Cover) (pk : PK) :
    Prog (Sign.Call Inner (Fin 8) ⊕ D) (Named InReply D) Sign.Output → Prog Inner Inner.Ans Bool :=
  phases (early call) (fun d q => sample (μ d) >>= fun b => testing caps (c b) pk q) false
theorem fixed_running (g : (z : Inner) → z.Ans) (μ : D → PMF γ) (c : γ → Sign.Code Inner.Ans Inner.Ans β (Fin 8) Unit Cover) (pk p) :
    fixed g (running μ c pk p) true = upto (heard g) (fun d q => avg (μ d) fun b => fixed g (testing caps (c b) pk q) true) p :=
  (Phase.fixed_phases g (Phase.fixed_early fun _ => rfl) ..).trans (congrArg (upto _ · p) (funext₂ fun _ _ => bind_true ..))
def against (m : Mode) (B : Caller D) (k : Holder) : Prog Inner Inner.Ans Bool :=
  running (fun d => law d k.s k.γ) (fun γ => code caps engine.toEngine m (reset γ k)) k.pk (B k.given)
def worth (m : Mode) (B : Caller D) (k : Holder) : ℝ≥0∞ := lazy Inner.dist (against law m B k) (fun _ => none) true
theorem tried_eq (m : Mode) (reads : ∀ k, (code caps engine.toEngine m k).ora = reading call) (B) :
    Game.chance (tried law m) B = (avg (Two.Sign.holders engine) (worth law m B)).toReal := by
  refine (Below.tried_drawn ..).trans ((IdealKeygen.chance_phases Inner.dist (sample (Two.Sign.holders engine)) Holder.given
    (fun k => ((k, Tries.start, fun _ => none), Points.start)) (noting caps (code caps engine.toEngine m) (·.pk)) _ _
    (lawAt law) turning (early call) (fun k x hx => ?_) (early_rest _) B).trans
      (congrArg _ ((bind_true ..).trans (congrArg _ (funext fun k => ?_)))))
  · rcases x with z | _ | _ <;> try cases hx
    refine (mm ..).trans ((mm ..).trans ?_)
    rw [reads, reading_none]; rfl
  · refine congrArg (fun k' => lazy Inner.dist (phases _ k' false _) _ true) (funext₂ fun d q => bind_congr fun γ => ?_)
    refine (run_noting caps (code caps engine.toEngine m) (·.pk) (fun o s => (· && @decide True (propDecidable _)) <$>
      ending (code caps engine.toEngine m) (·.pk) o s) (reset γ k) q (.start, fun _ => none)).trans ?_
    simp only [decide_true, Bool.and_true, id_map']; rfl
theorem worth_top (m B) : avg (Two.Sign.holders engine) (worth law m B) ≠ ⊤ := top_of fun _ => PMF.coe_le_one _ _
theorem worth_early (B k) (T : k.T = image k.pk.A k.s) (G : Smooth k.pk.A) :
    worth law .hidden B k ≤ .ofReal phi ^ caps.tries * worth law .early B k := by
  refine (lazy_le _ _ (against law .early B k) (pure false) (.ofReal phi ^ caps.tries) 0 fun g => ?_).trans
    (by simp [lazy_pure, worth])
  refine le_trans ?_ (le_self_add.trans le_self_add)
  rw [against, against, fixed_running, fixed_running, ← add_zero (_ * _)]
  refine upto_le _ fun d q => IdealKeygen.Gate.avg_affine fun γ _ => ?_
  rw [add_zero, testing, testing, Graupel.Release.Marks.running, Graupel.Release.Marks.running, fixed_run, fixed_run]
  refine val_le_scaled (fun s s' : _ × Points => Twins engine.toEngine s.1 s'.1 ∧ s.2 = s'.2)
    (fun s => Sign.left caps engine.toEngine s.1) (fun o s t h => ?_) (fun x s t F F' h u => ?_) _ _ _
    ⟨⟨rfl, rfl, rfl, rfl, fun _ => trivial⟩, rfl⟩
  · have y (s : Cover) := yields_read (ev := (fixed g : Prog Inner Inner.Ans Bool → _)) (Yields.call g) s
    rw [(yields_beaten s.2 k.pk (hash := (code caps engine.toEngine .hidden (reset γ k)).hash s.1.2) (y s.1.2) o).fixed,
      (yields_beaten t.2 k.pk (hash := (code caps engine.toEngine .early (reset γ k)).hash t.1.2) (y t.1.2) o).fixed, h.1.set, h.2]
    exact le_mul_of_one_le_left' (one_le_pow₀ (ENNReal.one_le_ofReal.2 one_le_phi))
  · rw [fixed_serving, fixed_serving, avg_map, avg_map]
    exact picks_step caps engine.toEngine g (reset γ k) T G x _ _ _ _ h.1 fun r a b w p =>
      u r (a, _) (b, _) ⟨w, h.2 ▸ s.2.next_alike _ h.1.stage w.mus x r p⟩

/-! ## The game on attempts at a fixed table -/
section
variable (C : Caps) (E : Sign.Engine) (g : (z : Inner) → z.Ans) (shot : E.Shot) (k : Holder)
  (p : Prog (Sign.Call Inner (Fin 8)) InReply Sign.Output)
def environment : Prog Rejection.Call Rejection.Call.Reply Bool := (testing C (aiming C k) k.pk p).via (settled g)
def fired : ℝ≥0∞ := fixed g (testing C (shooting C E shot k) k.pk p) true
theorem fired_eq : fired C E g shot k p = val (answers C E shot) (fun b _ => indB b) (environment C g k p) ([], []) := by
  rw [environment, Phase.val_settled, fired, testing, testing, Graupel.Release.Marks.running, Graupel.Release.Marks.running,
    fixed_run, fixed_nest]
  refine val_eq_rel (fun (s : _ × Points) (u : (_ × Points) × _) => Sign.Joined E s.1 (u.1.1, u.2) ∧ s.2 = u.1.2)
    (fun o s u h => ?_) (fun x s u F F' h e => ?_) _ _ _ ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, .slnil⟩, rfl⟩
  · have y := yields_read (ev := (fixed g : Prog Inner Inner.Ans Bool → _)) (Yields.call g) s.1.2
    rw [(yields_beaten s.2 k.pk (hash := (shooting C E shot k).hash s.1.2) y o).fixed, fixed_map, h.1.set, h.2]
    have := yields_beaten u.1.2 k.pk (hash := (aiming C k).hash u.1.1.2) (under_read (δ := Bool) C E shot g u.2 u.1.1.2) o pure
    rw [bind_pure] at this
    exact congrArg (· true) ((congrArg (PMF.map Prod.fst) this).trans (PMF.pure_map ..)).symm
  · rw [fixed_serving, avg_map]
    refine (joined_step C E shot k g x _ (u.1.1, u.2) _ (fun r => F' (r.1, (r.2.1, u.1.2.next k.pk.A u.1.1.1 r.2.1.1 x r.1), r.2.2)) h.1
      fun r a b w => e r (a, _) ((b.1, _), b.2) ⟨w, h.2 ▸ s.2.next_congr _ h.1.stage w.mus w.stage x r⟩).trans ?_
    refine Eq.trans ?_ (congrArg (fun p => avg (PMF.map _ p) F') (under_map C E shot g u.2 _ _)).symm
    rw [avg_map, avg_map, avg_map]; rfl
end
theorem fired_flags (E : Sign.Engine) (g k q r) : fired caps E g (E.mock r) k q = Gamma.worth E caps.tries
    (Prod.fst <$> (environment caps g k q).serve (flagging caps E) ([], [])) r 0 :=
  (fired_eq ..).trans ((flagged ..).trans (val_map (flagLaw caps E) Prod.fst (fun b _ => indB b) _ (r, 0)).symm)

/-! ## The rounding error of the new Γ is forgotten beside the shift -/
/-- The run against the simulator, with the vector r moved by the shift. -/
def simulating (k : Holder) (B : Caller D) (r : Fin 128 → ℝ) : Prog Inner Inner.Ans Bool :=
  phases (early call) (fun d q => testing caps (shooting caps engine.toEngine (engine.mock fun i => r i + shift d i) k) k.pk q) false
    (B k.given)
theorem plain_eq (B) : (plain shift).chance B = (avg (unif Mat) fun A => avg (Stock.key.map (image A)) fun T =>
    avg (unif Key) fun rho => avg (gridGaussian caps.bits) fun r =>
      lazy Inner.dist (simulating shift (Sign.bare rho A T) B r) (fun _ => none) true).toReal := by
  refine ((congrArg (fun Γ => Game.chance Γ B) (show plain shift = _ from rfl)).trans (Phase.chance_phases Inner.dist
    (sample (unif Mat) >>= fun A => sample (Stock.key.map (image A)) >>= fun T => sample (plains caps (A, T))) Sign.Plain.given
    (fun k => ((k, Tries.start, fun _ => none), Points.start)) (noting caps (Sign.simulated caps engine.toEngine call) (·.pk))
    (ending (Sign.simulated caps engine.toEngine call) (·.pk)) _
    (fun (d : D) s => (({ s.1.1 with r := fun k => s.1.1.r k + shift d k }, s.1.2), s.2)) (early call) (fun k x hx => ?_)
    (early_rest _) B)).trans ?_
  · rcases x with z | _ | _ <;> try cases hx
    exact (mm ..).trans ((mm ..).trans (congrArg (_ <$> ·) (reading_none call z)))
  refine congrArg _ ((bind_true ..).trans (congrArg _ (funext fun A => (bind_true ..).trans (congrArg _ (funext fun T => ?_)))))
  refine (bind_true ..).trans ((avg_bind' ..).trans (congrArg _ (funext fun rho => (Hops.Core.avg_map ..).trans ?_)))
  refine congrArg _ (funext fun r => congrArg (fun k' => lazy Inner.dist (phases _ k' false _) _ true)
    (funext fun d => funext fun q => ?_))
  exact run_noting caps (Sign.simulated caps engine.toEngine call) (·.pk) (ending (Sign.simulated caps engine.toEngine call) (·.pk)) ..
variable {law shift} in
/-- No answer before the change reads the old Γ, so both draws come after the change. -/
theorem forgets (turn : Turn law shift) (k : Holder) (B : Caller D) (s : Pair) : avg (roundedGamma (gammaCentre s))
    (fun γ => lazy Inner.dist (running (fun d => law d s γ) (fun γ' => shooting caps engine.toEngine
      (engine.mock fun i => γ' i - gammaCentre s i) k) k.pk (B k.given)) (fun _ => none) true) ≤ .ofReal (2 ^ (0.0001 : ℝ)) *
      avg (gridGaussian caps.bits) fun r => lazy Inner.dist (simulating shift k B r) (fun _ => none) true := by
  refine Phase.mean_le _ fun g => ?_
  have e (r) : fixed g (simulating shift k B r) true = _ := Phase.fixed_phases g (Phase.fixed_early fun _ => rfl) ..
  simp only [e, fixed_running]
  rw [upto_avg, upto_avg]
  refine (upto_le _ (e := 0) fun d q => le_of_le_of_eq ?_ (add_zero _).symm).trans_eq (add_zero _)
  have := turn.forgets d s (Prod.fst <$> (environment caps g k q).serve (flagging caps engine.toEngine) ([], []))
  simp only [← fired_flags] at this
  exact this
end Gate

theorem hop13 : Hop13 := fun _ law B => by
  have pos : 0 ≤ eSmooth := by unfold eSmooth; positivity
  have fin := ENNReal.mul_ne_top (ENNReal.pow_ne_top (n := caps.tries) (ENNReal.ofReal_ne_top (r := phi)))
    (Gate.worth_top law .early B)
  rw [Gate.tried_eq _ _ fun _ => rfl, Gate.tried_eq _ _ fun _ => rfl, ← ENNReal.toReal_ofReal pos,
    ← ENNReal.toReal_ofReal phi_nonneg, ← ENNReal.toReal_pow, ← ENNReal.toReal_mul, ← ENNReal.toReal_add fin ENNReal.ofReal_ne_top]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨fin, ENNReal.ofReal_ne_top⟩) ?_
  have bad : avg (Two.Sign.holders engine) (fun k => rough k.pk.A) ≤ .ofReal eSmooth := by
    rw [avg_holders]; simp only [avg_const]
    refine le_of_eq_of_le ?_ smooth_few
    rw [chance, PMF.toOuterMeasure_apply]
    exact tsum_congr fun A => by by_cases s : Smooth A <;> simp [s, rough]
  refine le_trans ?_ (add_le_add_right bad _)
  rw [← avg_mul, ← avg_add, avg_holders, avg_holders]
  refine avg_le_avg fun rho _ => avg_le_avg fun A _ => avg_le_avg fun s _ => avg_le_avg fun γ _ => avg_le_avg fun _ _ => ?_
  unfold rough; split_ifs with G
  exacts [(Gate.worth_early law B _ rfl G).trans le_self_add, (PMF.coe_le_one ..).trans le_add_self]
theorem hop14 : Hop14 := fun _ law _ turn B => by
  have cg : 0 ≤ proved.CG := Real.rpow_nonneg zero_le_two _
  have es : 0 ≤ proved.est := Real.rpow_nonneg zero_le_two _
  rw [Gate.tried_eq _ _ fun _ => rfl, Gate.tried_eq _ _ fun _ => rfl, show (1 - 1 / 450 : ℝ) = 449 / 450 by norm_num]
  refine Phase.of_tangents (by norm_num) ENNReal.toReal_nonneg cg fun t t0 => ?_
  have p := Real.rpow_pos_of_pos t0 (1 - 449 / 450)
  generalize hc : proved.CG * (449 / 450 / t ^ (1 - 449 / 450 : ℝ)) = c
  generalize he : proved.CG * ((1 - 449 / 450) * t / t ^ (1 - 449 / 450 : ℝ)) + proved.est = e
  have c0 : 0 ≤ c := by rw [← hc]; positivity
  have e0 : 0 ≤ e := by rw [← he]; positivity
  have lift {a b : ℝ≥0∞} (ha : a ≠ ⊤) (hb : b ≠ ⊤) : a.toReal ≤ c * b.toReal + e ↔ a ≤ .ofReal c * b + .ofReal e := by
    simpa only [Real.rpow_one, ENNReal.rpow_one] using lift_bound ha hb c0 e0 zero_le_one
  rw [lift (Gate.worth_top law _ B) (Gate.worth_top law _ B), ← avg_mul, ← avg_const (Two.Sign.holders engine) (.ofReal e), ← avg_add]
  refine avg_le_avg fun k hk => ?_
  refine (lazy_le _ _ (Gate.against law .sim B k) (pure false) (.ofReal c) (.ofReal e) fun g => ?_).trans
    (by simp [lazy_pure, Gate.worth])
  refine le_trans ?_ (add_le_add_left le_self_add _)
  rw [Gate.against, Gate.against, Gate.fixed_running, Gate.fixed_running]
  refine upto_le _ fun d q => IdealKeygen.Gate.avg_affine fun γ hγ => (lift (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).1 ?_
  have := IdealKeygen.Gate.gate_near (holders_mem engine hk).1 (turn.near d _ _ (holders_mem engine hk).2 _ hγ) fun _ =>
    Gate.environment caps g (reset γ k) q
  rw [completes_eq, completes_eq, ← Gate.fired_eq, ← Gate.fired_eq] at this
  refine this.trans ?_
  rw [← hc, ← he, ← add_assoc, mul_assoc, ← mul_add]
  exact add_le_add_left (mul_le_mul_of_nonneg_left (Phase.tangent (by norm_num) (by norm_num) t0 ENNReal.toReal_nonneg) cg) _
theorem hop15 : Hop15 := fun _ law shift turn B => by
  have fr : 0 ≤ proved.Fρ := Real.rpow_nonneg zero_le_two _
  have ps : 0 ≤ keyTestRate⁻¹ := inv_nonneg.2 ENNReal.toReal_nonneg
  have top : (avg (unif Mat) fun A => avg (Stock.key.map (image A)) fun T => avg (unif Key) fun rho =>
      avg (gridGaussian caps.bits) fun r => lazy Inner.dist (Gate.simulating shift (Sign.bare rho A T) B r) (fun _ => none) true) ≠ ⊤ :=
    top_of fun _ => avg_le_one fun _ => avg_le_one fun _ => avg_le_one fun _ => PMF.coe_le_one _ _
  rw [Gate.tried_eq _ _ fun _ => rfl, Gate.plain_eq, show proved.eγ = 0 from rfl, zero_add,
    ← ENNReal.toReal_ofReal (mul_nonneg fr ps), ← ENNReal.toReal_mul]
  refine ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top top) ?_
  rw [avg_holders, Sign.avg_comm, ← avg_mul]
  refine avg_le_avg fun A _ => ?_
  rw [Hops.Core.avg_map, Sign.avg_comm Stock.key, ← avg_mul]
  refine avg_le_avg fun rho _ => ?_
  rw [ENNReal.ofReal_mul fr, mul_assoc]
  refine le_trans ?_ (mul_le_mul_right (avg_le_of_le keyed_le _) _)
  rw [← avg_mul]
  refine avg_le_avg fun s _ => le_of_eq_of_le (congrArg _ (funext fun γ => ?_))
    (Gate.forgets turn (Sign.bare rho A (image A s)) B s)
  refine Eq.trans (congrArg _ (funext fun _ => ?_)) (avg_const Lock.secrets _)
  rfl
end Graupel.Tamper.Strong
