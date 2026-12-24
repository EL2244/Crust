import Graupel.Adaptive.Keys.Proof.SignEndsForger
import Graupel.Proof.IdealKeygen.LowCore
import Graupel.Proof.Tamper.Drift
import Graupel.Proof.Tamper.Early
open Common.Hop Graupel.Rejection
/-! # After the ideal key generation, at the opening: the rejection test at the drawn and moved Γ -/
noncomputable section
namespace Graupel.Adaptive.After.Opened
open Classical Function Common Graupel.Proof Graupel.Proof.Sign
open Graupel (Key)
open Graupel.IdealKeygen (Drift cutGamma sampled)
open Graupel.IdealKeygen.Gate (avg_affine gate_near moved_near drifted drift)
open Graupel.Tamper (Named any upto upto_le upto_avg mm bm)
open Graupel.Tamper.Phase (phases early heard early_rest reading_none fixed_phases fixed_early)
open Graupel.Proof.Hops.Core (avg_bind' avg_mul avg_add avg_le_of_le)
open Graupel.Proof.Two.Sign (avg_holders holders_mem)
open Graupel.Proof.Actual (proved)
open scoped ENNReal
attribute [local irreducible] Signer.least offsetPoint firstGood
variable {β γ : Type}

/-- The static games on fresh blocks, where the change draws Γ on the named coset and moves it. -/
def tried (m : Mode) := sampled (Two.Sign.tried caps engine m) Sign.Call.isOra any false
  (fun (d : Drift) s => cutGamma s.1.s d.1) fun d γ s => (d.set γ s.1, s.2)
/-- The amount by which r moves. -/
def offset (d : Drift) (k : Fin 128) : ℝ := d.1.1 k + d.2.1 k
/-- The run against the code c, which is made from a value that the change draws. -/
def running (μ : Drift → PMF γ) (c : Drift → γ → Sign.Code Inner.Ans Inner.Ans β (Fin 8) Unit Cover) (pk : PK) :
    Prog (Sign.Call Inner (Fin 8) ⊕ Drift) (Named InReply Drift) Sign.Output → Prog Inner Inner.Ans Bool :=
  phases (early call) (fun d q => sample (μ d) >>= fun b => run (c d b) caps pk ((c d b).forges pk) q (.start, fun _ => none)) false
theorem fixed_running (g : (z : Inner) → z.Ans) (μ : Drift → PMF γ)
    (c : Drift → γ → Sign.Code Inner.Ans Inner.Ans β (Fin 8) Unit Cover) (pk p) : fixed g (running μ c pk p) true = upto (heard g)
      (fun d q => avg (μ d) fun b => fixed g (run (c d b) caps pk ((c d b).forges pk) q (.start, fun _ => none)) true) p :=
  (fixed_phases g (fixed_early fun _ => rfl) ..).trans (congrArg (upto _ · p) (funext₂ fun _ _ => bind_true ..))
def against (m : Mode) (B : Caller Drift) (k : Holder) : Prog Inner Inner.Ans Bool :=
  running (fun d => cutGamma k.s d.1) (fun d γ => code caps engine.toEngine m (d.set γ k)) k.pk (B k.given)
def worth (m : Mode) (B : Caller Drift) (k : Holder) : ℝ≥0∞ := lazy Inner.dist (against m B k) (fun _ => none) true
theorem tried_eq (m : Mode) (reads : ∀ k, (code caps engine.toEngine m k).ora = reading call) (B) :
    Game.chance (tried m) B = (avg (Two.Sign.holders engine) (worth m B)).toReal := by
  refine (IdealKeygen.chance_phases Inner.dist (sample (Two.Sign.holders engine)) Holder.given (fun k => (k, Tries.start, fun _ => none))
    (Sign.hosting caps (code caps engine.toEngine m) (·.pk)) _ _ (fun (d : Drift) s => cutGamma s.1.s d.1) (fun d γ s => (d.set γ s.1, s.2))
    (early call) (fun k x hx => ?_) (early_rest _) B).trans (congrArg _ ((bind_true ..).trans (congrArg _ (funext fun k => ?_))))
  · rcases x with z | _ | _ <;> try cases hx
    refine (mm ..).trans ?_
    rw [reads, reading_none]; rfl
  · refine congrArg (fun k' => lazy Inner.dist (phases _ k' false _) _ true) (funext₂ fun d q => bind_congr fun γ => ?_)
    refine (congrArg (· >>= _) (serve_hosting ..)).trans ((bm ..).trans (bind_congr fun r => ?_))
    simp only [decide_true, Bool.and_true, id_map']; rfl
theorem worth_top (m B) : avg (Two.Sign.holders engine) (worth m B) ≠ ⊤ := top_of fun _ => PMF.coe_le_one _ _
theorem worth_early (B k) (T : k.T = image k.pk.A k.s) (G : Smooth k.pk.A) :
    worth .hidden B k ≤ .ofReal phi ^ caps.tries * worth .early B k := by
  refine (lazy_le _ _ (against .early B k) (pure false) (.ofReal phi ^ caps.tries) 0 fun g => ?_).trans (by simp [lazy_pure, worth])
  refine le_trans ?_ (le_self_add.trans le_self_add)
  rw [against, against, fixed_running, fixed_running, ← add_zero (_ * _)]
  refine upto_le _ fun d q => avg_affine fun γ _ => ?_
  rw [add_zero, run, run, fixed_run, fixed_run]
  refine val_le_scaled (Twins engine.toEngine) (left caps engine.toEngine) (fun o s t h => ?_)
    (twins_step caps engine.toEngine g (d.set γ k) T G) _ _ _ ⟨rfl, rfl, rfl, rfl, fun _ => trivial⟩
  have y (s : Cover) := yields_read (ev := (fixed g : Prog Inner Inner.Ans Bool → _)) (Yields.call g) s
  rw [(yields_forges _ _ o s (y s.2)).fixed, (yields_forges _ _ o t (y t.2)).fixed, h.set, h.mus]
  exact le_mul_of_one_le_left' (one_le_pow₀ (ENNReal.one_le_ofReal.2 one_le_phi))
/-- The run against the simulator, with the vector r moved by the change. -/
def simulating (k : Holder) (B : Caller Drift) (r : Fin 128 → ℝ) : Prog Inner Inner.Ans Bool :=
  phases (early call) (fun d q => let c := shooting caps engine.toEngine (engine.mock (drifted d r)) k
    run c caps k.pk (c.forges k.pk) q (.start, fun _ => none)) false (B k.given)
theorem plain_eq (B) : (plain offset).chance B = (avg (unif Mat) fun A => avg (Stock.key.map (image A)) fun T => avg (unif Key) fun rho =>
    avg (gridGaussian caps.bits) fun r => lazy Inner.dist (simulating (Sign.bare rho A T) B r) (fun _ => none) true).toReal := by
  refine (Tamper.Phase.chance_phases Inner.dist
    (sample (unif Mat) >>= fun A => sample (Stock.key.map (image A)) >>= fun T => sample (plains caps (A, T))) Sign.Plain.given
    (fun k => (k, Tries.start, fun _ => none)) (Sign.hosting caps (Sign.simulated caps engine.toEngine call) (·.pk))
    (fun o s => (Sign.simulated caps engine.toEngine call s.1).forges s.1.pk o s.2) _
    (fun (d : Drift) s => (shift offset d s.1, s.2)) (early call) (fun k x hx => ?_) (early_rest _) B).trans ?_
  · rcases x with z | _ | _ <;> try cases hx
    exact (mm ..).trans (congrArg (_ <$> ·) (reading_none call z))
  refine congrArg _ ((bind_true ..).trans (congrArg _ (funext fun A => (bind_true ..).trans (congrArg _ (funext fun T => ?_)))))
  refine (bind_true ..).trans ((avg_bind' ..).trans (congrArg _ (funext fun rho => (Hops.Core.avg_map ..).trans ?_)))
  refine congrArg _ (funext fun r => congrArg (fun k' => lazy Inner.dist (phases _ k' false _) _ true)
    (funext fun d => funext fun q => ?_))
  exact (congrArg (· >>= _) (serve_hosting ..)).trans (bm ..)
theorem forgets (μ : PMF γ) (k : Holder) (B : Caller Drift) (s : Pair) : avg μ (fun _ => lazy Inner.dist (running (fun d => cutGamma s d.1)
    (fun d γ => shooting caps engine.toEngine (engine.mock (drifted d fun i => γ i - (gammaCentre s i + d.1.1 i))) k) k.pk (B k.given))
    (fun _ => none) true) ≤ .ofReal (2 ^ (0.0001 : ℝ)) *
      avg (gridGaussian caps.bits) fun r => lazy Inner.dist (simulating k B r) (fun _ => none) true := by
  refine Tamper.Phase.mean_le _ fun g => ?_
  have e (r) : fixed g (simulating k B r) true = _ := fixed_phases g (fixed_early fun _ => rfl) ..
  simp only [e]
  rw [avg_const, fixed_running, upto_avg]
  refine (upto_le _ (e := 0) fun d q => le_of_le_of_eq ?_ (add_zero _).symm).trans_eq (add_zero _)
  have := drift (E := engine.toEngine) (N := caps.tries) (bits := caps.bits) le_rfl (by decide) Tamper.Phase.rates d
    (fun i => gammaCentre s i + d.1.1 i)
    (Prod.fst <$> (Tamper.Phase.environment caps g k q).serve (flagging caps engine.toEngine) ([], []))
  simp only [← Tamper.Phase.fired_flags] at this
  exact this

theorem hop13 (B) : Game.chance (tried .hidden) B ≤ phi ^ caps.tries * Game.chance (tried .early) B + eSmooth := by
  have pos : 0 ≤ eSmooth := by unfold eSmooth; positivity
  have fin := ENNReal.mul_ne_top (ENNReal.pow_ne_top (n := caps.tries) (ENNReal.ofReal_ne_top (r := phi))) (worth_top .early B)
  rw [tried_eq _ fun _ => rfl, tried_eq _ fun _ => rfl, ← ENNReal.toReal_ofReal pos, ← ENNReal.toReal_ofReal phi_nonneg,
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
  exacts [(worth_early B _ rfl G).trans le_self_add, (PMF.coe_le_one ..).trans le_add_self]
theorem hop14 (B) : Game.chance (tried .early) B ≤ proved.CG * Game.chance (tried .sim) B ^ (1 - 1 / 450 : ℝ) + proved.est := by
  have cg : 0 ≤ proved.CG := Real.rpow_nonneg zero_le_two _
  have es : 0 ≤ proved.est := Real.rpow_nonneg zero_le_two _
  rw [tried_eq _ fun _ => rfl, tried_eq _ fun _ => rfl, show (1 - 1 / 450 : ℝ) = 449 / 450 by norm_num]
  refine Tamper.Phase.of_tangents (by norm_num) ENNReal.toReal_nonneg cg fun t t0 => ?_
  have p := Real.rpow_pos_of_pos t0 (1 - 449 / 450)
  generalize hc : proved.CG * (449 / 450 / t ^ (1 - 449 / 450 : ℝ)) = c
  generalize he : proved.CG * ((1 - 449 / 450) * t / t ^ (1 - 449 / 450 : ℝ)) + proved.est = e
  have c0 : 0 ≤ c := by rw [← hc]; positivity
  have e0 : 0 ≤ e := by rw [← he]; positivity
  have lift {a b : ℝ≥0∞} (ha : a ≠ ⊤) (hb : b ≠ ⊤) : a.toReal ≤ c * b.toReal + e ↔ a ≤ .ofReal c * b + .ofReal e := by
    simpa only [Real.rpow_one, ENNReal.rpow_one] using lift_bound ha hb c0 e0 zero_le_one
  rw [lift (worth_top _ B) (worth_top _ B), ← avg_mul, ← avg_const (Two.Sign.holders engine) (.ofReal e), ← avg_add]
  refine avg_le_avg fun k hk => ?_
  refine (lazy_le _ _ (against .sim B k) (pure false) (.ofReal c) (.ofReal e) fun g => ?_).trans (by simp [lazy_pure, worth])
  refine le_trans ?_ (add_le_add_left le_self_add _)
  rw [against, against, fixed_running, fixed_running]
  refine upto_le _ fun d q => avg_affine fun γ hγ => ?_
  refine (lift (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).1 ?_
  have := gate_near (holders_mem engine hk).1 (moved_near d hγ) fun _ => Tamper.Phase.environment caps g (d.set γ k) q
  rw [completes_eq, completes_eq, ← Tamper.Phase.fired_eq, ← Tamper.Phase.fired_eq] at this
  refine this.trans ?_
  rw [← hc, ← he, ← add_assoc, mul_assoc, ← mul_add]
  exact add_le_add_left (mul_le_mul_of_nonneg_left (Tamper.Phase.tangent (by norm_num) (by norm_num) t0 ENNReal.toReal_nonneg) cg) _
theorem hop15 (B) : Game.chance (tried .sim) B ≤ proved.eγ + proved.Fρ * keyTestRate⁻¹ * (plain offset).chance B := by
  have fr : 0 ≤ proved.Fρ := Real.rpow_nonneg zero_le_two _
  have ps : 0 ≤ keyTestRate⁻¹ := inv_nonneg.2 ENNReal.toReal_nonneg
  have top : (avg (unif Mat) fun A => avg (Stock.key.map (image A)) fun T => avg (unif Key) fun rho =>
      avg (gridGaussian caps.bits) fun r => lazy Inner.dist (simulating (Sign.bare rho A T) B r) (fun _ => none) true) ≠ ⊤ :=
    top_of fun _ => avg_le_one fun _ => avg_le_one fun _ => avg_le_one fun _ => PMF.coe_le_one _ _
  rw [tried_eq _ fun _ => rfl, plain_eq, show proved.eγ = 0 from rfl, zero_add, ← ENNReal.toReal_ofReal (mul_nonneg fr ps),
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
    (forgets (roundedGamma (engine.centre s)) (Sign.bare rho A (image A s)) B s)
  refine Eq.trans (congrArg _ (funext fun D => ?_)) (avg_const Lock.secrets _)
  refine congrArg (fun c => lazy Inner.dist (running _ c _ _) _ true) (funext₂ fun d γ' => ?_)
  refine congrArg (fun r => shooting caps engine.toEngine (engine.mock r) (Sign.bare rho A (image A s))) (funext fun i => ?_)
  show ((γ' + d.2.1) i : ℤ) - gammaCentre s i = _
  simp only [drifted, Pi.add_apply, Int.cast_add]
  ring
end Graupel.Adaptive.After.Opened
