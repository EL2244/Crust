import Graupel.Proof.IdealKeygen.LowCore
import Graupel.Proof.Strong.Release.SignCore
import Graupel.Turns.Keys.Proof.Tokens.Set
import Graupel.Turns.Keys.Strong.Proof.LowPlan
open Common.Hop Graupel.Rejection
/-! # After key generation, the strong forms: the rejection test at the moved Γ -/
noncomputable section
namespace Graupel.Turns.Keys.Strong
open Classical Function Common Graupel.Proof Graupel.Proof.Sign
open Common (Game)
open Graupel (Key)
open Graupel.Tamper (Named any upto upto_le upto_avg mm)
open Graupel.Tamper.Phase (phases early heard settled early_rest reading_none)
open Graupel.IdealKeygen.Gate (avg_affine)
open Graupel.Release.Marks (Points testing noting fixed_serving yields_beaten picks_step run_noting)
open Graupel.Proof.Hops.Core (avg_bind' avg_mul avg_add avg_le_of_le)
open Graupel.Proof.Two.Sign (avg_holders holders_mem)
open Graupel.Proof.Actual (proved)
open WithTokens (Moved move gamma chance_gamma)
open scoped ENNReal
attribute [local irreducible] Signer.least offsetPoint firstGood
namespace Gate
variable {β γ D : Type} (o : Origin)

abbrev Caller := Sign.Given → Prog (Sign.Call Inner (Fin 8) ⊕ Moved o) (Named InReply (Moved o)) Sign.Output
/-- The run against the code c, which is made from a value that the change draws. -/
def running (μ : D → PMF γ) (c : D → γ → Sign.Code Inner.Ans Inner.Ans β (Fin 8) Unit Cover) (pk : PK) :
    Prog (Sign.Call Inner (Fin 8) ⊕ D) (Named InReply D) Sign.Output → Prog Inner Inner.Ans Bool :=
  phases (early call) (fun d q => sample (μ d) >>= fun b => testing caps (c d b) pk q) false
theorem fixed_running (g : (z : Inner) → z.Ans) (μ : D → PMF γ)
    (c : D → γ → Sign.Code Inner.Ans Inner.Ans β (Fin 8) Unit Cover) (pk p) : fixed g (running μ c pk p) true =
      upto (heard g) (fun d q => avg (μ d) fun b => fixed g (testing caps (c d b) pk q) true) p :=
  (Tamper.Phase.fixed_phases g (Tamper.Phase.fixed_early fun _ => rfl) ..).trans
    (congrArg (upto _ · p) (funext₂ fun _ _ => bind_true ..))
def facing (m : Mode) (B : Caller o) (k : Holder) : Prog Inner Inner.Ans Bool :=
  running (fun d => gamma o d k.s k.γ) (fun _ γ => code caps engine.toEngine m { k with γ }) k.pk (B k.given)
def value (m : Mode) (B : Caller o) (k : Holder) : ℝ≥0∞ := lazy Inner.dist (facing o m B k) (fun _ => none) true
/-- The game on fresh blocks, before the change is added. -/
abbrev unmoved (m : Mode) : Game Sign.Given InReply Sign.Output := .on Inner.dist
  ((fun k => (k.given, (k, Tries.start, fun _ => none), Points.start)) <$> sample (Two.Sign.holders engine))
  (noting caps (code caps engine.toEngine m) (·.pk)) (Graupel.Release.Marks.ending (code caps engine.toEngine m) (·.pk))
theorem bare_eq (m : Mode) : bare' o m = Tamper.late (unmoved m) Sign.Call.isOra any false
    fun (d : Moved o) s => (fun k => (true, (k, s.1.2), s.2)) <$> sample (move o d s.1.1) := by
  refine congrArg (fun l => Tamper.late (Graupel.Release.relast (unmoved m) l) Sign.Call.isOra any false
    fun (d : Moved o) s => (fun k => (true, (k, s.1.2), s.2)) <$> sample (move o d s.1.1)) (funext₂ fun y s => ?_)
  refine (congrArg (_ <$> ·) (if_neg id)).trans ?_
  simp only [Graupel.Release.Marks.tried, Game.on, decide_true, Bool.and_true, id_map']
  exact id_map (f := Prog (Empty ⊕ Inner) (Two Nothing Inner.Ans)) _
theorem tried_eq (m : Mode) (reads : ∀ k, (code caps engine.toEngine m k).ora = reading call) (B) :
    Game.chance (bare' o m) B = (avg (Two.Sign.holders engine) (value o m B)).toReal := by
  rw [bare_eq]
  refine (chance_gamma o (unmoved m) _ _ (·.1.1) (fun k s => ((k, s.1.2), s.2)) B).trans ((IdealKeygen.chance_phases Inner.dist
    (sample (Two.Sign.holders engine)) Holder.given (fun k => ((k, Tries.start, fun _ => none), Points.start))
    (noting caps (code caps engine.toEngine m) (·.pk)) _ _ (fun d s => gamma o d s.1.1.s s.1.1.γ)
    (fun _ γ s => (({ s.1.1 with γ }, s.1.2), s.2)) (early call) (fun k x hx => ?_) (early_rest _) B).trans
      (congrArg _ ((bind_true ..).trans (congrArg _ (funext fun k => ?_)))))
  · rcases x with z | _ | _ <;> try cases hx
    refine (mm ..).trans ((mm ..).trans ?_)
    rw [reads, reading_none]; rfl
  · refine congrArg (fun k' => lazy Inner.dist (phases _ k' false _) _ true) (funext₂ fun d q => bind_congr fun γ => ?_)
    exact run_noting caps (code caps engine.toEngine m) (·.pk) (Graupel.Release.Marks.ending (code caps engine.toEngine m) (·.pk)) { k with γ } q
      (.start, fun _ => none)
theorem value_top (m B) : avg (Two.Sign.holders engine) (value o m B) ≠ ⊤ := top_of fun _ => PMF.coe_le_one _ _
theorem value_early (B k) (T : k.T = image k.pk.A k.s) (G : Smooth k.pk.A) :
    value o .hidden B k ≤ .ofReal phi ^ caps.tries * value o .early B k := by
  refine (lazy_le _ _ (facing o .early B k) (pure false) (.ofReal phi ^ caps.tries) 0 fun g => ?_).trans (by simp [lazy_pure, value])
  refine le_trans ?_ (le_self_add.trans le_self_add)
  rw [facing, facing, fixed_running, fixed_running, ← add_zero (_ * _)]
  refine upto_le _ fun d q => avg_affine fun γ _ => ?_
  rw [add_zero, testing, testing, Graupel.Release.Marks.running, Graupel.Release.Marks.running, fixed_run, fixed_run]
  refine val_le_scaled (fun s s' : _ × Points => Twins engine.toEngine s.1 s'.1 ∧ s.2 = s'.2) (fun s => Sign.left caps engine.toEngine s.1)
    (fun y s t h => ?_) (fun x s t F F' h u => ?_) _ _ _ ⟨⟨rfl, rfl, rfl, rfl, fun _ => trivial⟩, rfl⟩
  · have a (s : Cover) := yields_read (ev := (fixed g : Prog Inner Inner.Ans Bool → _)) (Yields.call g) s
    rw [(yields_beaten s.2 k.pk (hash := (code caps engine.toEngine .hidden { k with γ }).hash s.1.2) (a s.1.2) y).fixed,
      (yields_beaten t.2 k.pk (hash := (code caps engine.toEngine .early { k with γ }).hash t.1.2) (a t.1.2) y).fixed, h.1.set, h.2]
    exact le_mul_of_one_le_left' (one_le_pow₀ (ENNReal.one_le_ofReal.2 one_le_phi))
  · rw [fixed_serving, fixed_serving, avg_map, avg_map]
    exact picks_step caps engine.toEngine g { k with γ } T G x _ _ _ _ h.1 fun r a b w p =>
      u r (a, _) (b, _) ⟨w, h.2 ▸ s.2.next_alike _ h.1.stage w.mus x r p⟩

/-! ## The game on attempts at a fixed table -/
section
variable (C : Caps) (E : Sign.Engine) (g : (z : Inner) → z.Ans) (shot : E.Shot) (k : Holder)
  (p : Prog (Sign.Call Inner (Fin 8)) InReply Sign.Output)
def environment : Prog Rejection.Call Rejection.Call.Reply Bool := (testing C (aiming C k) k.pk p).via (settled g)
def fired : ℝ≥0∞ := fixed g (testing C (shooting C E shot k) k.pk p) true
theorem fired_eq : fired C E g shot k p = val (answers C E shot) (fun b _ => indB b) (environment C g k p) ([], []) := by
  rw [environment, Tamper.Phase.val_settled, fired, testing, testing, Graupel.Release.Marks.running, Graupel.Release.Marks.running,
    fixed_run, fixed_nest]
  refine val_eq_rel (fun (s : _ × Points) (u : (_ × Points) × _) => Sign.Joined E s.1 (u.1.1, u.2) ∧ s.2 = u.1.2)
    (fun y s u h => ?_) (fun x s u F F' h e => ?_) _ _ _ ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, .slnil⟩, rfl⟩
  · have a := yields_read (ev := (fixed g : Prog Inner Inner.Ans Bool → _)) (Yields.call g) s.1.2
    rw [(yields_beaten s.2 k.pk (hash := (shooting C E shot k).hash s.1.2) a y).fixed, fixed_map, h.1.set, h.2]
    have := yields_beaten u.1.2 k.pk (hash := (aiming C k).hash u.1.1.2) (under_read (δ := Bool) C E shot g u.2 u.1.1.2) y pure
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

/-! ## The moved Γ -/
theorem moved_near {s : Pair} {γ₀ γ : Gamma} (h₀ : γ₀ ∈ (roundedGamma (gammaCentre s)).support) (d : Moved o)
    (h : γ ∈ (gamma o d s γ₀).support) : ∑ k, ((γ k : ℤ) - gammaCentre s k) ^ 2 ≤ (109000 : ℝ) ^ 2 := by
  cases o
  · obtain rfl := (PMF.mem_support_pure_iff ..).1 h; exact Tamper.Phase.moved_near h₀ d
  · obtain ⟨_, a, rfl⟩ := (PMF.mem_support_map_iff ..).1 h; exact IdealKeygen.Gate.moved_near d a
theorem drift (d : Moved o) (s : Pair) (P) : avg (roundedGamma (gammaCentre s)) (fun γ₀ => avg (gamma o d s γ₀) fun γ =>
    Gamma.worth engine.toEngine caps.tries P (fun k => γ k - gammaCentre s k) 0) ≤ .ofReal (2 ^ (0.0001 : ℝ)) *
      avg (gridGaussian caps.bits) fun r => Gamma.worth engine.toEngine caps.tries P (fun k => r k + slide o d k) 0 := by
  cases o
  · refine le_of_eq_of_le (congrArg _ (funext fun γ => (avg_pure ..).trans (congrArg (Gamma.worth _ _ P · 0) (funext fun k => ?_))))
      (Tamper.Phase.drift le_rfl (by decide) Tamper.Phase.rates d _ P)
    simp only [Tamper.Phase.drifted, Pi.add_apply, Int.cast_add]; ring
  · refine le_of_eq_of_le ?_ (IdealKeygen.Gate.drift le_rfl (by decide) Tamper.Phase.rates d (fun i => gammaCentre s i + d.1.1 i) P)
    simp only [gamma, avg_const, Hops.Core.avg_map]
    refine congrArg _ (funext fun γ => congrArg (Gamma.worth _ _ P · 0) (funext fun k => ?_))
    simp only [IdealKeygen.Gate.drifted, Pi.add_apply, Int.cast_add]; ring
/-- The run against the simulator, with the vector r moved by the change. -/
def simulating (k : Holder) (B : Caller o) (r : Fin 128 → ℝ) : Prog Inner Inner.Ans Bool := phases (early call)
  (fun d q => testing caps (shooting caps engine.toEngine (engine.mock fun i => r i + slide o d i) k) k.pk q) false (B k.given)
theorem plain_eq (B) : Game.chance (plain o) B = (avg (unif Mat) fun A => avg (Stock.key.map (image A)) fun T => avg (unif Key) fun rho =>
    avg (gridGaussian caps.bits) fun r => lazy Inner.dist (simulating o (Sign.bare rho A T) B r) (fun _ => none) true).toReal := by
  refine (Tamper.Phase.chance_phases Inner.dist
    (sample (unif Mat) >>= fun A => sample (Stock.key.map (image A)) >>= fun T => sample (plains caps (A, T))) Sign.Plain.given
    (fun k => ((k, Tries.start, fun _ => none), Points.start)) (noting caps (Sign.simulated caps engine.toEngine call) (·.pk))
    (Graupel.Release.Marks.ending (Sign.simulated caps engine.toEngine call) (·.pk)) _
    (fun (d : Moved o) s => (({ s.1.1 with r := fun k => s.1.1.r k + slide o d k }, s.1.2), s.2)) (early call) (fun k x hx => ?_)
    (early_rest _) B).trans ?_
  · rcases x with z | _ | _ <;> try cases hx
    exact (mm ..).trans ((mm ..).trans (congrArg (_ <$> ·) (reading_none call z)))
  refine congrArg _ ((bind_true ..).trans (congrArg _ (funext fun A => (bind_true ..).trans (congrArg _ (funext fun T => ?_)))))
  refine (bind_true ..).trans ((avg_bind' ..).trans (congrArg _ (funext fun rho => (Hops.Core.avg_map ..).trans ?_)))
  refine congrArg _ (funext fun r => congrArg (fun k' => lazy Inner.dist (phases _ k' false _) _ true)
    (funext fun d => funext fun q => ?_))
  exact run_noting caps (Sign.simulated caps engine.toEngine call) (·.pk) (Graupel.Release.Marks.ending (Sign.simulated caps engine.toEngine call) (·.pk)) ..
theorem forgets (k : Holder) (B : Caller o) (s : Pair) : avg (roundedGamma (gammaCentre s)) (fun γ₀ => lazy Inner.dist
    (running (fun d => gamma o d s γ₀) (fun _ γ => shooting caps engine.toEngine (engine.mock fun i => γ i - gammaCentre s i) k) k.pk
      (B k.given)) (fun _ => none) true) ≤ .ofReal (2 ^ (0.0001 : ℝ)) *
      avg (gridGaussian caps.bits) fun r => lazy Inner.dist (simulating o k B r) (fun _ => none) true := by
  refine Tamper.Phase.mean_le _ fun g => ?_
  have e (r) : fixed g (simulating o k B r) true = _ := Tamper.Phase.fixed_phases g (Tamper.Phase.fixed_early fun _ => rfl) ..
  simp only [e, fixed_running]
  rw [upto_avg, upto_avg]
  refine (upto_le _ (e := 0) fun d q => le_of_le_of_eq ?_ (add_zero _).symm).trans_eq (add_zero _)
  have := drift o d s (Prod.fst <$> (environment caps g k q).serve (flagging caps engine.toEngine) ([], []))
  simp only [← fired_flags] at this
  exact this
end Gate

theorem hop13 : Hop13 := fun o B => by
  have pos : 0 ≤ eSmooth := by unfold eSmooth; positivity
  have fin := ENNReal.mul_ne_top (ENNReal.pow_ne_top (n := caps.tries) (ENNReal.ofReal_ne_top (r := phi))) (Gate.value_top o .early B)
  rw [Gate.tried_eq o _ fun _ => rfl, Gate.tried_eq o _ fun _ => rfl, ← ENNReal.toReal_ofReal pos, ← ENNReal.toReal_ofReal phi_nonneg,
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
  exacts [(Gate.value_early o B _ rfl G).trans le_self_add, (PMF.coe_le_one ..).trans le_add_self]
theorem hop14 : Hop14 := fun o B => by
  have cg : 0 ≤ proved.CG := Real.rpow_nonneg zero_le_two _
  have es : 0 ≤ proved.est := Real.rpow_nonneg zero_le_two _
  rw [Gate.tried_eq o _ fun _ => rfl, Gate.tried_eq o _ fun _ => rfl, show (1 - 1 / 450 : ℝ) = 449 / 450 by norm_num]
  refine Tamper.Phase.of_tangents (by norm_num) ENNReal.toReal_nonneg cg fun t t0 => ?_
  have p := Real.rpow_pos_of_pos t0 (1 - 449 / 450)
  generalize hc : proved.CG * (449 / 450 / t ^ (1 - 449 / 450 : ℝ)) = c
  generalize he : proved.CG * ((1 - 449 / 450) * t / t ^ (1 - 449 / 450 : ℝ)) + proved.est = e
  have c0 : 0 ≤ c := by rw [← hc]; positivity
  have e0 : 0 ≤ e := by rw [← he]; positivity
  have lift {a b : ℝ≥0∞} (ha : a ≠ ⊤) (hb : b ≠ ⊤) : a.toReal ≤ c * b.toReal + e ↔ a ≤ .ofReal c * b + .ofReal e := by
    simpa only [Real.rpow_one, ENNReal.rpow_one] using lift_bound ha hb c0 e0 zero_le_one
  rw [lift (Gate.value_top o _ B) (Gate.value_top o _ B), ← avg_mul, ← avg_const (Two.Sign.holders engine) (.ofReal e), ← avg_add]
  refine avg_le_avg fun k hk => ?_
  refine (lazy_le _ _ (Gate.facing o .sim B k) (pure false) (.ofReal c) (.ofReal e) fun g => ?_).trans (by simp [lazy_pure, Gate.value])
  refine le_trans ?_ (add_le_add_left le_self_add _)
  rw [Gate.facing, Gate.facing, Gate.fixed_running, Gate.fixed_running]
  refine upto_le _ fun d q => avg_affine fun γ hγ => (lift (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).1 ?_
  have := IdealKeygen.Gate.gate_near (holders_mem engine hk).1 (Gate.moved_near o (holders_mem engine hk).2 d hγ) fun _ =>
    Gate.environment caps g { k with γ } q
  rw [completes_eq, completes_eq, ← Gate.fired_eq, ← Gate.fired_eq] at this
  refine this.trans ?_
  rw [← hc, ← he, ← add_assoc, mul_assoc, ← mul_add]
  exact add_le_add_left (mul_le_mul_of_nonneg_left (Tamper.Phase.tangent (by norm_num) (by norm_num) t0 ENNReal.toReal_nonneg) cg) _
theorem hop15 : Hop15 := fun o B => by
  have fr : 0 ≤ proved.Fρ := Real.rpow_nonneg zero_le_two _
  have ps : 0 ≤ keyTestRate⁻¹ := inv_nonneg.2 ENNReal.toReal_nonneg
  have top : (avg (unif Mat) fun A => avg (Stock.key.map (image A)) fun T => avg (unif Key) fun rho =>
      avg (gridGaussian caps.bits) fun r => lazy Inner.dist (Gate.simulating o (Sign.bare rho A T) B r) (fun _ => none) true) ≠ ⊤ :=
    top_of fun _ => avg_le_one fun _ => avg_le_one fun _ => avg_le_one fun _ => PMF.coe_le_one _ _
  rw [Gate.tried_eq o _ fun _ => rfl, Gate.plain_eq, show proved.eγ = 0 from rfl, zero_add, ← ENNReal.toReal_ofReal (mul_nonneg fr ps),
    ← ENNReal.toReal_mul]
  refine ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top top) ?_
  rw [avg_holders, Sign.avg_comm, ← avg_mul]
  refine avg_le_avg fun A _ => ?_
  rw [Hops.Core.avg_map, Sign.avg_comm Stock.key, ← avg_mul]
  refine avg_le_avg fun rho _ => ?_
  rw [ENNReal.ofReal_mul fr, mul_assoc]
  refine le_trans ?_ (mul_le_mul_right (avg_le_of_le keyed_le _) _)
  rw [← avg_mul]
  refine avg_le_avg fun s _ => le_of_eq_of_le (congrArg _ (funext fun γ => ?_)) (Gate.forgets o (Sign.bare rho A (image A s)) B s)
  refine Eq.trans (congrArg _ (funext fun D => ?_)) (avg_const Lock.secrets _)
  rfl
end Graupel.Turns.Keys.Strong
