import Graupel.Proof.Release.SignBase
import Graupel.Proof.TwoSignCoreFlag
open Common.Hop Graupel.Rejection
/-! # Graupel: the rejection test, for the count at a true release -/
noncomputable section
namespace Graupel.Release
open Classical Function Common Graupel.Proof Graupel.Proof.Games Graupel.Proof.Hops Graupel.Proof.Hops.Tool Graupel.Proof.Sign
open Graupel (Key)
open Graupel.Proof.Hops.Core (avg_bind' avg_mul avg_add avg_le_of_le)
open Graupel.Proof.Two.Sign (avg_holders holders_mem)
open scoped ENNReal
attribute [local irreducible] Signer.least offsetPoint firstGood

section
variable {Q β : Type} {R : Q → Type} (C : Caps)
/-- The signature is valid, and its message was not released. -/
abbrev verdict (c : Sign.Code R Inner.Ans β (Fin 8) Unit Cover) (pk : PK) (o : Sign.Output) (s : (Tries β × Cover) × Freed) :
    Prog Q R Bool := c.forges pk o (listed s)
/-- The run against the code c, with this verdict. -/
def testing (c : Sign.Code R Inner.Ans β (Fin 8) Unit Cover) (pk : PK) (p : Prog (Sign.Call Inner (Fin 8)) InReply Sign.Output) :
    Prog Q R Bool := running c C pk (verdict c pk) p (.start, fun _ => none)
variable (E : Sign.Engine)
/-- The chance that the caller forges against the holder k. -/
def worth (m : Mode) (B : Sign.Given → Prog (Sign.Call Inner (Fin 8)) InReply Sign.Output) (k : Holder) : ℝ≥0∞ :=
  lazy Inner.dist (testing C (code C E m k) k.pk (B k.given)) (fun _ => none) true
theorem worth_le (B k) (T : k.T = image k.pk.A k.s) (G : Smooth k.pk.A) :
    worth C E .hidden B k ≤ .ofReal phi ^ C.tries * worth C E .early B k := by
  refine (lazy_le _ _ (testing C (code C E .early k) k.pk (B k.given)) (pure false) (.ofReal phi ^ C.tries) 0 fun g => ?_).trans
    (by simp [lazy_pure, worth])
  refine le_trans ?_ (le_self_add.trans le_self_add)
  rw [testing, testing, running, running, fixed_run, fixed_run]
  refine val_le_scaled (fun s s' : _ × Freed => Twins E s.1 s'.1 ∧ s.2 = s'.2) (fun s => Sign.left C E s.1) (fun o s t h => ?_)
    (fun x s t F F' h u => ?_) _ _ _ ⟨⟨rfl, rfl, rfl, rfl, fun _ => trivial⟩, rfl⟩
  · have y (s : Cover) := yields_read (ev := (fixed g : Prog Inner Inner.Ans Bool → _)) (Yields.call g) s
    rw [(yields_forges _ _ o (listed s) (y s.1.2)).fixed, (yields_forges _ _ o (listed t) (y t.1.2)).fixed, h.1.set,
      show (listed s).1.mus = (listed t).1.mus from congrArg Freed.freed h.2]
    exact le_mul_of_one_le_left' (one_le_pow₀ (ENNReal.one_le_ofReal.2 one_le_phi))
  · rw [fixed_serving, fixed_serving, avg_map, avg_map]
    exact twins_step C E g k T G x _ _ _ _ h.1 fun r a b w => u r (a, _) (b, _) ⟨w, h.2 ▸ s.2.next_alike h.1.stage w.mus x⟩
variable (shot : E.Shot) (k : Holder)
def environment (p : Prog (Sign.Call Inner (Fin 8)) InReply Sign.Output) : Prog Rejection.Call Rejection.Call.Reply Bool :=
  aside Inner.dist (testing C (aiming C k) k.pk p)
def fired (p : Prog (Sign.Call Inner (Fin 8)) InReply Sign.Output) : ℝ≥0∞ :=
  lazy Inner.dist (testing C (shooting C E shot k) k.pk p) (fun _ => none) true
theorem fired_eq (p) : fired C E shot k p = val (answers C E shot) (fun b _ => indB b) (environment C k p) ([], []) := by
  rw [environment, val_aside]
  refine lazy_same _ fun g => ?_
  rw [testing, testing, running, running, fixed_run, fixed_nest]
  refine val_eq_rel (fun (s : _ × Freed) (u : (_ × Freed) × _) => Sign.Joined E s.1 (u.1.1, u.2) ∧ s.2 = u.1.2)
    (fun o s u h => ?_) (fun x s u F F' h e => ?_) _ _ _
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, .slnil⟩, rfl⟩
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
theorem fired_real (p) : (completes C E shot).chance (fun _ => environment C k p) = (fired C E shot k p).toReal := by
  rw [completes_eq, fired_eq]
theorem flags_fired (law) (p) : (flags E law C.tries).chance
    (fun _ => Prod.fst <$> (environment C k p).serve (flagging C E) ([], [])) =
    (avg law fun r => fired C E (E.mock r) k p).toReal := by
  rw [flags_eq]
  exact congrArg _ (congrArg _ (funext fun r => (val_map ..).trans ((flagged ..).symm.trans (fired_eq ..).symm)))
theorem plain_eq (t B) : (plain C E t).chance B = (avg (unif Mat) fun A => avg (t A) fun T => avg (unif Key) fun rho =>
    avg (gridGaussian C.bits) fun r => fired C E (E.mock r) (bare rho A T) (B (rho, A, T))).toReal := by
  rw [plain, chance_on]
  refine congrArg _ ((bind_true ..).trans (congrArg _ (funext fun A => (bind_true ..).trans (congrArg _ (funext fun T => ?_)))))
  refine (bind_true ..).trans ((avg_bind' ..).trans (congrArg _ (funext fun rho => (Core.avg_map ..).trans ?_)))
  exact congrArg _ (funext fun r => congrArg (lazy Inner.dist · _ true)
    (run_noting C (simulated C E call) (·.pk) (fun o s => (simulated C E call s.1.1).forges s.1.1.pk o (read s)) ..))
theorem fired_le (p) : fired C E shot k p ≤ 1 := PMF.coe_le_one _ _
end

variable (C : Caps) (E : Two.Sign.Engine)
theorem tried_eq (m B) : (tried C E m).chance B = (avg (Two.Sign.holders E) (worth C E m B)).toReal := by
  rw [tried, chance_mean]; simp only [decide_true, Bool.and_true, id_map']; rfl
theorem worth_top (m B) : avg (Two.Sign.holders E) (worth C E m B) ≠ ⊤ := top_of fun _ => PMF.coe_le_one _ _
theorem hop13 : Hop13 := fun C E B => by
  have pos : 0 ≤ eSmooth := by unfold eSmooth; positivity
  have fin := ENNReal.mul_ne_top (ENNReal.pow_ne_top (n := C.tries) (ENNReal.ofReal_ne_top (r := phi))) (worth_top C E .early B)
  rw [tried_eq, tried_eq, ← ENNReal.toReal_ofReal pos, ← ENNReal.toReal_ofReal phi_nonneg, ← ENNReal.toReal_pow,
    ← ENNReal.toReal_mul, ← ENNReal.toReal_add fin ENNReal.ofReal_ne_top]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨fin, ENNReal.ofReal_ne_top⟩) ?_
  have bad : avg (Two.Sign.holders E) (fun k => rough k.pk.A) ≤ .ofReal eSmooth := by
    rw [avg_holders]; simp only [avg_const]
    refine le_of_eq_of_le ?_ smooth_few
    rw [chance, PMF.toOuterMeasure_apply]
    exact tsum_congr fun A => by by_cases s : Smooth A <;> simp [s, rough]
  refine le_trans ?_ (add_le_add_right bad _)
  rw [← avg_mul, ← avg_add, avg_holders, avg_holders]
  refine avg_le_avg fun rho _ => avg_le_avg fun A _ => avg_le_avg fun s _ => avg_le_avg fun γ _ => avg_le_avg fun D _ => ?_
  unfold rough; split_ifs with G
  exacts [(worth_le C E B _ rfl G).trans le_self_add, (PMF.coe_le_one ..).trans le_add_self]
theorem hop14 : Hop14 := fun C E L P B => by
  obtain ⟨cg, es, -⟩ := P.signs
  rw [tried_eq, tried_eq, lift_bound (worth_top C E _ B) (worth_top C E _ B) cg es (by norm_num)]
  refine le_trans ?_ (add_le_add_left (mul_le_mul_right (Moment.jensen _ _ (by norm_num) (by norm_num)) _) _)
  rw [← avg_mul, ← avg_const (Two.Sign.holders E) (.ofReal L.est), ← avg_add]
  refine avg_le_avg fun k hk => ?_
  have := P.theoremG _ (holders_mem E hk).1 _ (holders_mem E hk).2 fun _ => environment C k (B k.given)
  rw [fired_real, fired_real] at this
  exact (lift_bound (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _) cg es (by norm_num)).1 this
theorem hop15 : Hop15 := fun C E L P B => by
  obtain ⟨-, -, eg, fr, -⟩ := P.signs
  have ps : 0 ≤ keyTestRate⁻¹ := inv_nonneg.2 ENNReal.toReal_nonneg
  have lift {a b : ℝ≥0∞} {c : ℝ} (ha : a ≠ ⊤) (hb : b ≠ ⊤) (hc : 0 ≤ c) :
      a.toReal ≤ L.eγ + c * b.toReal ↔ a ≤ .ofReal c * b + .ofReal L.eγ := by
    simpa only [Real.rpow_one, ENNReal.rpow_one, add_comm] using lift_bound ha hb hc eg zero_le_one
  rw [tried_eq, plain_eq, lift (worth_top C E _ B) (top_of fun _ => avg_le_one fun _ => avg_le_one fun _ =>
    avg_le_one fun _ => fired_le ..) (mul_nonneg fr ps), avg_holders, Sign.avg_comm, ← avg_mul,
    ← avg_const (unif Mat) (.ofReal L.eγ), ← avg_add]
  refine avg_le_avg fun A _ => ?_
  rw [Core.avg_map, Sign.avg_comm Stock.key, ← avg_mul, ← avg_const (unif Key) (.ofReal L.eγ), ← avg_add]
  refine avg_le_avg fun rho _ => ?_
  rw [ENNReal.ofReal_mul fr, mul_assoc]
  refine le_trans ?_ (add_le_add_left (mul_le_mul_right (avg_le_of_le keyed_le _) _) _)
  rw [← avg_mul, ← avg_const testedKey (.ofReal L.eγ), ← avg_add]
  refine avg_le_avg fun s _ => ?_
  have := P.gamma (E.centre s) fun _ => Prod.fst <$>
    (environment C (bare rho A (image A s)) (B (rho, A, image A s))).serve (flagging C E) ([], [])
  rw [flags_fired, flags_fired, lift (top_of fun _ => fired_le ..) (top_of fun _ => fired_le ..) fr, Core.avg_map] at this
  exact le_of_eq_of_le (congrArg _ (funext fun γ => avg_const Lock.secrets
    (fired C E (E.mock (E.rounding s γ)) (bare rho A (image A s)) (B (rho, A, image A s))))) this
end Graupel.Release
