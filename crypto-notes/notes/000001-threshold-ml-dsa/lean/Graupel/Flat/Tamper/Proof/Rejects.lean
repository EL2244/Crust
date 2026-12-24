import Graupel.Flat.Proof.Rejects.All
import Graupel.Flat.Tamper.Proof.Turned
import Graupel.Proof.IdealKeygen.LowCore
open Common.Hop
/-! # Flat Graupel after a change: the rejection test at the drawn and moved Γ -/
noncomputable section
namespace Graupel.Flat.Tamper
open Classical Function Common Graupel.Proof Graupel.Proof.Games
open Graupel.Proof.Sign (Caps Cover avg_le_one top_of fixed_nest val_eq_rel val_le_one flagging)
open Graupel.Proof.Hops.Core (avg_mul avg_bind')
open Graupel.Rejection (Answer valueDistribution acceptRate gridGaussian lowBand bandDamping)
open Graupel.Tamper (Named any upto upto_le upto_avg mm)
open Graupel.Tamper.Phase (phases fixed_phases settled val_settled attempts_at value_eq rate_eq rates)
open Graupel.Flat.Signer hiding late drawn Named Rows Blocks Last Keyed Fresh Locks Unlock False Early Rejects Ending Few
open Graupel.Flat.Signer.Rejecting
open scoped ENNReal
attribute [local irreducible] offsetPoint firstGood
namespace Turned
abbrev mock (r : Fin 128 → ℝ) : Answer := Rejection.simulated valueDistribution acceptRate r
variable (K : Caps) (a : Answer) (G : Signer.Given) (g : (z : Inner) → z.Ans) (q : Rest)

/-! ## The game on attempts at a fixed table -/
def facing : Prog Rejection.Call Rejection.Call.Reply Bool := (Rejecting.run K G (aiming K G) q).via (settled g)
def shot : Prog Inner Inner.Ans Bool := Rejecting.run K G (shooting K a G) q
theorem shot_eq : fixed g (shot K a G q) true = val (Rejecting.answers K a) (fun b _ => indB b) (facing K G g q) ([], []) := by
  rw [facing, val_settled, shot, Rejecting.run, Rejecting.run, fixed_run, fixed_nest]
  refine val_eq_rel Rejecting.Joined (fun o s u h => ?_) (Rejecting.joined_step K a G g) _ _ _ ⟨rfl, rfl, rfl, .slnil⟩
  have v : ((shooting K a G).forges G.pk o s).via (fun z => call (Sum.inr z)) = (aiming K G).forges G.pk o u.1 := by
    rw [Code.forges, Code.forges, h.tries, h.set]
    exact (via_forges ..).trans (congrArg (forges _ · _ _) (funext (via_read _ s.2)))
  rw [fixed_map, ← v]
  exact congrArg (· true) ((congrArg (PMF.map Prod.fst) (under_via K a g u.2 _)).trans
    ((PMF.map_comp ..).trans (PMF.map_id _))).symm
theorem shot_chance : (fixed g (shot K a G q) true).toReal =
    (Rejection.attempts K.blocks K.tries a).chance fun _ => facing K G g q := by
  rw [shot_eq, Lem.Rejection.attempts_chance]; rfl
theorem shot_flags (r) : fixed g (shot K (mock r) G q) true = Gamma.worth engine.toEngine K.tries
    (Prod.fst <$> (facing K G g q).serve (flagging K engine.toEngine) ([], [])) r 0 := by
  have e := (shot_chance K (mock r) G g q).trans
    ((congrArg (Game.chance · _) (attempts_at K lowBand bandDamping _)).trans (Sign.completes_eq ..))
  rw [ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _)
    (ne_top_of_le_ne_top ENNReal.one_ne_top (val_le_one (fun b _ => Lem.Rejection.ind_le b) _ _))] at e
  have same : mock r = engine.toEngine.mock r := by rw [mock, ← value_eq, ← rate_eq]; rfl
  rw [same] at e ⊢
  exact e.trans ((Sign.flagged K engine.toEngine r _ _).trans
    (Sign.val_map (Sign.flagLaw K engine.toEngine) Prod.fst (fun b _ => indB b) _ (r, 0)).symm)

/-! ## The two steps on Γ -/
theorem turned_near {s : Pair} {γ : Gamma} (d : Turn) (h : γ ∈ (gammas d.coset s).support) :
    ∑ k, (((γ + d.gamma.1) k : ℤ) - gammaCentre s k) ^ 2 ≤ (109000 : ℝ) ^ 2 := by
  obtain ⟨_ | c, e, W⟩ := d
  exacts [Graupel.Tamper.Phase.moved_near h e, IdealKeygen.Gate.moved_near (c, e) h]
theorem gate_near (z : Sized K) {s : Pair} (hs : s ∈ testedKey.support) {γ : Gamma}
    (h : ∑ k, ((γ k : ℤ) - gammaCentre s k) ^ 2 ≤ (109000 : ℝ) ^ 2) :
    (fixed g (shot K (Rejection.real s γ) G q) true).toReal ≤ 2 ^ (0.115 : ℝ) * (fixed g (shot K
      (mock fun i => γ i - gammaCentre s i) G q) true).toReal ^ (449 / 450 : ℝ) + 2 ^ (-136.7 : ℝ) := by
  have run := Rejection.Fit.claim.2.2.2.2.2.2.2.2.2.2 s γ (Plan.given_meets ⟨0, Plan.zero_passes⟩ hs) (Rejection.Fit.nearCovered s _ h)
    K.blocks K.tries fun _ => facing K G g q
  obtain ⟨n1, n2⟩ := Lem.Rejection.fullCount K.blocks K.tries z.tries
  rw [shot_chance, shot_chance]
  exact run.trans (add_le_add (mul_le_mul_of_nonneg_right n1 (Real.rpow_nonneg ENNReal.toReal_nonneg _)) n2)
theorem drift_turn (z : Sized K) (d : Turn) (s : Pair) (P) :
    avg (gammas d.coset s) (fun γ => Gamma.worth engine.toEngine K.tries P (fun i => (γ + d.gamma.1) i - gammaCentre s i) 0) ≤
      .ofReal (2 ^ (0.0001 : ℝ)) * avg (gridGaussian K.bits) fun r =>
        Gamma.worth engine.toEngine K.tries P (fun i => r i + d.drift i) 0 := by
  have bits : 11 ≤ K.bits := by rw [z.bits]; norm_num
  obtain ⟨_ | c, e, W⟩ := d
  · refine le_of_eq_of_le (congrArg _ (funext fun γ => congrArg (Gamma.worth _ _ P · 0) (funext fun i => ?_)))
      ((Graupel.Tamper.Phase.drift (E := engine.toEngine) z.tries bits rates e (gammaCentre s) P).trans_eq
        (congrArg _ (congrArg _ (funext fun r => congrArg (Gamma.worth _ _ P · 0) (funext fun i => ?_)))))
    · simp only [Graupel.Tamper.Phase.drifted, Pi.add_apply, Int.cast_add]; ring
    · exact congrArg (r i + ·) (zero_add _).symm
  · refine le_of_eq_of_le (congrArg _ (funext fun γ => congrArg (Gamma.worth _ _ P · 0) (funext fun i => ?_)))
      (IdealKeygen.Gate.drift (E := engine.toEngine) z.tries bits rates (c, e) (fun i => gammaCentre s i + c.1 i) P)
    simp only [IdealKeygen.Gate.drifted, Pi.add_apply, Int.cast_add]; ring
/-- The run against the simulator, with the vector r moved by the change. -/
def mocked (p : Whole) (r : Fin 128 → ℝ) : Prog Inner Inner.Ans Bool := phases waiting (fun d q =>
  shot K (mock (d.plain (G, r)).2) (d.plain (G, r)).1 q) false p
theorem plain_eq (B : Below) : (plain K).chance B = (avg (keys Stock.key) fun k => avg (gridGaussian K.bits) fun r =>
    lazy Inner.dist (mocked K k.1 (B k.1) r) (fun _ => none) true).toReal := by
  refine (Graupel.Tamper.Phase.chance_phases Inner.dist (sample (plains K)) Prod.fst (fun k => (k, Tries.start, fun _ => none))
    (Signer.hosting K (fun k => shooting K (mock k.2) k.1) (·.1.pk))
    (fun o s => (shooting K (mock s.1.2) s.1.1).forges s.1.1.pk o s.2) Signer.Call.isOra
    (fun (d : Turn) s => (d.plain s.1, s.2)) waiting (fun k x hx => ?_) waiting_rest B).trans
      (congrArg _ ((bind_true ..).trans ((avg_plains ..).trans (congrArg _ (funext fun k => congrArg _ (funext fun r => ?_))))))
  · rcases x with z | _ | _ <;> try cases hx
    exact (mm ..).trans ((mm ..).trans (congrArg (_ <$> ·) (reading_none z)))
  · refine congrArg (fun k' => lazy Inner.dist (phases _ k' false _) _ true) (funext₂ fun d q => ?_)
    exact (congrArg (· >>= _) (Rejecting.serve_hosting ..)).trans (bind_map_left ..)
theorem forgets (z : Sized K) (k : Holder) (p : Whole) : value (·.move k) (fun _ k' q =>
      shot K (mock fun i => k'.Γ i - gammaCentre k'.s i) k'.toGiven q) p ≤
    .ofReal (2 ^ (0.0001 : ℝ)) * avg (gridGaussian K.bits) fun r => lazy Inner.dist (mocked K k.toGiven p r) (fun _ => none) true := by
  rw [← avg_const (PMF.pure ()) (value ..)]
  refine Graupel.Tamper.Phase.mean_le _ fun g => ?_
  have e (r) : fixed g (mocked K k.toGiven p r) true = _ := fixed_phases g (a := heard g) (fun x => by cases x <;> rfl) ..
  simp only [e]
  rw [avg_const, fixed_running, upto_avg]
  refine (upto_le _ (e := 0) fun d q => le_of_le_of_eq ?_ (add_zero _).symm).trans_eq (add_zero _)
  have := drift_turn K z d k.s
    (Prod.fst <$> (facing K { k.toGiven with wMatrix := d.wMatrix } g q).serve (flagging K engine.toEngine) ([], []))
  simp only [← shot_flags] at this
  rw [Turn.move, Hops.Core.avg_map]
  exact this
end Turned
open Turned
theorem rejects_holds : Rejects := fun K B z => by
  have rate : 0 ≤ keyTestRate⁻¹ := inv_nonneg.2 ENNReal.toReal_nonneg
  rw [early, Turned.tried_eq K _ _ fun _ y => congrArg (_ <$> ·) (reading_none y)]
  refine (value_power (θ := 449 / 450) (by norm_num) (by norm_num) (by positivity) (by positivity) (c' := fun _ _ k' q =>
    shot K (mock fun i => k'.Γ i - gammaCentre k'.s i) k'.toGiven q)
    fun k hk g d k' m q => ?_).trans (add_le_add_left (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow ENNReal.toReal_nonneg ?_ (by norm_num)) (by positivity)) _)
  · obtain ⟨γ, hγ, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
    refine gate_near K _ g q z ?_ (turned_near d hγ)
    simp only [Signer.holders, Signer.holder, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hk
    obtain ⟨_, -, _, -, s, hs, _, -, _, -, rfl⟩ := hk
    exact hs
  · have top := top_of (p := keys Stock.key) fun k => avg_le_one (p := gridGaussian K.bits) fun r =>
      PMF.coe_le_one (lazy Inner.dist (mocked K k.1 (B k.1) r) fun _ => none) true
    rw [plain_eq, div_eq_mul_inv, ← ENNReal.toReal_ofReal (mul_nonneg (Real.rpow_nonneg zero_le_two _) rate), ← ENNReal.toReal_mul]
    refine ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top top) ?_
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg zero_le_two _), mul_assoc, Rejecting.avg_holders]
    refine le_trans ?_ (mul_le_mul_right (keys_le _) _)
    rw [← avg_mul]
    refine avg_le_avg fun k _ => le_of_le_of_eq (avg_le_avg fun Γ _ => le_of_le_of_eq (avg_le_avg fun D _ => ?_)
      (avg_const ..)) (avg_const ..)
    exact forgets K z ⟨k.1, k.2, Γ, D⟩ (B k.1)
end Graupel.Flat.Tamper
