import Graupel.Flat.Proof.False.All
import Graupel.Flat.Proof.Peeks.All
import Graupel.Flat.Tamper.Proof.Plan
import Graupel.Proof.IdealKeygen.Draws
import Graupel.Proof.Tamper.Gate
open Common.Hop
/-! # Flat Graupel after a change: runs on fresh blocks in two phases, a false key and the early challenge -/
noncomputable section
namespace Graupel.Flat.Tamper
open Classical Function Common Graupel.Proof Graupel.Proof.Games
open Graupel.Proof.Sign (Caps Cover Smooth phi val_le_scaled one_le_phi phi_nonneg rough eSmooth avg_le_one lift_bound top_of
  fixed_nest val_eq_rel)
open Graupel.Proof.Hops.Core (avg_mul avg_add)
open Graupel.Tamper (Named any upto upto_le mm)
open Graupel.Tamper.Phase (phases fixed_phases settled val_settled tangent of_tangents)
open Graupel.Flat.Signer hiding late drawn Named Rows Blocks Last Keyed Fresh Locks Unlock False Early Rejects Ending Few
open Graupel.Flat.Signer.Swap
open scoped ENNReal
attribute [local irreducible] offsetPoint firstGood
namespace Turned
variable {β γ γ' κ σ : Type}

abbrev Rest := Prog (Signer.Call Inner (Fin 8)) InReply Signer.Output
abbrev Whole := Prog (Signer.Call Inner (Fin 8) ⊕ Turn) (Named InReply Turn) Signer.Output
/-- The run in which the change draws a value, and c runs the rest. -/
def running (μ : Turn → PMF γ) (c : Turn → γ → Rest → Prog Inner Inner.Ans Bool) : Whole → Prog Inner Inner.Ans Bool :=
  phases waiting (fun d q => sample (μ d) >>= fun b => c d b q) false
def heard (g : (z : Inner) → z.Ans) : (x : Signer.Call Inner (Fin 8)) → InReply x | .ora z => g z | x => any x
theorem fixed_running (g) (μ : Turn → PMF γ) (c p) :
    fixed g (running μ c p) true = upto (heard g) (fun d q => avg (μ d) fun b => fixed g (c d b q) true) p :=
  (fixed_phases g (fun x => by cases x <;> rfl) ..).trans (congrArg (upto _ · p) (funext₂ fun _ _ => bind_true ..))
def value (μ : Turn → PMF γ) (c : Turn → γ → Rest → Prog Inner Inner.Ans Bool) (p : Whole) : ℝ≥0∞ :=
  lazy Inner.dist (running μ c p) (fun _ => none) true
theorem value_le_one (μ : Turn → PMF γ) (c p) : value μ c p ≤ 1 := PMF.coe_le_one _ _
theorem value_le {μ : Turn → PMF γ} {μ' : Turn → PMF γ'} {c c' p} {x e : ℝ≥0∞} (h : ∀ g d q,
    avg (μ d) (fun b => fixed g (c d b q) true) ≤ x * avg (μ' d) (fun b => fixed g (c' d b q) true) + e) :
    value μ c p ≤ x * value μ' c' p + e := by
  refine (lazy_le _ _ (running μ' c' p) (pure false) x e fun g => ?_).trans (by simp [lazy_pure, value])
  refine le_trans ?_ (add_le_add_left le_self_add _)
  rw [fixed_running, fixed_running]
  exact upto_le _ (h g)
theorem avg_affine {μ : PMF γ} {F F' : γ → ℝ≥0∞} {x e : ℝ≥0∞} (h : ∀ b ∈ μ.support, F b ≤ x * F' b + e) :
    avg μ F ≤ x * avg μ F' + e := by
  rw [← avg_mul, ← avg_const μ e, ← avg_add]; exact avg_le_avg h
/-- A bound by a power on the rest of each run is a bound on the whole. -/
theorem value_power {θ x e : ℝ} (θ0 : 0 ≤ θ) (θ1 : θ ≤ 1) (x0 : 0 ≤ x) (e0 : 0 ≤ e) {law : PMF κ} {μ : κ → Turn → PMF γ}
    {c c' : κ → Turn → γ → Rest → Prog Inner Inner.Ans Bool} {p : κ → Whole}
    (h : ∀ k ∈ law.support, ∀ g d, ∀ b ∈ (μ k d).support, ∀ q,
      (fixed g (c k d b q) true).toReal ≤ x * (fixed g (c' k d b q) true).toReal ^ θ + e) :
    (avg law fun k => value (μ k) (c k) (p k)).toReal ≤ x * (avg law fun k => value (μ k) (c' k) (p k)).toReal ^ θ + e := by
  refine of_tangents θ0 ENNReal.toReal_nonneg x0 fun t t0 => ?_
  have p0 := Real.rpow_pos_of_pos t0 (1 - θ)
  have θ2 := sub_nonneg.2 θ1
  generalize hc : x * (θ / t ^ (1 - θ)) = y
  generalize he : x * ((1 - θ) * t / t ^ (1 - θ)) + e = e'
  have c0 : 0 ≤ y := by rw [← hc]; positivity
  have e1 : 0 ≤ e' := by rw [← he]; positivity
  have lift {a b : ℝ≥0∞} (ha : a ≠ ⊤) (hb : b ≠ ⊤) : a.toReal ≤ y * b.toReal + e' ↔ a ≤ .ofReal y * b + .ofReal e' := by
    simpa only [Real.rpow_one, ENNReal.rpow_one] using lift_bound ha hb c0 e1 zero_le_one
  rw [lift (top_of fun _ => value_le_one ..) (top_of fun _ => value_le_one ..)]
  refine avg_affine fun k hk => value_le fun g d q => avg_affine fun b hb =>
    (lift (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).1 ((h k hk g d b hb q).trans ?_)
  rw [← hc, ← he, ← add_assoc, mul_assoc, ← mul_add]
  exact add_le_add_left (mul_le_mul_of_nonneg_left (tangent θ0 θ1 t0 ENNReal.toReal_nonneg) x0) _
theorem waiting_rest (x) (h : ¬ Signer.Call.isOra x) : waiting x = pure (any x) := by
  cases x <;> first | rfl | exact (h rfl).elim
variable (K : Caps)
theorem tried_eq (code : Holder → InCode β σ) (s : σ) (reads : ∀ k z, (code k).ora z s = (·, s) <$> call z) (B : Below) :
    (tried K code s).chance B = (avg Signer.holders fun k =>
      value (·.move k) (fun _ k' q => run (code k') K k'.pk q s) (B k.toGiven)).toReal := by
  refine (IdealKeygen.chance_phases Inner.dist (sample Signer.holders) Holder.toGiven (fun k => (k, Tries.start, s))
    (Signer.hosting K code (·.pk)) (fun o s => (code s.1).forges s.1.pk o s.2) Signer.Call.isOra (fun (d : Turn) s => d.move s.1)
    (fun _ b s => (b, s.2)) waiting (fun k x hx => ?_) waiting_rest B).trans
      (congrArg _ ((bind_true ..).trans (congrArg _ (funext fun k => ?_))))
  · rcases x with z | _ | _ <;> try cases hx
    refine (mm ..).trans ?_
    rw [reads]; exact mm ..
  · refine congrArg (fun k' => lazy Inner.dist (phases _ k' false _) _ true) (funext₂ fun d q => bind_congr fun k' => ?_)
    exact (congrArg (· >>= _) (serve_hosting ..)).trans (bind_map_left ..)
theorem reading_none (z) : reading (R := Inner.Ans) call z (fun _ => none) = call z := by rcases z with (_ | _) | _ <;> rfl

/-! ## A false key -/
theorem peeked_fixed (real) (k : Holder) (g) (q : Rest) : (fixed g (run (peeked K real k) K k.pk q (fun _ => none, ())) true).toReal =
    (peeks K real).chance fun _ => (run (peeking K k) K k.pk q (fun _ => none, ())).via (settled g) := by
  rw [peeks_eq, val_settled]
  refine congrArg _ (Eq.trans ?_ (fixed_nest ..).symm)
  rw [run, fixed_run]
  refine val_eq_rel (Swap.Joined K k) (fun o s u h => ?_) (joined_step K real k g) _ _ _
    ⟨rfl, rfl, rfl, rfl, rfl, List.nodup_nil, List.nil_subset _, Nat.zero_le _, fun _ => (0, 0), fun _ => .new⟩
  have a := (yields_forges (fixed_read g s.2.1) k.pk s.1.freed o).fixed
  have b := yields_forges (fun y => yields_lift (β := Bool) K real g u.2 (fixed_read g u.1.2.1 y)) k.pk u.1.1.freed o pure
  rw [bind_pure] at b
  refine (congrArg (· true) a).trans ?_
  rw [fixed_map, h.set, h.freed]
  exact congrArg (· true) ((congrArg (PMF.map Prod.fst) b).trans (PMF.pure_map ..)).symm

/-! ## The early challenge -/
theorem early_fixed (k : Holder) (T : k.t = image k.A k.s) (G : Smooth k.A) (g) (q : Rest) :
    fixed g (run (lateCode K .blinded k) K k.pk q (fun _ => none, ())) true ≤
      .ofReal phi ^ K.tries * fixed g (run (sooner K k) K k.pk q fun _ => none) true := by
  rw [run_ahead 0 _ (Swap.opening k) K k.pk g (v := fun s => seen g s.1) (fun s => fixed_read g s.1) (opens_eq K k), run, run,
    fixed_run, fixed_run]
  refine val_le_scaled (Twins k g) (left K) (fun o s t h => ?_) (twins_step K k g T G) _ _ _
    ⟨rfl, rfl, rfl, rfl, fun _ _ => rfl, fun _ => .new⟩
  refine le_of_eq_of_le (congrArg (· true) ((yields_forges (fixed_read g s.2.1) _ _ o).fixed.trans ?_))
    (le_mul_of_one_le_left' (one_le_pow₀ (ENNReal.one_le_ofReal.2 one_le_phi)))
  rw [h.set, h.freed]
  exact (yields_forges (fixed_read g t.2) _ _ o).fixed.symm
theorem early_value (k : Holder) (T : k.t = image k.A k.s) (G : Smooth k.A) (p : Whole) :
    value (·.move k) (fun _ k' q => run (lateCode K .blinded k') K k'.pk q (fun _ => none, ())) p ≤
      .ofReal phi ^ K.tries * value (·.move k) (fun _ k' q => run (sooner K k') K k'.pk q fun _ => none) p := by
  refine (value_le (e := 0) fun g d q => avg_affine fun k' m => ?_).trans_eq (add_zero _)
  obtain ⟨Γ, -, e⟩ := (PMF.mem_support_map_iff ..).1 m
  refine (early_fixed K k' ?_ ?_ g q).trans le_self_add <;> subst e
  exacts [T, G]
end Turned
open Turned
theorem false_holds : False' := fun K B z => by
  have reads (real k y) : (peeked K real k).ora y (fun _ => none, ()) = (·, (fun _ => none, ())) <$> call y :=
    congrArg (_ <$> ·) (reading_none y)
  refine (Turned.tried_eq K (peeked K true) _ (reads true) B).trans_le (le_of_le_of_eq (value_power (θ := 4095 / 4096)
    (x := 1.04 ^ (4095 / 4096 : ℝ)) (e := 0) (by norm_num) (by norm_num) (by positivity) le_rfl
    (c' := fun _ _ k' q => run (peeked K false k') K k'.pk q (fun _ => none, ())) fun _ _ g _ k _ q => ?_) ?_)
  · rw [add_zero, ← Real.mul_rpow (by norm_num) ENNReal.toReal_nonneg, peeked_fixed, peeked_fixed]
    exact peeks_holds K _ z
  · rw [add_zero, ← Real.mul_rpow (by norm_num) ENNReal.toReal_nonneg, ← Turned.tried_eq K (peeked K false) _ (reads false) B]
    rfl
theorem early_holds : Early := fun K B => by
  have pos : 0 ≤ eSmooth := by unfold eSmooth; positivity
  have fin := ENNReal.mul_ne_top (ENNReal.pow_ne_top (n := K.tries) (ENNReal.ofReal_ne_top (r := phi)))
    (top_of (p := Signer.holders) fun k => value_le_one (·.move k) (fun _ k' q => run (sooner K k') K k'.pk q fun _ => none) (B k.toGiven))
  rw [lateGame, Turned.tried_eq K _ _ fun _ y => congrArg (_ <$> ·) (reading_none y)]
  refine le_of_le_of_eq ?_ (congrArg (_ * · + _) (Turned.tried_eq K (sooner K) _ (fun _ y => congrArg (_ <$> ·) (reading_none y)) B).symm)
  rw [← eSmooth, ← ENNReal.toReal_ofReal pos, ← ENNReal.toReal_ofReal phi_nonneg,
    ← ENNReal.toReal_pow, ← ENNReal.toReal_mul, ← ENNReal.toReal_add fin ENNReal.ofReal_ne_top]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨fin, ENNReal.ofReal_ne_top⟩) ?_
  refine le_trans ?_ (add_le_add_right rough_few _)
  rw [← avg_mul, ← avg_add, avg_holders, avg_holders]
  refine avg_le_avg fun M _ => avg_le_avg fun x _ => avg_le_avg fun s _ => avg_le_avg fun Γ _ => avg_le_avg fun D _ => ?_
  unfold rough; split_ifs with G
  exacts [(early_value K _ rfl G _).trans le_self_add, (value_le_one ..).trans le_add_self]
end Graupel.Flat.Tamper
