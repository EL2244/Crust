import MoulinMajority.Strong.Proof.Commit
import Moulin.IdealSigner.Proof.Released.Rate
import Moulin.IdealSigner.Proof.Ties
/-! # A verdict that was never shown, and the step from 16 writes to one -/
open Common Moulin.Proof
noncomputable section
namespace MoulinMajority.Strong.Spare
open Classical Function Shared.Games MoulinMajority.Reduction
open Common.Hop (fixed_bind fixed_map fixed_pure)
open Moulin.Proof.Box (Caps Attempts Attempt Stage)
open Moulin.Proof.Chain (Cover rate centre width eCell swapped)
open Moulin.Proof.Chain.Dither (rd muOf pickAt pickOf one_le_swapped)
open Shared.Gauss (Chal Key)
open Shared.Gauss.Numbers (gaussAt coin)
open scoped ENNReal
attribute [local irreducible] least Moulin.Proof.moved Moulin.Proof.first
open Moulin.IdealSigner.Released (draws mean_draws_cons mean_draws_at mean_draws_show draws_update)
set_option exponentiation.threshold 6000
variable (C : Caps) (g : Bytes → Out)

theorem rate : Rate := fun cls v => by
  cases cls
  · exact (Moulin.IdealSigner.rate_eq .small v).ge.trans (Moulin.IdealSigner.Released.rate .small v)
  · exact (Moulin.IdealSigner.rate_eq .large v).ge.trans (Moulin.IdealSigner.Released.rate .large v)
theorem tested_misses (hr : Rate) (k : Moulin.Proof.Class) (v) : .ofReal 0.393 ≤ mean (tested g k.row v) fun x => ind (x.2.1 = false) := by
  simp only [tested, settled, mean_bind, mean_map, mean_const]
  rw [mean_ind_eq, coin, Shared.Mldsa.Rime.coin, PMF.ofFintype_apply]
  refine ENNReal.le_sub_of_add_le_right (by simp) ((add_le_add le_rfl ((min_le_left ..).trans (ENNReal.ofReal_le_ofReal (hr k v)))).trans_eq ?_)
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
theorem pure_ind (E : Prop) [Decidable E] : PMF.pure (decide E) true = ind E := by
  by_cases h : E
  · rw [decide_eq_true h, PMF.pure_apply_self, ind_pos h]
  · rw [decide_eq_false h, PMF.pure_apply_of_ne _ _ (by decide), ind_neg h]
def bookLast (o : Many) (σ : Chain.State × Book) : P Bool := (· && kept σ.1) <$> someAt C (· ∉ σ.2.released) o σ.1
theorem carried_last (hr : Rate) (o : Many) (j : Ghost) (I : j.Inv g) : fixed g (bookLast C o j.left) true ≤
    factor C j.s.tries.mus.length * mean j.right (midFin C g o) + slack C g j.s.tries.mus.length := by
  rw [bookLast, fixed_map]
  refine (and_le ..).trans ?_
  rw [fixed_someAt, pure_ind]
  by_cases w : WinsAt C (rd g j.s.set) (· ∉ j.B.released) o j.s
  swap; · exact (ind_neg w).trans_le zero_le
  refine (ind_le_one _).trans (le_add_right ?_)
  obtain ⟨n, hn, ok, σ, hσ, new⟩ := w
  have main : .ofReal 0.393 ≤ mean j.right (midFin C g o) := by
    have low : ENNReal.ofReal 0.393 ≤ 1 := ENNReal.ofReal_le_one.2 (by norm_num)
    have k (V) : kept (j.at V).1 = true := decide_eq_true I.good
    simp only [mean_right, midFin, lowLast, fixed_map, k, fixed_someAt, PMF.pure_map, Bool.and_true, pure_ind]
    simp only [Ghost.at, I.seen]
    generalize hy : spot (rd g j.s.set) (j.s.pk n.2) o.1 σ = y at new
    refine le_trans ?_ (mean_ind_mono _ (E := fun V => upper j.own V j.s.set y = none) fun V _ e => ⟨n, hn, ok, σ, hσ, hy ▸ e⟩)
    rcases e : j.own y with _ | a
    · exact low.trans (le_mean _ fun V _ => (ind_pos (by rw [upper, e]; rfl)).ge)
    obtain ⟨m, op, -⟩ := I.owned y a e
    obtain ⟨n', -, τ, -, f⟩ := I.inside a m
    rw [mean_draws_at _ I.nodup m]
    refine le_trans ?_ (mean_mono _ (g := fun x => ind (x.2.1 = false)) fun x _ => le_mean _ fun V _ => ind_mono fun z => ?_)
    swap
    · simp only [upper, e, Option.elim, update_self, z, Bool.false_eq_true, if_false]
    revert f
    rcases τ.stage with _ | _ | _ | _
    · exact nofun
    · rintro (f : _ = _); rw [f, joint, mean_bind]; exact le_mean _ fun v _ => tested_misses g hr _ v
    · rintro (f : _ = _); rw [f]; exact tested_misses g hr ..
    · rintro ⟨v, b, f, rel⟩
      rw [f, settled, mean_map]; simp only [mean_const]
      cases b
      exacts [low.trans (ind_pos rfl).ge, (new (rel rfl _ op)).elim]
  have p : ENNReal.ofReal 0.393 ≠ 0 := (ENNReal.ofReal_pos.2 (by norm_num)).ne'
  rw [← ENNReal.inv_mul_cancel p ENNReal.ofReal_ne_top, factor]
  exact mul_le_mul' (le_mul_of_one_le_right' (one_le_pow₀ one_le)) main
open MeasureTheory Common.Hop in
theorem lazy_two (p p' p'' : P Bool) (c e d : ℝ≥0∞) (h : ∀ g, fixed g p true ≤ c * fixed g p' true + e * fixed g p'' true + d) :
    KeyOnly.odds' p ≤ c * KeyOnly.odds' p' + e * KeyOnly.odds' p'' + d := by
  let : MeasurableSpace Out := ⊤
  have : DiscreteMeasurableSpace Out := ⟨fun _ => trivial⟩
  have z (g : Bytes → Out) : cover (V := fun _ => Out) (fun _ => none) g = g := rfl
  simp only [← avg_true, lazy_eq_integral, z] at h ⊢
  refine (lintegral_mono h).trans (le_of_eq ?_)
  rw [lintegral_add_right _ measurable_const, lintegral_add_right _ ((measurable_fixed p'' indB).const_mul _),
    lintegral_const_mul _ (measurable_fixed p' indB), lintegral_const_mul _ (measurable_fixed p'' indB), lintegral_const, measure_univ, mul_one]
theorem booked_le (hr : Rate) (hs : Seeks) (B : Inner) : (booked C).chance B ≤ (factor C 0).toReal * redrawn C true B +
    C.opens * ((factor C 0).toReal * (1 / 2 ^ 360) + swapped * (16 * C.opens * eCell)) := by
  obtain ⟨p', e', hp'⟩ := redrawn_eq C true B
  have f0 : factor C 0 ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 (by norm_num)).ne') (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
  have c0 : 0 ≤ eCell := by unfold eCell; positivity
  have key := lazy_two (Hop.play ((fun y => (y.1, y.2, Book.empty)) <$> KeyOnly.start) (bookHost C) (bookLast C) B) p'
    ((fun o => decide (o = none)) <$> seek (fun _ => none) 4096) (factor C 0) (C.opens * factor C 0)
    (C.opens * (.ofReal swapped * ((16 * C.opens : ℕ) * .ofReal eCell))) fun g => by
    rw [hp', on_value, fixed_map, fixed_start, mean_map, midValue, add_assoc, ← mean_mul, ← mean_add_const]
    refine mean_mono _ fun y hy => ?_
    obtain ⟨t, e⟩ := start_facts y hy
    let j : Ghost := ⟨y.2, .empty, [], fun _ => .pure (0, false, 0), fun _ => none⟩
    have := val_defer (h := fun x s => fixed g (bookHost C x s)) (h' := mid C g true) Ghost.left Ghost.right
      (fun j => factor C j.s.tries.mus.length) (fun j => slack C g j.s.tries.mus.length) (Ghost.Inv g) (Dead ·.1)
      (fin := fun o s => fixed g (bookLast C o s) true) (fin' := midFin C g) (fun _ _ => PMF.coe_le_one _ _) (fun _ _ => PMF.coe_le_one _ _)
      (fun o s d => by rw [bookLast, fixed_map, kept_dead d, and_false])
      (fun x s d => Shared.Gauss.Core.support_fixed g (Hop.leaves_bind (reply_dead _ x d) fun _ h => h)) (carried_last C g hr)
      (fun x => steps g C x) (B y.1) j (by
        simp only [j, e]; exact ⟨nofun, fun _ => rfl, by simp [Chain.State.start], List.nodup_nil, nofun, fun _ _ _ => nofun, nofun⟩)
    have a : j.at (fun _ => (0, false, 0)) = (y.2, 0, fun _ => none) := by simp only [j, e]; rfl
    rw [mean_right, draws, mean_pure, a] at this
    refine this.trans (le_of_eq ?_)
    simp only [j, e, Chain.State.start, List.length_nil, slack, Nat.sub_zero, miss]; ring
  have s : KeyOnly.odds' ((fun o => decide (o = none)) <$> seek (fun _ => none) 4096) ≤ .ofReal (1 / 2 ^ 360) := by
    rw [Seeks, KeyOnly.Pr_eq, Functor.map_map] at hs
    refine (ENNReal.le_ofReal_iff_toReal_le (PMF.apply_ne_top _ _) (by positivity)).2 (le_of_eq_of_le ?_ hs)
    congr!
  rw [booked, Hop.chance_on, e']
  refine (toReal_le_mul_add (PMF.apply_ne_top _ _) f0 (by finiteness)
    (key.trans ((add_le_add (add_le_add le_rfl (mul_le_mul_right s _)) le_rfl).trans_eq (add_assoc ..)))).trans (add_le_add le_rfl (le_of_eq ?_))
  rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal Chain.swapped_nonneg, ENNReal.toReal_ofReal c0,
    ENNReal.toReal_ofReal (show (0 : ℝ) ≤ 1 / 2 ^ 360 by positivity)]
  push_cast; ring
theorem spares : Spares := fun hs hr C B v M hQ hv hM small => by
  obtain ⟨e0, e1, x1⟩ := small _ le_rfl
  have s0 := Hop.chance_nonneg (spared C) B
  have r0 : 0 ≤ redrawn C true B := Hop.chance_nonneg _ _
  have near := redrawn_near C B v M hv hM
  have a := Chain.near_le r0 (le_trans near (add_le_add le_rfl x1)) (unredrawn C B) |>.trans (Chain.root_le s0 e0 e1)
  have sw := Chain.swapped_nonneg
  have f : (factor C 0).toReal ≤ 2.5446 := by
    rw [factor, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal sw]
    exact (mul_le_mul_of_nonneg_left (Chain.swapped_le ((Nat.sub_le ..).trans hQ)) (by norm_num)).trans (by norm_num)
  have c0 : 0 ≤ eCell := by unfold eCell; positivity
  have one : swapped ≤ 1.000001 := by simpa using Chain.swapped_le (k := 1) (by norm_num)
  have q : (C.opens : ℝ) ≤ 2 ^ 64 := by exact_mod_cast hQ
  have d : (C.opens : ℝ) * ((factor C 0).toReal * (1 / 2 ^ 360) + swapped * (16 * C.opens * eCell)) ≤
      2 ^ 64 * (2.5446 * (1 / 2 ^ 360) + 1.000001 * (16 * 2 ^ 64 * eCell)) :=
    mul_le_mul q (add_le_add (mul_le_mul_of_nonneg_right f (by positivity)) (mul_le_mul one (mul_le_mul_of_nonneg_right (by linarith) c0)
      (mul_nonneg (by positivity) c0) (by norm_num))) (add_nonneg (by positivity) (mul_nonneg sw (mul_nonneg (by positivity) c0))) (by norm_num)
  have t : 2.5446 * (2 ^ 21 * (1 / 2 ^ 4900)) + 2 ^ 64 * (2.5446 * (1 / 2 ^ 360) + 1.000001 * (16 * 2 ^ 64 * eCell)) ≤ (1 / 2 ^ 290 : ℝ) := by
    norm_num [eCell]
  have := (booked_le C hr hs B).trans (add_le_add (mul_le_mul f a r0 (by norm_num)) d)
  generalize (2 ^ 21 * (1 / 2 ^ 4900) : ℝ) = u at *
  generalize (2 ^ 64 * (2.5446 * (1 / 2 ^ 360) + 1.000001 * (16 * 2 ^ 64 * eCell)) : ℝ) = u' at *
  generalize (1 / 2 ^ 290 : ℝ) = u'' at *
  nlinarith
end MoulinMajority.Strong.Spare
