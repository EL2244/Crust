import Moulin.Proof.Chain.TopJoin
import MoulinMajority.Proof.AllKeys.Base
import MoulinMajority.Proof.AllKeys.Plan
open Moulin.Proof
noncomputable section
namespace MoulinMajority.AllKeys
open Classical Finset Function Shared.Games Common Moulin.Proof MoulinMajority.IdealSigner
open Moulin.Proof.Box hiding Use Use.Value Use.block use Step Step.Value Step.use step Call Call.Reply Call.isOra Call.ora Call.key Call.under answer signs Caller
open Moulin.Proof.Chain (Constants TheoremG Mixes eMatrix eCell dithered swapped near_le swapped_nonneg dithered_nonneg steps_below)
open Common (Gains Sends)
open Common.Hop (Tools)
open Common.Hop (chance_nonneg)

theorem tilt_mono {C : Caps} {L : Constants} (hG : TheoremG L) {x y : ℝ} (h0 : 0 ≤ x) (h : x ≤ y) : tilt C L x ≤ tilt C L y := by
  have s0 : 0 ≤ L.s0 := zero_le_one.trans hG.1
  have s1 : 0 ≤ L.σ := zero_le_one.trans hG.2.1
  exact add_le_add (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow h0 h (by norm_num)) (by positivity)) le_rfl

theorem core_le (dithers : Dithers) (tilts : Tilts) (sets : Sets) (swaps : Swaps) {C L} (hG : TheoremG L) (hM : Mixes)
    (B : Inner) (v : Gains) (hv : v.Bounds Ask.isOra B) {Y : ℝ} (hY : (core C fun _ => .first).chance B ≤ Y) :
    (core C fun _ => .real).chance B ≤ dithered ^ (4 * C.blocks) * tilt C L (tilt C L
      ((√(swapped ^ C.opens * Y + v.freshE 1 (34 * C.opens + 7) C.opens eCell) + v.freshX 1 (34 * C.opens + 7) C.opens eCell) ^ 2)) := by
  have a := near_le (chance_nonneg _ _) (sets C B v hv)
    ((swaps C B).trans (mul_le_mul_of_nonneg_left hY (pow_nonneg swapped_nonneg _)))
  have t1 := tilts C L B .c32 (fun _ => .split) hG hM fun _ => .inl rfl
  have t2 := tilts C L B .c128 (fun _ => .sim) hG hM fun _ => .inr rfl
  have e1 : update (fun _ : Moulin.Proof.Class => Chain.Mode.split) .c32 .split = fun _ => .split := update_eq_self ..
  have e2 : update (fun _ : Moulin.Proof.Class => Chain.Mode.split) .c32 .sim = update (fun _ => .sim) .c128 .split :=
    funext fun c => by cases c <;> simp
  have e3 : update (fun _ : Moulin.Proof.Class => Chain.Mode.sim) .c128 .sim = fun _ => .sim := update_eq_self ..
  rw [e1, e2] at t1; rw [e3] at t2
  exact (dithers C B).trans (mul_le_mul_of_nonneg_left (t1.trans (tilt_mono hG (chance_nonneg _ _)
    (t2.trans (tilt_mono hG (chance_nonneg _ _) a)))) (pow_nonneg dithered_nonneg _))

theorem bound_of (T : Tools) (clash : Clash) (guards : Guards) (enters : Enters) (dithers : Dithers) (tilts : Tilts)
    (sets : Sets) (swaps : Swaps) (ends : Ends) (relays : Relays) : Bound := by
  intro C L hG hM B v hv
  obtain ⟨⟨ans, r⟩, w⟩ := relays C
  have p := T.passes _ _ _ _ _ _ _ _ (toKeys C) _ _ (max · 1) (T.solves _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ r).1
  have o : (toKeys C).Own Call.isOra (onBelow Ask.isOra) B 0 := own_zero w B
  have v' := p.1 ⟨([], [], false)⟩ B v _ o hv
  have c := core_le dithers tilts sets swaps hG hM _ _ v' (ends C B)
  simp only [Gains.under, max_self, mul_zero, add_zero] at c
  have := clash C B v hv
  have := guards C B
  have := enters C B
  unfold bound
  linarith

theorem pooled_of (pools : Pools) (counts : Counts) : Pooled := fun G A ok =>
  (counts G A ok).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (pools _ _) (Real.exp_pos _).le))
end MoulinMajority.AllKeys
