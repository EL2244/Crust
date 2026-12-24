import Ml87.Pingo.Proof.Core.ViewRules
import Ml87.Pingo.Proof.Core.RealMass
-- A copy of `Ml87.Glaze.JointTest.Proof.RealMid` with the bits of a cell free.
/-! # The game against the middle host -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Ml87.Pingo.Test.View
open _root_.JointTest hiding Test Rules cells summed Forges ForgerCalls CellsUniform
open Common Common.KeyOnly Common.Ladder Common.Ladder.Inter Function Classical Ml87.Pingo.Proof _root_.JointTest.Units
open _root_.JointTest.Proof hiding high_injective high_rare pick_fit pick_none pick_first inside_cells inside_low fixed_picking picked_some picked_none cellsUniform card_cell cells_uniform cell_high
open Finset hiding image
open scoped ENNReal
variable {T : Test} [T.Sized] {good : T.Known → Key → Prop} {n : Figures} {κ : T.Known} {k : Key} {ball : Dig → Out}

theorem div_le_of_le {a : ℝ} (ha : 1 < a) {x c y : ℝ≥0∞} (h : x ≤ c * y) : x ^ a / y ^ (a - 1) ≤ c ^ a * y := by
  have a0 : 0 < a := by linarith
  rcases eq_or_ne y ⊤ with rfl | top
  · rw [ENNReal.top_rpow_of_pos (by linarith), ENNReal.div_top]; exact zero_le
  rcases eq_or_ne y 0 with rfl | zero
  · rw [mul_zero, nonpos_iff_eq_zero] at h
    rw [h, ENNReal.zero_rpow_of_pos a0, ENNReal.zero_div]; exact zero_le
  refine ENNReal.div_le_of_le_mul ((ENNReal.rpow_le_rpow h a0.le).trans_eq ?_)
  rw [ENNReal.mul_rpow_of_nonneg _ _ a0.le, mul_assoc]
  congr 1
  conv_lhs => rw [show a = 1 + (a - 1) by ring, ENNReal.rpow_add _ _ zero top, ENNReal.rpow_one]
theorem map_fst_apply {α β : Type} (p : PMF (α × β)) (a : α) : p.map (·.1) a = ∑' b, p (a, b) := by
  rw [← mean_ind_eq, KeyOnly.mean_map', mean, ENNReal.tsum_prod', tsum_eq_single a fun a' e => by simp [ind_neg e]]
  simp [ind]
theorem tossLaw_none (A e ω s) : T.tossLaw A e none (ω, s) = T.toss A ω * (T.total A).map (·.1) s := by
  rw [← mean_ind_eq, ← mean_ind_eq (T.toss A), ← mean_ind_eq (PMF.map _ _), KeyOnly.mean_map', ← mean_mul_const]
  simp only [tossLaw, Option.elim, bind_pure_comp, mean_bind', Common.mean_map', Prod.mk.injEq, ind_and, mean_mul]

variable {v : T.View} (meets : T.Meets good n)
include meets
/-- The planned toss and value cover the true ones. -/
theorem cover (h : v.Ok k ball) :
    v.tossMass * v.shown.elim 1 ((T.total v.team).map (·.1)) ≤ .ofReal n.Z * v.ahead fun _ => 1 := by
  have Z : 1 ≤ ENNReal.ofReal n.Z := ENNReal.one_le_ofReal.2 meets.ranges.2.1
  cases a : v.plan with
  | none => rw [ahead_none (.inl a), mul_one]; exact le_mul_of_one_le_left' Z
  | some π =>
    obtain ⟨t, b⟩ := Option.ne_none_iff_exists'.1 (h.toss (a ▸ Option.some_ne_none _))
    rw [ahead_some a b, ← mean_mul]
    refine le_mean _ fun p hp => ?_
    have e : v.shown.elim 1 ((T.total v.team).map (·.1)) =
        ∑' s, (T.total v.team).map (·.1) s * ind (∀ s', v.shown = some s' → s' = s) := by
      cases v.shown with
      | none => simp only [reduceCtorEq, false_imp_iff, implies_true, ind_pos, mul_one, PMF.tsum_coe, Option.elim]
      | some s => rw [tsum_eq_single s fun s' e => by rw [ind_neg fun c => e (c s rfl).symm, mul_zero]]; simp [ind]
    rw [e, tossMass, b, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun s => ?_
    rw [mul_one, ← mul_assoc, ← mul_assoc]
    refine mul_le_mul_left ?_ _
    cases c : p.1 with
    | none => rw [tossLaw_none]; exact le_mul_of_one_le_left' Z
    | some c' => exact (meets.tilt v.team t.1 c'.2 ((h.plan π a p hp).1 c' c) t.2 s).1
/-- At safe values they cover the ideal masses. -/
theorem cover_top (h : v.Ok k ball) {t c s} (ht : v.tossed = some t) (hc : v.closed = some (some c, True)) (hs : v.shown = some s) :
    v.tossMass * T.top v.team s * ind (T.safe v.team t.1 t.2 v.chal s) ≤ .ofReal n.Z * v.ahead fun _ => 1 := by
  by_cases safe : T.safe v.team t.1 t.2 v.chal s
  swap; · rw [ind_neg safe, mul_zero]; exact zero_le
  obtain ⟨π, a⟩ := Option.ne_none_iff_exists'.1 (h.close (hc ▸ Option.some_ne_none _))
  have e : v.chal = c := by simp [chal, hc]
  rw [ind_pos safe, mul_one, ahead_some a ht, ← mean_mul, tossMass, ht]
  refine le_mean _ fun p hp => ?_
  obtain ⟨c', b, rfl⟩ := Option.map_eq_some_iff.1 ((h.plan π a p hp).2 _ hc)
  refine ((meets.tilt v.team t.1 c'.2 (h.fit _ _ hc) t.2 s).2 (e ▸ safe)).trans (mul_le_mul_right ?_ _)
  refine le_trans (le_of_eq ?_) (ENNReal.le_tsum s)
  rw [b, ind_pos fun s' q => Option.some.inj (q.symm.trans hs), mul_one, mul_one]; rfl

variable (hk : good κ k)
omit meets in
variable (v) in
/-- The whole crew has opened, and the pick is admissible. -/
def Ready : Prop := Fit v.chal ∧ ∀ i : T.crew v.team, ∃ tw, v.twists i = some tw
variable (v) in
/-- The weight of the premise on releases, at the twists and the pick of a view. -/
def xi : (T.crew v.team → Pair) → ℤ → ℝ≥0∞ :=
  if h : v.Ready then (meets.release κ k hk v.team (fun i => (h.2 i).choose) v.chal h.1).choose else 1
variable (v) in
def extra : ℝ≥0∞ := v.last.elim 1 fun e => v.xi meets hk (fun i => e.1 i) (v.shown.getD 0)
omit meets in
theorem Ok.ready (h : v.Ok k ball) {c b} (hc : v.closed = some (some c, b)) (hs : v.shown ≠ none) : v.Ready :=
  ⟨by simpa [chal, hc] using h.fit c b hc, fun i => Option.ne_none_iff_exists'.1 fun a => h.opened hs i.2 ((h.twist i).1 a)⟩
theorem real_le_mid (h : v.Ok k ball) (hm : ∀ e, v.last = some e → ¬ e.2) :
    (v.real κ k fun _ => 1) ≤ .ofReal (n.Z * n.k ^ n.h) * v.extra meets hk * v.mid κ k fun _ => 1 := by
  have k0 : 0 ≤ n.k := zero_le_one.trans meets.ranges.1
  rw [ENNReal.ofReal_mul (zero_le_one.trans meets.ranges.2.1), ENNReal.ofReal_pow k0, mid]
  cases l : v.last with
  | none =>
    have : (v.real κ k fun _ => 1) ≤ .ofReal n.k ^ n.h * v.flat * v.values *
        (v.tossMass * v.shown.elim 1 ((T.total v.team).map (·.1))) := by
      cases s : v.shown with
      | none => simpa using real_hidden meets hk h s
      | some s' => simpa only [map_fst_apply, mul_assoc, mul_one, Option.elim] using real_plain meets hk h s l fun _ => 1
    refine this.trans ((mul_le_mul_right (cover meets h) _).trans_eq ?_)
    simp only [extra, nonces, l, Option.elim]; ring
  | some e =>
    obtain ⟨-, e', ω, c, s, h1, h2, h3, h4⟩ := h.last (l ▸ Option.some_ne_none _)
    have r := h.ready h2 (h4 ▸ Option.some_ne_none _)
    refine (real_released meets hk h h4 l (hm e l) h1 (fun i => (r.2 i).choose_spec)
      (meets.release κ k hk v.team (fun i => (r.2 i).choose) v.chal r.1).choose_spec.2).trans ?_
    have := cover_top meets h h1 h2 h4
    simp only [extra, xi, dif_pos r, l, h4, Option.elim, Option.getD]
    generalize (meets.release κ k hk v.team (fun i => (r.2 i).choose) v.chal r.1).choose (fun i => e.1 i) s = X
    calc _ = .ofReal n.k ^ n.h * v.flat * v.values * v.nonces κ k * X * (v.tossMass * T.top v.team s *
          ind (T.safe v.team e' ω v.chal s)) := by ring
      _ ≤ _ := mul_le_mul_right this _
      _ = _ := by ring

omit meets in
theorem mid_le (meets : T.Meets good n) (hk : good κ k) (u : Prog T.Act Act.Full Unit) :
    value (T.realUnit κ k ball) (T.midUnit κ k ball) (fun _ r => ¬ r.2.2) (fun x r => x.Released r.1) n.α (.ofReal n.M) u
      (point none) (point none) ≤ .ofReal (n.Z * n.k ^ n.h) ^ n.α := by
  obtain ⟨hk1, hZ, ha, hM, -⟩ := meets.ranges
  have a0 : 0 ≤ n.α := by linarith
  set K := ENNReal.ofReal (n.Z * n.k ^ n.h)
  refine value_view (fun v => if ∃ e, v.last = some e ∧ e.2 then ⊤ else (K * v.extra meets hk) ^ n.α * v.mid κ k fun _ => 1) ha
    (ENNReal.one_le_rpow (ENNReal.one_le_ofReal.2 (one_le_mul_of_one_le_of_one_le hZ (one_le_pow₀ hk1))) (by linarith))
    (fun A => by simp [mid_new, extra, K]) (fun v h => ?_) (fun v x h hx => ?_) u
  · split_ifs with m
    · exact le_top
    · exact div_le_of_le ha (real_le_mid meets hk h fun e a b => m ⟨e, a, b⟩)
  have l := h.last_none hx
  have top : (if ∃ e, v.last = some e ∧ e.2 then ⊤ else (K * v.extra meets hk) ^ n.α * v.mid κ k fun _ => 1) =
      K ^ n.α * v.mid κ k fun _ => 1 := by simp [l, extra]
  rw [top]
  have plain (hr : ∀ s, (v.move k ball x s).last = v.last ∧ ¬ x.Released (v.reply k x s).1) : v.after k ball x (fun r w =>
      if r.2.2 then 0 else (if x.Released r.1 then (ENNReal.ofReal n.M)⁻¹ else 1) *
        if ∃ e, w.last = some e ∧ e.2 then ⊤ else (K * w.extra meets hk) ^ n.α * w.mid κ k fun _ => 1) ≤
      K ^ n.α * v.mid κ k fun _ => 1 := by
    refine (after_mono (G := fun _ w => K ^ n.α * w.mid κ k fun _ => 1) fun s _ => ?_).trans ?_
    · split_ifs with a b c <;> simp_all [extra]
    · rw [after_mul]
      exact mul_le_mul_right ((mid_step h hx fun _ => 1).trans_eq (by simp only [mean_const])) _
  cases x with
  | release π =>
    obtain ⟨-, e', ω, c, s, h1, h2, h3, h4, -⟩ := id hx
    have r := h.ready h2 (h4 ▸ Option.some_ne_none _)
    refine (after_mono (G := fun y w => (ENNReal.ofReal n.M)⁻¹ * K ^ n.α *
      w.mid κ k fun _ => v.xi meets hk (fun i => y.2.1 i) s ^ n.α) fun e _ => ?_).trans ?_
    · split_ifs with a b c d
      · exact zero_le
      · obtain ⟨_, ⟨⟩, c⟩ := c; exact absurd c a
      · rw [ENNReal.mul_rpow_of_nonneg _ _ a0, mul_assoc, mul_assoc, ← (mid_weighs κ k _).mul]
        simp only [extra, move, h4, Option.elim, Option.getD, mul_one]; rfl
      all_goals exact absurd (Option.some_ne_none _) b
    rw [after_mul, mul_comm _ (K ^ _), mul_assoc]
    refine mul_le_mul_right ?_ _
    refine (mul_le_mul_right ((mid_step h hx fun y => v.xi meets hk (fun i => y.1.2.1 i) s ^ n.α).trans
      ((mid_weighs κ k v).mono (g' := fun _ => .ofReal n.M * 1) ?_)) _).trans ?_
    · rintro ⟨z, ahead, sum⟩ rfl
      rw [midStep, KeyOnly.mean_map', mul_one, xi, dif_pos r]
      simpa [chal] using (meets.release κ k hk v.team (fun i => (r.2 i).choose) v.chal r.1).choose_spec.1 (fun i => (v.images i).getD 0) s
    · rw [(mid_weighs κ k v).mul, ← mul_assoc]
      exact mul_le_of_le_one_left' (ENNReal.inv_mul_le_one _)
  | _ => exact plain fun s => ⟨rfl, not_false⟩
end Ml87.Pingo.Test.View
