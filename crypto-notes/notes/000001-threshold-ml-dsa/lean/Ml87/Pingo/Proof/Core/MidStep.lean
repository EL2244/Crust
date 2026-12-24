import Ml87.Pingo.Proof.Core.Weights
import Common.Threshold.Proof.Fixed
-- A copy of `Ml87.Glaze.JointTest.Proof.MidStep` with the bits of a cell free.
/-! # A call of the middle host covers the weights of the next view -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Ml87.Pingo.Test.View
open _root_.JointTest hiding Test Rules cells summed Forges ForgerCalls CellsUniform
open Common Common.KeyOnly Common.Ladder.Inter Function Classical Ml87.Pingo.Proof
open _root_.JointTest.Proof hiding high_injective high_rare pick_fit pick_none pick_first inside_cells inside_low fixed_picking picked_some picked_none cellsUniform card_cell cells_uniform cell_high
open Finset hiding image
open scoped ENNReal
variable {T : Test} [T.Sized] {κ : T.Known} {k : Key} {ball : Dig → Out} {v : T.View}

/-- A mean splits by the value of a function. -/
theorem mean_split {R C : Type} (ρ : PMF R) (f : R → C) (φ : C → R → ℝ≥0∞) : mean ρ (fun r => φ (f r) r) =
    ∑' c, ρ.toOuterMeasure {r | f r = c} * mean (given ρ (f · = c)) (φ c) := by
  have e (c : C) : ρ.toOuterMeasure {r | f r = c} * mean (given ρ (f · = c)) (φ c) = mean ρ fun r => ind (f r = c) * φ c r :=
    (mul_mean_given ρ (f · = c) (φ c)).trans (mean_congr _ fun r _ => by unfold ind; split_ifs <;> simp)
  simp only [e]
  simp only [mean]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun r => ?_
  rw [tsum_eq_single (f r) fun c hc => by rw [ind_neg (Ne.symm hc), zero_mul, mul_zero], ind_pos rfl, one_mul]

/-- An image and 64 values. -/
def opening : PMF (Common.Vec 8 Fq × (Fin 64 → Out)) := inside.bind fun w => (Common.unif (Fin 64 → Out)).map (w, ·)
theorem mean_opening (g : Common.Vec 8 Fq × (Fin 64 → Out) → ℝ≥0∞) :
    mean opening g = ∑' w, ∑' y, inside w * (Fintype.card (Fin 64 → Out) : ℝ≥0∞)⁻¹ * g (w, y) := by
  rw [opening, mean_bind, mean]
  refine tsum_congr fun w => ?_
  rw [mean_map, mean, ← ENNReal.tsum_mul_left]
  exact tsum_congr fun y => by rw [unif_apply, mul_assoc]
theorem picks_opening {A} (shift : Pad T.bits) (g : Picks → ℝ≥0∞) :
    mean (T.picks k ball A) g = mean opening fun r => g (T.picked ball A k.pub (cells T.bits r.1 + shift) r.2, r.2) := by
  rw [mean_picks k ball shift, mean_opening]
/-- To show the pick and then plan given it, or to plan and then show given the plan. -/
theorem replan_swap {A} (shift : Pad T.bits) (F : Picks → Common.Vec 8 Fq × (Fin 64 → Out) → ℝ≥0∞) :
    mean opening (fun r => mean (T.replan k ball A (T.picked ball A k.pub (cells T.bits r.1 + shift) r.2) r.2) (F · r)) =
      mean (T.picks k ball A) fun p => mean (p.1.elim (inside.map (·, p.2)) (T.givenPick ball A k.pub shift)) (F p) := by
  let f := fun r : Common.Vec 8 Fq × (Fin 64 → Out) => T.picked ball A k.pub (cells T.bits r.1 + shift) r.2
  refine (mean_split opening f fun c r => mean (T.replan k ball A c r.2) (F · r)).trans (.symm ((mean_split (T.picks k ball A) (·.1)
    fun c p => mean (c.elim (inside.map (·, p.2)) (T.givenPick ball A k.pub shift)) (F p)).trans (tsum_congr fun c => ?_)))
  cases c with
  | none =>
    rw [mul_mean_given, mul_mean_given opening (f · = none), picks_opening shift]
    simp only [Option.elim, replan, if_true, mean_pure', mean_map, opening, mean_bind, f, picked_none]
    rw [mean_comm inside, mean_comm inside]
    refine mean_congr _ fun y _ => ?_
    by_cases e : ∀ j, ¬ Fit (chals ball y j)
    · have e' (x) : T.picked ball A k.pub x y = none := (picked_none ..).2 e
      simp only [if_pos e, e', mean_const]
    · simp only [if_neg e]
  | some c =>
    have m : (T.picks k ball A).toOuterMeasure {p | p.1 = some c} = opening.toOuterMeasure {r | f r = some c} := by
      rw [← mean_ind, ← mean_ind, picks_opening shift]
    rw [m]
    simp only [Option.elim, replan, reduceCtorEq, if_false]
    exact congrArg _ (mean_comm ..)

theorem ahead_tsum {ι : Type} (c : ι → ℝ≥0∞) (g : ι → Option Ahead → ℝ≥0∞) :
    v.ahead (fun a => ∑' i, c i * g i a) = ∑' i, c i * v.ahead (g i) := by
  by_cases h : v.plan = none ∨ v.tossed = none
  · simp only [ahead_none h, ← ENNReal.tsum_mul_left, mul_left_comm]
  · obtain ⟨π, a⟩ := Option.ne_none_iff_exists'.1 fun e => h (.inl e)
    obtain ⟨t, b⟩ := Option.ne_none_iff_exists'.1 fun e => h (.inr e)
    simp only [ahead_some a b, mean, ← ENNReal.tsum_mul_left]
    refine (tsum_congr fun _ => ENNReal.tsum_comm).trans (ENNReal.tsum_comm.trans ?_)
    simp only [mul_left_comm]
theorem nonces_none (h : v.last = none) : v.nonces κ k = 1 := by rw [nonces, h]; rfl
theorem ind_hidden (h : v.shown = none) (s : ℤ) : ind (∀ s', v.shown = some s' → s' = s) = 1 :=
  ind_pos fun _ e => absurd (h ▸ e) (by simp)

theorem mid_new (A : T.Team) (g : T.Plan → ℝ≥0∞) : mid κ k ({ team := A } : T.View) g = g { team := A } := by
  rw [mid, ahead_none (.inl rfl)]
  simp [flat, values, nonces, tossMass]

/-! ## The steps of the middle host -/
section Steps
open Common.Threshold.Witness
variable (z : T.Plan)
theorem plan_early (e) (h : z.shown ≠ none) (G) : mean (T.midStep κ k ball (.toss e) z) G =
    mean (T.toss z.team) fun ω => G (((some ω, []), 0, False), { z with tossed := some (e, ω) }) := by
  simp only [midStep, fakeStep, fake, if_pos h, mean_map, sample_bind, fixed_draw, Pg.pure_eq, fixed_ret, mean_bind, mean_pure]
theorem plan_toss (e) (h : z.shown = none) (G) : mean (T.midStep κ k ball (.toss e) z) G =
    mean (T.picks k ball z.team) fun p => mean (T.tossLaw z.team e p.1) fun r =>
      G (((some r.1, []), 0, False), { z with tossed := some (e, r.1), ahead := some ⟨p.1, p.2, r.2⟩ }) := by
  simp only [midStep, fakeStep, fake, if_neg (not_not.2 h), mean_map, KeyOnly.fixed_bind, mean_bind]
  refine congrArg (mean (T.picks k ball z.team)) (funext fun p => ?_)
  simp only [sample, fixed_draw, Pg.pure_eq, fixed_ret, mean_bind, mean_pure]
  rfl
theorem plan_draw (i tw) (G) : mean (T.midStep κ k ball (.draw i tw) z) G =
    mean inside fun w => G (((some w, []), 0, False), { z with images := update z.images i (some w) }) := by
  simp only [midStep, fakeStep, fake, mean_map, sample_bind, fixed_draw, Pg.pure_eq, fixed_ret, mean_bind, mean_pure]
theorem plan_other (i c) (h : ¬ z.Others i (z.scored · ≠ none)) (G) : mean (T.midStep κ k ball (.score i c) z) G =
    G (((none, []), 0, False), { z with scored := update z.scored i (some c) }) := by
  simp only [midStep, fakeStep, fake, if_neg h, mean_map, Pg.pure_eq, fixed_ret, mean_pure]
theorem plan_score (i c) (h : z.Others i (z.scored · ≠ none)) (G) : mean (T.midStep κ k ball (.score i c) z) G =
    mean (z.ahead.elim ((T.total z.team).map (·.1)) fun a => pure a.v) fun s =>
      G (((some s, []), 0, False), { z with scored := update z.scored i (some c), shown := some s }) := by
  simp only [midStep, fakeStep, fake, if_pos h, mean_map, KeyOnly.fixed_bind, mean_bind]
  cases z.ahead <;>
    simp only [Option.elim, KeyOnly.fixed_map, sample, fixed_draw, Pg.pure_eq, fixed_ret, mean_bind, mean_pure, mean_map, mean_pure']
end Steps

variable (h : v.Ok k ball)
include h
theorem mid_toss {e} (hx : v.Allows (.toss e)) (G) : (v.after k ball (.toss e) fun r w => w.mid κ k fun t => G (r, t)) =
    v.mid κ k fun s => mean (T.midStep κ k ball (.toss e) s) G := by
  have a := h.toss_plan hx
  rw [after_toss, mid, ahead_none (.inl a), tossMass, hx.1]
  by_cases s : v.shown = none
  · rw [plan_toss _ _ s, show v.shown.elim 1 _ = (1 : ℝ≥0∞) by rw [s]; rfl]
    have (ω : T.Toss) : ((v.move k ball (.toss e) ω).mid κ k fun t => G (v.reply k (.toss e) ω, t)) =
        v.flat * v.values * v.nonces κ k * mean (T.picks k ball v.team) fun p => ∑' s, T.tossLaw v.team e p.1 (ω, s) *
          G (((some ω, []), 0, False), { v.toSeen with tossed := some (e, ω), ahead := some ⟨p.1, p.2, s⟩ }) := by
      rw [mid, ahead_some (π := T.picks k ball v.team) (t := (e, ω)) (if_pos s) rfl]
      refine congrArg _ (congrArg _ (funext fun p => tsum_congr fun s' => ?_))
      rw [ind_hidden (v := v.move k ball (.toss e) ω) s, mul_one]; rfl
    simp only [this, ENNReal.tsum_mul_left, Option.elim, one_mul]
    refine congrArg _ ?_
    simp only [mean, ← ENNReal.tsum_mul_left]
    rw [ENNReal.tsum_comm]
    exact tsum_congr fun p => by symm; exact ENNReal.tsum_prod'
  · rw [plan_early _ _ s, mean, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun ω => ?_
    rw [mid, ahead_none (.inl (if_neg s))]
    refine congrArg _ ?_
    rw [Option.elim, one_mul, ← mul_assoc, mul_comm _ (T.toss _ ω)]; rfl
theorem mid_draw {i tw} (hx : v.Allows (.draw i tw)) (G) : (v.after k ball (.draw i tw) fun r w => w.mid κ k fun t => G (r, t)) =
    v.mid κ k fun s => mean (T.midStep κ k ball (.draw i tw) s) G := by
  have l := h.last_none hx
  rw [funext fun s => plan_draw s i tw G]
  simp only [mean]
  rw [after_draw, mid, ahead_tsum, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun w => ?_
  rw [mid, flat_update (v := v) (v' := v.move k ball (.draw i tw) w) hx.1 hx.2 w rfl rfl, nonces_none l,
    nonces_none (v := v.move k ball (.draw i tw) w) l, mul_one, mul_one, ← mul_assoc, mul_right_comm v.flat]
  rfl
theorem mid_score {i c} (hx : v.Allows (.score i c)) (G) : (v.after k ball (.score i c) fun r w => w.mid κ k fun t => G (r, t)) =
    v.mid κ k fun s => mean (T.midStep κ k ball (.score i c) s) G := by
  by_cases o : v.Others i (v.scored · ≠ none)
  · have s := h.score_shown hx
    rw [after_score_last c _ o, (v.mid_weighs κ k).congr fun z hz => plan_score z i c (by rw [← hz] at o; exact o) G]
    simp only [mid]
    refine (ENNReal.tsum_mul_left (a := v.flat * v.values * v.nonces κ k)).trans (congrArg _ ?_)
    by_cases n : v.plan = none ∨ v.tossed = none
    · rw [ahead_none n, show v.shown.elim 1 _ = (1 : ℝ≥0∞) by rw [s]; rfl]
      simp only [Option.elim, mul_one, mean, ← ENNReal.tsum_mul_left]
      refine tsum_congr fun s' => ?_
      rw [ahead_none (v := v.move k ball (.score i c) (some s')) n, mul_assoc]; rfl
    · obtain ⟨π, a⟩ := Option.ne_none_iff_exists'.1 fun e => n (.inl e)
      obtain ⟨t, b⟩ := Option.ne_none_iff_exists'.1 fun e => n (.inr e)
      rw [ahead_some a b, tsum_congr fun s' => ahead_some (v := v.move k ball (.score i c) (some s')) a b _]
      simp only [mean, ← ENNReal.tsum_mul_left]
      refine ENNReal.tsum_comm.trans (tsum_congr fun p => ENNReal.tsum_comm.trans (tsum_congr fun s' => ?_))
      rw [tsum_eq_single s' fun s'' ne => by rw [ind_neg fun e => ne (e s'' rfl), mul_zero, zero_mul, mul_zero],
        ind_pos (p := ∀ a, (v.move k ball (.score i c) (some s')).shown = some a → a = s') fun _ e => (Option.some.inj e).symm,
        ind_hidden s, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
      refine congrArg _ (congrArg _ (.symm (mean_pure' ..)))
  · rw [after_score_other c _ o, (v.mid_weighs κ k).congr fun z hz => plan_other z i c (by rw [← hz] at o; exact o) G]
    rfl
theorem mid_last {i tw msg shift} (hx : v.Allows (.last i tw msg shift)) (G) :
    (v.after k ball (.last i tw msg shift) fun r w => w.mid κ k fun t => G (r, t)) =
      v.mid κ k fun s => mean (T.midStep κ k ball (.last i tw msg shift) s) G := by
  have l := h.last_none hx
  obtain ⟨t, b⟩ := Option.ne_none_iff_exists'.1 hx.2.2.1
  let F (p : Picks) (r : Common.Vec 8 Fq × (Fin 64 → Out)) : ℝ≥0∞ := ∑' s, T.tossLaw v.team t.1 p.1 (t.2, s) *
    ind (∀ s', v.shown = some s' → s' = s) * G (v.reply k (.last i tw msg shift) r, { v.toSeen with
      images := update v.images i (some r.1), closed := some (p.1.map (·.2), v.Others i (v.images · ≠ none)),
      ahead := some ⟨p.1, p.2, s⟩ })
  have left (r : Common.Vec 8 Fq × (Fin 64 → Out)) :
      ((v.move k ball (.last i tw msg shift) r).mid κ k fun t => G (v.reply k (.last i tw msg shift) r, t)) = v.flat *
        (inside r.1 * (Fintype.card (Fin 64 → Out) : ℝ≥0∞)⁻¹ *
          mean (T.replan k ball v.team (T.picked ball v.team k.pub (cells T.bits r.1 + shift) r.2) r.2) (F · r)) := by
    rw [mid, flat_update (v := v) (v' := v.move k ball (.last i tw msg shift) r) hx.1 hx.2.1 r.1 rfl rfl,
      nonces_none (v := v.move k ball (.last i tw msg shift) r) l, mul_one,
      ahead_some (v := v.move k ball (.last i tw msg shift) r) (t := t) rfl b, values, if_neg (by exact Option.some_ne_none _), mul_assoc v.flat, mul_assoc v.flat]
    refine congrArg _ (congrArg _ (mean_congr _ fun p hp => ?_))
    have := ((h.move hx r trivial).plan _ rfl p hp).2 _ rfl
    simp only [F, this]; rfl
  rw [after_last, mid, nonces_none l, values, if_pos hx.2.2.2, mul_one, mul_one, ahead_some (h.last_plan hx) b]
  simp only [left, ENNReal.tsum_mul_left (a := v.flat)]
  refine congrArg _ (((mean_opening _).symm.trans (replan_swap (k := k) (ball := ball) shift F)).trans
    (congrArg _ (funext fun p => ?_)))
  simp only [F, midStep, mean_map]
  simp only [mean, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_comm.trans (tsum_congr fun s => tsum_congr fun r => ?_)
  rw [mul_left_comm]; rfl
theorem mid_release {π} (hx : v.Allows (.release π)) (G) :
    (v.after k ball (.release π) fun r w => w.mid κ k fun t => G (r, t)) ≤
      v.mid κ k fun s => mean (T.midStep κ k ball (.release π) s) G := by
  let emb (y : T.crew v.team → Pair) : (T.Member → Pair) × Prop := (fun j => if h : j ∈ T.crew v.team then y ⟨j, h⟩ else 0, False)
  let H (e : (T.Member → Pair) × Prop) : ℝ≥0∞ :=
    v.ahead fun a => G (v.reply k (.release π) e, { v.toSeen with released := True, ahead := a })
  have right : (v.mid κ k fun s => mean (T.midStep κ k ball (.release π) s) G) =
      v.flat * v.values * ∑' y, v.cosets κ k y * H (emb y) := by
    rw [mid, nonces_none (h.last_none hx), mul_one, ← ahead_tsum]
    refine congrArg _ (congrArg _ (funext fun a => ?_))
    simp only [midStep, mean_map]
    refine tsum_congr fun y => congrArg _ (congrArg G ?_)
    have : ∑ j ∈ T.crew v.team, (emb y).1 j = ∑ i, y i := by
      rw [← sum_coe_sort]; exact sum_congr rfl fun i _ => dif_pos i.2
    simp only [reply, this]; rfl
  have left (e : (T.Member → Pair) × Prop) : ((v.move k ball (.release π) e).mid κ k fun t => G (v.reply k (.release π) e, t)) ≤
      v.flat * v.values * ∑' y, ind (e = emb y) * (v.cosets κ k y * H (emb y)) := by
    rw [mid, mul_assoc]
    refine mul_le_mul_right ?_ _
    show ind (¬ e.2 ∧ ∀ j ∉ T.crew v.team, e.1 j = 0) * v.cosets κ k (fun i => e.1 i) * H e ≤ _
    by_cases c : ¬ e.2 ∧ ∀ j ∉ T.crew v.team, e.1 j = 0
    · have m : e = emb fun i => e.1 i := Prod.ext (funext fun j => by
        by_cases hj : j ∈ T.crew v.team
        · simp only [emb, dif_pos hj]
        · simp only [emb, dif_neg hj, c.2 j hj]) (eq_false c.1)
      refine le_trans (le_of_eq ?_) (ENNReal.le_tsum fun i : T.crew v.team => e.1 i)
      rw [ind_pos c, ind_pos m, ← m, mul_assoc]
    · rw [ind_neg c, zero_mul, zero_mul]; exact zero_le
  rw [after_release, right]
  refine (ENNReal.tsum_le_tsum left).trans (le_of_eq ?_)
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_comm]
  refine congrArg _ (tsum_congr fun y => ?_)
  rw [tsum_eq_single (emb y) fun e ne => by rw [ind_neg ne, zero_mul], ind_pos rfl, one_mul]
omit h in
theorem mid_step (h : v.Ok k ball) {x : T.Act} (hx : v.Allows x) (G : x.Full × T.Plan → ℝ≥0∞) :
    (v.after k ball x fun r w => w.mid κ k fun t => G (r, t)) ≤ v.mid κ k fun s => mean (T.midStep κ k ball x s) G := by
  cases x with
  | start A => exact hx.elim
  | toss e => exact (mid_toss h hx G).le
  | draw i tw => exact (mid_draw h hx G).le
  | last i tw msg shift => exact (mid_last h hx G).le
  | score i c => exact (mid_score h hx G).le
  | release π => exact mid_release h hx G
end Ml87.Pingo.Test.View
