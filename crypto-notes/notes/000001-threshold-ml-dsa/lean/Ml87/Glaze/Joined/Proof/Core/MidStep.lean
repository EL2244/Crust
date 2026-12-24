import Ml87.Glaze.Joined.Proof.Core.View
import Ml87.Glaze.Centred.JointTest.Proof.MidStep
-- A copy of `Glaze.Joined.Proof.Core.MidStep` at the constants of ML-DSA-87.
/-! # A call of the middle host covers the weights of the next view -/
noncomputable section
namespace Glaze.Game.Joined.Test.View
open Common Common.KeyOnly Common.Ladder.Inter Function Classical JointTest Core Units
open JointTest.Test.View (mean_split)
open Finset hiding image
open scoped ENNReal
variable {T : Test} {κ : T.Known} {k : Key} {ball : Dig → Out} {A : T.Team} {mk : T.Slot → Prop} {v : T.View} {p : T.Head} {n : ℕ} {done : Prop}
/-- An image and 1,024 values. -/
def opening : PMF (Common.Vec 8 Fq × (Fin 1024 → Out)) := inside.bind fun w => (Common.unif (Fin 1024 → Out)).map (w, ·)
theorem mean_opening (g : Common.Vec 8 Fq × (Fin 1024 → Out) → ℝ≥0∞) :
    mean opening g = ∑' w, ∑' y, inside w * (Fintype.card (Fin 1024 → Out) : ℝ≥0∞)⁻¹ * g (w, y) := by
  rw [opening, mean_bind, mean]
  refine tsum_congr fun w => ?_
  rw [mean_map, mean, ← ENNReal.tsum_mul_left]
  exact tsum_congr fun y => by rw [unif_apply, mul_assoc]
theorem picks_opening {A} (shift : Pad 11) (g : Picks → ℝ≥0∞) :
    mean (T.picks k ball A) g = mean opening fun r => g (T.picked ball A k.pub (cells r.1 + shift) r.2, r.2) := by
  rw [mean_picks k ball shift, mean_opening]
/-- To show the pick and then plan given it, or to plan and then show given the plan. -/
theorem replan_swap {A} (shift : Pad 11) (F : Picks → Common.Vec 8 Fq × (Fin 1024 → Out) → ℝ≥0∞) :
    mean opening (fun r => mean (T.replan k ball A (T.picked ball A k.pub (cells r.1 + shift) r.2) r.2) (F · r)) =
      mean (T.picks k ball A) fun p => mean (p.1.elim (inside.map (·, p.2)) (T.givenPick ball A k.pub shift)) (F p) := by
  let f := fun r : Common.Vec 8 Fq × (Fin 1024 → Out) => T.picked ball A k.pub (cells r.1 + shift) r.2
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
attribute [local irreducible] writes picked givenPick picks replan
theorem mean_sum {α ι : Type} (l : PMF α) (f : α → ι → ℝ≥0∞) : mean l (fun a => ∑' i, f a i) = ∑' i, mean l (f · i) := by
  simp only [mean, ← ENNReal.tsum_mul_left]; exact ENNReal.tsum_comm
theorem split_plan {α β : Type} (π : PMF α) (f : α × β → ℝ≥0∞) : ∑' q : α × β, π q.1 * f q = mean π fun a => ∑' b, f (a, b) := by
  rw [ENNReal.tsum_prod']; simp only [mean, ENNReal.tsum_mul_left]
theorem nonces_none (h : v.last = none) : v.nonces κ k A = 1 := by rw [nonces, h]; rfl
theorem ahead_hidden (h : v.shown = none) (q) : v.ahead q = v.plan q.1 := by
  rw [ahead, ind_pos fun _ e => absurd (h ▸ e) (by simp), mul_one]
/-- A step keeps the plan. -/
theorem mid_keeps {x : T.Act} {z : T.Plan} {r} (hr : r ∈ (T.midStep κ k ball A x z).support) : r.2.pick = z.pick ∧ r.2.v = z.v := by
  cases x
  case score i c =>
    rw [(PMF.mem_support_pure_iff ..).1 hr]
    split_ifs <;> exact ⟨rfl, rfl⟩
  all_goals obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; exact ⟨rfl, rfl⟩

variable (h : v.Ok k ball p.team p.released)
include h
theorem mid_draw {i tw} (hx : p.Allows n v.toShot (.draw i tw)) (G) :
    (v.after k ball p.team (.draw i tw) fun r w => w.mid κ k p.team fun t => G (r, t)) = v.mid κ k p.team fun s => mean (T.midStep κ k ball p.team (.draw i tw) s) G := by
  have l := h.last_none hx
  rw [after_draw]
  simp only [mid, midStep, mean_map]
  refine ENNReal.tsum_comm.trans (tsum_congr fun q => ?_)
  rw [mean, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun w => ?_
  rw [flat_update (v := v) (v' := v.move k ball p.team (.draw i tw) w) hx.1 hx.2 w rfl, nonces_none l, nonces_none (v := v.move k ball p.team (.draw i tw) w) l]
  exact (by intros; ring : ∀ a b c d e : ℝ≥0∞, a * b * c * 1 * d * e = a * c * 1 * d * (b * e)) _ _ _ _ _
theorem mid_score {i c} (hx : p.Allows n v.toShot (.score i c)) (G) :
    (v.after k ball p.team (.score i c) fun r w => w.mid κ k p.team fun t => G (r, t)) = v.mid κ k p.team fun s => mean (T.midStep κ k ball p.team (.score i c) s) G := by
  by_cases o : T.Others p.team i (v.scored · ≠ none)
  · have s := h.unshown hx Bool.false_ne_true
    rw [after_score_last c _ o]
    simp only [mid]
    refine ENNReal.tsum_comm.trans (tsum_congr fun q => ?_)
    rw [tsum_eq_single q.2 fun s' ne => by rw [ahead, ind_neg fun e => ne (e s' rfl), mul_zero, mul_zero, zero_mul], ahead_hidden s, ahead,
      ind_pos (p := ∀ a, (v.move k ball p.team (.score i c) (some q.2)).shown = some a → a = q.2) fun _ e => (Option.some.inj e).symm, mul_one, midStep]
    exact congrArg₂ _ rfl (((mean_pure' ..).trans (congrArg G (if_pos o))).symm)
  · rw [after_score_other c _ o]
    refine tsum_congr fun q => congrArg₂ _ rfl ?_
    dsimp only
    rw [midStep]
    exact ((mean_pure' ..).trans (congrArg G (if_neg o))).symm
theorem mid_last {i tw msg shift} (hx : p.Allows n v.toShot (.last i tw msg shift)) (G) :
    (v.after k ball p.team (.last i tw msg shift) fun r w => w.mid κ k p.team fun t => G (r, t)) =
      v.mid κ k p.team fun s => mean (T.midStep κ k ball p.team (.last i tw msg shift) s) G := by
  have l := h.last_none hx
  have hs := h.unshown hx Bool.false_ne_true
  let F (q : Picks) (r : Common.Vec 8 Fq × (Fin 1024 → Out)) : ℝ≥0∞ := ∑' s, G (v.reply k p.team (.last i tw msg shift) r, { v.toShot with
      images := update v.images i (some r.1), closed := some (q.1.map (·.2), T.Others p.team i (v.images · ≠ none)), pick := q.1, values := q.2, v := s })
  have left (r : Common.Vec 8 Fq × (Fin 1024 → Out)) :
      ((v.move k ball p.team (.last i tw msg shift) r).mid κ k p.team fun t => G (v.reply k p.team (.last i tw msg shift) r, t)) = v.flat p.team *
        (inside r.1 * (Fintype.card (Fin 1024 → Out) : ℝ≥0∞)⁻¹ *
          mean (T.replan k ball p.team (T.picked ball p.team k.pub (cells r.1 + shift) r.2) r.2) (F · r)) := by
    rw [mid, flat_update (v := v) (v' := v.move k ball p.team (.last i tw msg shift) r) hx.1 hx.2.1 r.1 rfl,
      nonces_none (v := v.move k ball p.team (.last i tw msg shift) r) l, mul_one, values, if_neg (by exact Option.some_ne_none _)]
    simp only [ahead_hidden (v := v.move k ball p.team (.last i tw msg shift) r) hs, mul_assoc, ENNReal.tsum_mul_left]
    refine congrArg _ (congrArg _ (congrArg _ ?_))
    rw [ENNReal.tsum_prod']
    simp only [ENNReal.tsum_mul_left]
    refine mean_congr (T.replan ..) fun q hq => ?_
    have := ((h.move hx r trivial).plan q hq).2 _ rfl
    simp only [F, this]; rfl
  rw [after_last, mid, nonces_none l, values, if_pos hx.2.2]
  simp only [left, ahead_hidden hs, h.fresh hx.2.2, mul_one, mul_assoc (v.flat p.team), ENNReal.tsum_mul_left (a := v.flat p.team)]
  refine congrArg _ (((mean_opening _).symm.trans (replan_swap (k := k) (ball := ball) shift F)).trans ?_)
  refine Eq.trans (mean_congr _ fun q _ => ?_) (split_plan _ fun q => mean (T.midStep κ k ball p.team (.last i tw msg shift) (v.planned q)) G).symm
  refine (mean_sum ..).trans (tsum_congr fun s => ?_)
  rw [midStep, mean_map]
  rfl
theorem mid_release {π} (hx : p.Allows n v.toShot (.release π)) (G) :
    (v.after k ball p.team (.release π) fun r w => w.mid κ k p.team fun t => G (r, t)) ≤
      v.mid κ k p.team fun s => mean (T.midStep κ k ball p.team (.release π) s) G := by
  let emb (y : T.crew p.team → Pair) : T.Aside := (fun j => if h : j ∈ T.crew p.team then y ⟨j, h⟩ else 0, False)
  rw [after_release]
  simp only [mid]
  refine ENNReal.tsum_comm.trans_le (ENNReal.tsum_le_tsum fun q => ?_)
  have right : mean (T.midStep κ k ball p.team (.release π) (v.planned q)) G = ∑' y, v.cosets κ k p.team y * G (v.reply k p.team (.release π) (emb y), v.planned q) := by
    simp only [midStep, mean_map]
    refine tsum_congr fun y => congrArg _ (congrArg G ?_)
    have : ∑ j ∈ T.crew p.team, (emb y).1 j = ∑ i, y i := by
      rw [← sum_coe_sort]; exact sum_congr rfl fun i _ => dif_pos i.2
    simp only [reply, this]; rfl
  have left (e : T.Aside) : (v.move k ball p.team (.release π) e).nonces κ k p.team * G (v.reply k p.team (.release π) e, v.planned q) ≤
      ∑' y, ind (e = emb y) * (v.cosets κ k p.team y * G (v.reply k p.team (.release π) (emb y), v.planned q)) := by
    show ind (¬ e.2 ∧ ∀ j ∉ T.crew p.team, e.1 j = 0) * v.cosets κ k p.team (fun i => e.1 i) * _ ≤ _
    by_cases c : ¬ e.2 ∧ ∀ j ∉ T.crew p.team, e.1 j = 0
    · have m : e = emb fun i => e.1 i := Prod.ext (funext fun j => by
        by_cases hj : j ∈ T.crew p.team
        · simp only [emb, dif_pos hj]
        · simp only [emb, dif_neg hj, c.2 j hj]) (eq_false c.1)
      refine le_trans (le_of_eq ?_) (ENNReal.le_tsum fun i : T.crew p.team => e.1 i)
      rw [ind_pos c, ind_pos m, ← m, mul_assoc]
    · rw [ind_neg c, zero_mul, zero_mul]; exact zero_le
  rw [right, nonces_none (h.last_none hx), mul_one]
  refine (ENNReal.tsum_le_tsum fun e => (le_of_eq ?_).trans (mul_le_mul_right (left e) (v.flat p.team * v.values * v.ahead q))).trans (le_of_eq ?_)
  · exact (by intros; ring : ∀ a b c d e : ℝ≥0∞, a * b * c * d * e = a * b * d * (c * e)) _ _ _ _ _
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_comm]
  refine congrArg _ (tsum_congr fun y => ?_)
  rw [tsum_eq_single (emb y) fun e ne => by rw [ind_neg ne, zero_mul], ind_pos rfl, one_mul]
omit h in
theorem mid_step (h : v.Ok k ball p.team p.released) {x : T.Act} (hx : p.Allows n v.toShot x) (G : x.Full × T.Plan → ℝ≥0∞) :
    (v.after k ball p.team x fun r w => w.mid κ k p.team fun t => G (r, t)) ≤ v.mid κ k p.team fun s => mean (T.midStep κ k ball p.team x s) G := by
  cases x with
  | draw i tw => exact (mid_draw h hx G).le
  | last i tw msg shift => exact (mid_last h hx G).le
  | score i c => exact (mid_score h hx G).le
  | release π => exact mid_release h hx G
end Glaze.Game.Joined.Test.View
