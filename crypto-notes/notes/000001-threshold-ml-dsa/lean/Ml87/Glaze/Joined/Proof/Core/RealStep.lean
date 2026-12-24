import Ml87.Glaze.Joined.Proof.Core.View
import Ml87.Glaze.Centred.JointTest.Proof.RealStep
-- A copy of `Glaze.Joined.Proof.Core.RealStep` at the constants of ML-DSA-87.
/-! # A call of the game moves its weights from one view to the next -/
noncomputable section
namespace Glaze.Game.Joined.Test.View
open Common Common.KeyOnly Common.Ladder.Inter Function Classical JointTest Core Units
open JointTest.Test.View (tsum_move extend_update extend_same)
open Finset hiding image
open scoped ENNReal
variable {T : Test} {κ : T.Known} {k : Key} {ball : Dig → Out} {A : T.Team} {mk : T.Slot → Prop} {v : T.View} {p : T.Head} {n : ℕ} {done : Prop}
theorem real_open (hl : v.last = none) (g : T.Slot → ℝ≥0∞) : v.real κ k p.team mk g = v.values *
    ∑' l : T.crew p.team → T.Loc, (∏ i : T.crew p.team, v.loc κ k p.team i (l i)) * ∑' b, v.coin p.team l b * g (v.slot p.team l b) := by
  simp only [real, hl, reduceCtorEq, false_imp_iff, implies_true, ind_pos, mul_one]
theorem real_unshown (hl : v.last = none) (hs : v.shown = none) (g : T.Slot → ℝ≥0∞) : v.real κ k p.team mk g = v.values *
    ∑' l : T.crew p.team → T.Loc, (∏ i : T.crew p.team, v.loc κ k p.team i (l i)) * g (v.slot p.team l false) := by
  rw [real_open hl]
  refine congrArg _ (tsum_congr fun l => congrArg _ ?_)
  simp [coin, hs, tsum_bool, ind]
theorem loc_sum (i : T.Member) (ψ : T.Loc → ℝ≥0∞) : ∑' l, v.loc κ k p.team i l * ψ l =
    mean (T.locLaw κ k p.team i (v.twists i) (v.scored i)) fun l => ind (l.1.map (image k.1.2 ·.2.2) = v.images i) * ψ l := by
  simp only [loc, mean, mul_assoc]

theorem real_fresh (A : T.Team) (g : T.Slot → ℝ≥0∞) : real κ k A mk (T.fresh k ball A) g = g {} := by
  have e (i : T.Member) : loc κ k A (T.fresh k ball A) i = point (none, none) := by
    funext l
    by_cases c : l = (none, none)
    · subst c; simp [loc, locLaw, point, ind, Test.fresh, show ∀ a : T.Loc, (pure a : PMF _) = PMF.pure a from fun _ => rfl]
    · simp [loc, locLaw, point, c, Test.fresh, show ∀ a : T.Loc, (pure a : PMF _) = PMF.pure a from fun _ => rfl]
  simp only [real, e]
  rw [tsum_congr fun l => congrArg (· * _) (prod_point (σ := fun _ => T.Loc) (fun _ => (none, none)) l), tsum_point]
  simp [values, slot, coin, Test.fresh, tsum_bool, ind]

theorem open_sum (h : v.Ok k ball p.team p.released) {i} (hi : i ∈ T.crew p.team) (him : v.images i = none) (tw : T.Twist)
    (F : Common.Vec 8 Fq → (T.crew p.team → T.Loc) → ℝ≥0∞) :
    ∑' l : T.crew p.team → T.Loc, (∏ j : T.crew p.team, v.loc κ k p.team j (l j)) * ∑' d, T.draw κ k p.team i tw d *
      F (image k.1.2 d.2) (update l ⟨i, hi⟩ (some (tw, d), (l ⟨i, hi⟩).2)) =
    ∑' w, ∑' l : T.crew p.team → T.Loc, (∏ j : T.crew p.team, (v.move k ball p.team (.draw i tw) w).loc κ k p.team j (l j)) * F w l := by
  have ht : v.twists i = none := (h.twist i).2 him
  have hs : v.scored i = none := by
    cases c : v.scored i with
    | none => rfl
    | some c' => exact absurd him (h.score i c' c).1
  have one (w : Common.Vec 8 Fq) (g : Common.Vec 8 Fq → ℝ≥0∞) : g w = ∑' w', ind (w = w') * g w' := by
    rw [tsum_eq_single w fun t' h => by rw [ind_neg (Ne.symm h), zero_mul], ind_pos rfl, one_mul]
  rw [← tsum_congr fun w => tsum_move (fun j : T.crew p.team => v.loc κ k p.team j)
    (fun j : T.crew p.team => (v.move k ball p.team (.draw i tw) w).loc κ k p.team j) ⟨i, hi⟩
    (fun _ d => T.draw κ k p.team i tw d * ind (image k.1.2 d.2 = w)) (fun u d => (some (tw, d), u.2)) (fun j hj => ?_)
    (fun ψ => ?_) (F w), ENNReal.tsum_comm]
  · refine tsum_congr fun l => ?_
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_comm]
    refine congrArg _ (tsum_congr fun d => ?_)
    simp only [mul_assoc]
    rw [ENNReal.tsum_mul_left, ← one _ fun w => F w _]
  · have ne : (j : T.Member) ≠ i := fun e => hj (Subtype.ext e)
    funext l; simp only [loc, move, update_of_ne ne]
  · rw [loc_sum, loc_sum]
    simp only [move, update_self, hs, ht, him, locLaw, KeyOnly.mean_map', Option.map_some, Option.some.injEq]
    erw [mean_pure]
    simp only [mean, mul_assoc, Option.map_none, ind_pos, one_mul]
theorem opened_slot {i} (hi : i ∈ T.crew p.team) (tw : T.Twist) (d) (l : T.crew p.team → T.Loc) (b : Bool) :
    (v.slot p.team l b).opened k.1.2 i tw d =
      (v.move k ball p.team (.draw i tw) (image k.1.2 d.2)).slot p.team (update l ⟨i, hi⟩ (some (tw, d), (l ⟨i, hi⟩).2)) b :=
  congrArg₂ (fun x y => Slot.mk _ x y b) (extend_update Prod.fst none l hi (some (tw, d), (l ⟨i, hi⟩).2)).symm
    (extend_same Prod.snd none l hi (t := (some (tw, d), (l ⟨i, hi⟩).2)) rfl).symm

theorem step_draw (h : v.Ok k ball p.team p.released) {i tw} (hx : p.Allows n v.toShot (.draw i tw)) (G : (Act.draw i tw).Full × T.Slot → ℝ≥0∞) :
    v.real κ k p.team mk (fun s => mean (T.realStep κ k ball p.team mk (.draw i tw) s) G) =
      v.after k ball p.team (.draw i tw) fun r w => w.real κ k p.team mk fun t => G (r, t) := by
  have hl := h.last_none hx
  have hs := h.unshown hx Bool.false_ne_true
  rw [after_draw, real_unshown hl hs, tsum_congr fun w => real_unshown (v := v.move k ball p.team (.draw i tw) w) hl hs _]
  erw [ENNReal.tsum_mul_left (a := v.values)]
  refine congrArg _ (Eq.trans (tsum_congr fun l => congrArg _ ?_) (open_sum h hx.1 hx.2 tw fun w l =>
    G (v.reply k p.team (.draw i tw) w, (v.move k ball p.team (.draw i tw) w).slot p.team l false)))
  rw [realStep, KeyOnly.mean_map']
  exact tsum_congr fun d => congrArg _ (congrArg G (congrArg₂ _ rfl (opened_slot hx.1 tw d l false)))

theorem step_last (h : v.Ok k ball p.team p.released) {i tw msg shift} (hx : p.Allows n v.toShot (.last i tw msg shift))
    (G : (Act.last i tw msg shift).Full × T.Slot → ℝ≥0∞) :
    v.real κ k p.team mk (fun s => mean (T.realStep κ k ball p.team mk (.last i tw msg shift) s) G) =
      v.after k ball p.team (.last i tw msg shift) fun r w => w.real κ k p.team mk fun t => G (r, t) := by
  have hl := h.last_none hx
  have hs := h.unshown hx Bool.false_ne_true
  let u : ℝ≥0∞ := (Fintype.card (Fin 1024 → Out) : ℝ≥0∞)⁻¹
  let m := fun r => v.move k ball p.team (.last i tw msg shift) r
  have e (r) (g) : (m r).real κ k p.team mk g = ∑' l : T.crew p.team → T.Loc,
      (∏ j : T.crew p.team, (v.move k ball p.team (.draw i tw) r.1).loc κ k p.team j (l j)) * (u * g ((m r).slot p.team l false)) := by
    rw [real_unshown (v := m r) hl hs, ← ENNReal.tsum_mul_left]
    exact tsum_congr fun l => mul_left_comm ..
  have one : v.values = 1 := if_pos hx.2.2
  rw [after_last, real_unshown hl hs, one, one_mul]
  refine Eq.trans ?_ (tsum_congr fun w => tsum_congr fun y => e (w, y) _).symm
  refine ((Eq.trans (tsum_congr fun l => congrArg _ ?_) (open_sum h hx.1 hx.2.1 tw fun w l =>
    ∑' y, u * G (v.reply k p.team (.last i tw msg shift) (w, y), (m (w, y)).slot p.team l false))).trans (tsum_congr fun w => ?_))
  · rw [realStep, mean_bind]
    refine tsum_congr fun d => congrArg _ ?_
    refine (KeyOnly.mean_map' ..).trans (tsum_congr fun y => congrArg₂ _ (unif_apply y) (congrArg G (congrArg₂ _ rfl ?_)))
    exact congrArg (fun z : T.Slot => ({ z with closed := (m (image k.1.2 d.2, y)).closed } : T.Slot))
      (opened_slot (ball := ball) hx.1 tw d l false)
  · rw [ENNReal.tsum_comm]
    exact tsum_congr fun l => ENNReal.tsum_mul_left.symm

theorem scored_slot {i} (hi : i ∈ T.crew p.team) (l : T.crew p.team → T.Loc) (m : ℤ × Bool) (b : Bool) :
    (v.slot p.team (update l ⟨i, hi⟩ ((l ⟨i, hi⟩).1, some m)) b).drawn = (v.slot p.team l false).drawn ∧
    (v.slot p.team (update l ⟨i, hi⟩ ((l ⟨i, hi⟩).1, some m)) b).scores = update (v.slot p.team l false).scores i (some m) :=
  ⟨extend_same Prod.fst none l hi rfl, extend_update Prod.snd none l hi _⟩
theorem sum_scores (l : T.crew p.team → T.Loc) (b : Bool) :
    ∑ j ∈ T.crew p.team, ((v.slot p.team l b).scores j).elim 0 (·.1) = ∑ j, (l j).2.elim 0 (·.1) := by
  rw [← sum_coe_sort]
  exact sum_congr rfl fun j _ => by simp only [slot, dif_pos j.2]
theorem score_sum (h : v.Ok k ball p.team p.released) {i c} (hx : p.Allows n v.toShot (.score i c)) (F : (T.crew p.team → T.Loc) → ℝ≥0∞) :
    ∑' l : T.crew p.team → T.Loc, (∏ j : T.crew p.team, v.loc κ k p.team j (l j)) *
      ∑' m, (l ⟨i, h.crew i hx.1⟩).1.elim 0 (fun d => T.score κ k p.team i d.2.1 c m) *
        F (update l ⟨i, h.crew i hx.1⟩ ((l ⟨i, h.crew i hx.1⟩).1, some m)) =
    ∑' l : T.crew p.team → T.Loc, (∏ j : T.crew p.team, (v.move k ball p.team (.score i c) none).loc κ k p.team j (l j)) * F l := by
  obtain ⟨tw, ht⟩ := Option.ne_none_iff_exists'.1 (mt (h.twist i).1 hx.1)
  refine tsum_move (fun j : T.crew p.team => v.loc κ k p.team j) (fun j : T.crew p.team => (v.move k ball p.team (.score i c) none).loc κ k p.team j)
    ⟨i, h.crew i hx.1⟩ (fun u m => u.1.elim 0 fun d => T.score κ k p.team i d.2.1 c m) (fun u m => (u.1, some m))
    (fun j hj => ?_) (fun ψ => ?_) F
  · have ne : (j : T.Member) ≠ i := fun e => hj (Subtype.ext e)
    funext l; simp only [loc, move, update_of_ne ne]
  · rw [loc_sum, loc_sum]
    simp only [move, update_self, hx.2.1, ht, locLaw, KeyOnly.mean_map', mean_bind, mean_mul, Option.map_some, Option.elim]
    rfl

theorem step_score (h : v.Ok k ball p.team p.released) {i c} (hx : p.Allows n v.toShot (.score i c)) (G : (Act.score i c).Full × T.Slot → ℝ≥0∞) :
    v.real κ k p.team mk (fun s => mean (T.realStep κ k ball p.team mk (.score i c) s) G) =
      v.after k ball p.team (.score i c) fun r w => w.real κ k p.team mk fun t => G (r, t) := by
  have hl := h.last_none hx
  have hs := h.unshown hx Bool.false_ne_true
  have hi := h.crew i hx.1
  let m := fun o => v.move k ball p.team (.score i c) o
  let F : (T.crew p.team → T.Loc) → ℝ≥0∞ := fun l => if T.Others p.team i (v.scored · ≠ none) then
      mean (T.coin p.team) fun E => G (v.reply k p.team (.score i c) (some (E.1 + ∑ j, (l j).2.elim 0 (·.1))),
        (m (some (E.1 + ∑ j, (l j).2.elim 0 (·.1)))).slot p.team l E.2)
    else G (v.reply k p.team (.score i c) none, (m none).slot p.team l false)
  have key : v.real κ k p.team mk (fun s => mean (T.realStep κ k ball p.team mk (.score i c) s) G) = v.values *
      ∑' l : T.crew p.team → T.Loc, (∏ j : T.crew p.team, (m none).loc κ k p.team j (l j)) * F l := by
    rw [real_unshown hl hs, ← score_sum h hx]
    refine congrArg _ (tsum_congr fun l => ?_)
    have dr : (v.slot p.team l false).drawn i = (l ⟨i, hi⟩).1 := dif_pos hi
    cases e : (l ⟨i, hi⟩).1 with
    | none =>
      rw [prod_eq_zero (mem_univ ⟨i, hi⟩) (by rw [loc, e, ind_neg (fun a => hx.1 a.symm), mul_zero]), zero_mul, zero_mul]
    | some d =>
      refine congrArg _ ?_
      rw [realStep, dr, e]
      dsimp only
      rw [mean_bind]
      refine tsum_congr fun n => congrArg₂ _ rfl ?_
      have s := scored_slot (v := v) hi l n
      rw [e] at s
      by_cases o : T.Others p.team i (v.scored · ≠ none)
      · refine (congrArg (mean · G) (if_pos o)).trans ((KeyOnly.mean_map' ..).trans ?_)
        simp only [F, if_pos o]
        refine mean_congr _ fun E _ => ?_
        rw [← sum_scores _ E.2, (s E.2).2]
        refine congrArg G (congrArg₂ _ rfl ?_)
        exact congrArg₂ (fun a b => Slot.mk _ a b E.2) (s E.2).1.symm (s E.2).2.symm
      · refine (congrArg (mean · G) (if_neg o)).trans ((mean_pure ..).trans ?_)
        simp only [F, if_neg o]
        refine congrArg G (congrArg₂ _ rfl ?_)
        exact congrArg₂ (fun a b => Slot.mk _ a b false) (s false).1.symm (s false).2.symm
  rw [key]
  by_cases o : T.Others p.team i (v.scored · ≠ none)
  · rw [after_score_last c _ o, tsum_congr fun s => real_open (v := m (some s)) hl _]
    erw [ENNReal.tsum_mul_left (a := v.values)]
    refine congrArg _ ?_
    refine Eq.trans (tsum_congr fun l => ?_) (ENNReal.tsum_comm (f := fun (l : T.crew p.team → T.Loc) (s : ℤ) =>
      (∏ j : T.crew p.team, (m none).loc κ k p.team j (l j)) *
        ∑' b, (m (some s)).coin p.team l b * G (v.reply k p.team (.score i c) (some s), (m (some s)).slot p.team l b)))
    rw [ENNReal.tsum_mul_left]
    refine congrArg _ ?_
    simp only [F, if_pos o]
    rw [mean, ENNReal.tsum_prod', ← (Equiv.subRight (∑ j, (l j).2.elim 0 (·.1))).tsum_eq]
    refine tsum_congr fun s => tsum_congr fun b => ?_
    exact congrArg (fun z => (T.coin p.team) (s - _, b) * G (v.reply k p.team (.score i c) (some z), (m (some z)).slot p.team l b)) (sub_add_cancel s _)
  · rw [after_score_other c _ o, real_unshown (v := m none) hl hs]
    simp only [F, if_neg o]
    rfl

theorem step_release (h : v.Ok k ball p.team p.released) {π} (hx : p.Allows n v.toShot (.release π)) (G : (Act.release π).Full × T.Slot → ℝ≥0∞) :
    v.real κ k p.team mk (fun s => mean (T.realStep κ k ball p.team mk (.release π) s) G) =
      v.after k ball p.team (.release π) fun r w => w.real κ k p.team mk fun t => G (r, t) := by
  have hl := h.last_none hx
  have e (x) (g) : (v.move k ball p.team (.release π) x).real κ k p.team mk g = v.real κ k p.team mk fun s => ind (s.aside p.team mk = x) * g s := by
    rw [real_open hl, real]
    refine congrArg₂ _ rfl (tsum_congr fun l => congrArg₂ _ rfl (tsum_congr fun b => ?_))
    rw [mul_assoc]
    exact congrArg₂ _ rfl (congrArg₂ _ (ind_congr ⟨fun a => a x rfl, fun a _ c => a.trans (Option.some.inj c)⟩) rfl)
  rw [after_release, tsum_congr fun x => e x _, ← (v.real_sums κ k p.team mk).tsum]
  refine (v.real_sums κ k p.team mk).congr fun s hs => ?_
  rw [tsum_eq_single (s.aside p.team mk) fun x hx => by rw [ind_neg (Ne.symm hx), zero_mul], ind_pos rfl, one_mul, realStep]
  erw [mean_pure]
  refine congrArg G (congrArg₂ _ ?_ rfl)
  rw [reply, chal, ← congrArg Shot.closed hs, sum_congr rfl fun j hj => (show (s.aside p.team mk).1 j = _ from if_pos hj)]

theorem real_step (h : v.Ok k ball p.team p.released) {x : T.Act} (hx : p.Allows n v.toShot x) (G : x.Full × T.Slot → ℝ≥0∞) :
    v.real κ k p.team mk (fun s => mean (T.realStep κ k ball p.team mk x s) G) =
      v.after k ball p.team x fun r w => w.real κ k p.team mk fun t => G (r, t) := by
  cases x with
  | draw => exact step_draw h hx G
  | last => exact step_last h hx G
  | score => exact step_score h hx G
  | release => exact step_release h hx G
end Glaze.Game.Joined.Test.View
