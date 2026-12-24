import Ml87.Pingo.Proof.Core.Weights
-- A copy of `Ml87.Glaze.JointTest.Proof.RealStep` with the bits of a cell free.
/-! # A call of the game moves its weights from one view to the next -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Ml87.Pingo.Test.View
open _root_.JointTest hiding Test Rules cells summed Forges ForgerCalls CellsUniform
open Common Common.KeyOnly Common.Ladder.Inter Function Classical Ml87.Pingo.Proof
open _root_.JointTest.Proof hiding high_injective high_rare pick_fit pick_none pick_first inside_cells inside_low fixed_picking picked_some picked_none cellsUniform card_cell cells_uniform cell_high
open Finset hiding image
open scoped ENNReal

/-- A step on one coordinate moves that coordinate's weight. -/
theorem tsum_move {ι σ β : Type} [Fintype ι] [d : DecidableEq ι] (μ μ' : ι → σ → ℝ≥0∞) (i : ι) (w : σ → β → ℝ≥0∞) (f : σ → β → σ)
    (same : ∀ j ≠ i, μ' j = μ j) (here : ∀ ψ : σ → ℝ≥0∞, ∑' t, μ' i t * ψ t = ∑' u, μ i u * ∑' b, w u b * ψ (f u b))
    (Φ : (ι → σ) → ℝ≥0∞) :
    ∑' l : ι → σ, (∏ j, μ j (l j)) * ∑' b, w (l i) b * Φ (update l i (f (l i) b)) = ∑' l : ι → σ, (∏ j, μ' j (l j)) * Φ l := by
  obtain rfl : d = fun a b => propDecidable (a = b) := Subsingleton.elim _ _
  have one (g : σ → ℝ≥0∞) (t : σ) : ∑' t', ind (t = t') * g t' = g t := by
    rw [tsum_eq_single t fun t' h => by rw [ind_neg (Ne.symm h), zero_mul], ind_pos rfl, one_mul]
  have key := tsum_update (σ := fun _ => σ) μ i (fun u t => ∑' b, w u b * ind (f u b = t)) Φ
  have e : update μ i (fun t => ∑' u, μ i u * ∑' b, w u b * ind (f u b = t)) = μ' := by
    funext j
    by_cases c : j = i
    · subst c
      rw [update_self]; funext t
      rw [← here fun s => ind (s = t), tsum_eq_single t fun t' h => by rw [ind_neg h, mul_zero], ind_pos rfl, mul_one]
    · rw [update_of_ne c, same j c]
  rw [e] at key
  rw [← key]
  refine tsum_congr fun l => congrArg _ ?_
  simp only [← ENNReal.tsum_mul_right]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun b => ?_
  simp only [mul_assoc, ENNReal.tsum_mul_left, one fun t => Φ (update l i t)]
theorem extend_update {M σ β : Type} {S : Finset M} [DecidableEq S] (φ : σ → β) (b : β) (l : S → σ) {i : M} (hi : i ∈ S) (t : σ) :
    (fun j => if h : j ∈ S then φ (update l ⟨i, hi⟩ t ⟨j, h⟩) else b) =
      update (fun j => if h : j ∈ S then φ (l ⟨j, h⟩) else b) i (φ t) := by
  funext j
  by_cases c : j = i
  · subst c; rw [update_self, dif_pos hi, update_self]
  · rw [update_of_ne c]
    split_ifs with h
    · rw [update_of_ne fun e => c (congrArg Subtype.val e)]
    · rfl
theorem extend_same {M σ β : Type} {S : Finset M} [DecidableEq S] (φ : σ → β) (b : β) (l : S → σ) {i : M} (hi : i ∈ S) {t : σ}
    (e : φ t = φ (l ⟨i, hi⟩)) : (fun j => if h : j ∈ S then φ (update l ⟨i, hi⟩ t ⟨j, h⟩) else b) =
      fun j => if h : j ∈ S then φ (l ⟨j, h⟩) else b := by
  rw [extend_update, e, update_eq_self_iff, dif_pos hi]

variable {T : Test} [T.Sized] {κ : T.Known} {k : Key} {ball : Dig → Out} {v : T.View}
theorem real_open (hl : v.last = none) (g : T.Slot → ℝ≥0∞) : v.real κ k g = v.tossMass * v.values *
    ∑' l : T.crew v.team → T.Loc, (∏ i : T.crew v.team, v.loc κ k i (l i)) * ∑' b, v.coin l b * g (v.slot l b) := by
  simp only [real, hl, reduceCtorEq, false_imp_iff, implies_true, ind_pos, mul_one]
theorem real_unshown (hl : v.last = none) (hs : v.shown = none) (g : T.Slot → ℝ≥0∞) : v.real κ k g = v.tossMass * v.values *
    ∑' l : T.crew v.team → T.Loc, (∏ i : T.crew v.team, v.loc κ k i (l i)) * g (v.slot l false) := by
  rw [real_open hl]
  refine congrArg _ (tsum_congr fun l => congrArg _ ?_)
  simp [coin, hs, tsum_bool, ind]
theorem loc_sum (i : T.Member) (ψ : T.Loc → ℝ≥0∞) : ∑' l, v.loc κ k i l * ψ l =
    mean (T.locLaw κ k v.team i (v.twists i) (v.scored i)) fun l => ind (l.1.map (image k.1.2 ·.2.2) = v.images i) * ψ l := by
  simp only [loc, mean, mul_assoc]

theorem real_new (A : T.Team) (g : T.Slot → ℝ≥0∞) : real κ k ({ team := A } : T.View) g = g { team := A } := by
  rw [real_unshown rfl rfl]
  have e (i : T.Member) : loc κ k ({ team := A } : T.View) i = point (none, none) := by
    funext l
    by_cases c : l = (none, none)
    · subst c; simp [loc, locLaw, point, ind, show ∀ a : T.Loc, (pure a : PMF _) = PMF.pure a from fun _ => rfl]
    · simp [loc, locLaw, point, c, show ∀ a : T.Loc, (pure a : PMF _) = PMF.pure a from fun _ => rfl]
  simp only [e]
  rw [tsum_congr fun l => congrArg (· * _) (prod_point (σ := fun _ => T.Loc) (fun _ => (none, none)) l), tsum_point]
  simp [tossMass, values, slot]

theorem step_toss (h : v.Ok k ball) {e} (hx : v.Allows (.toss e)) (G : (Act.toss e).Full × T.Slot → ℝ≥0∞) :
    v.real κ k (fun s => mean (T.realStep κ k ball (.toss e) s) G) =
      v.after k ball (.toss e) fun r w => w.real κ k fun t => G (r, t) := by
  have hl := h.last_none hx
  rw [after_toss, (v.real_weighs κ k).congr (g' := fun s => ∑' ω, T.toss v.team ω *
    G (v.reply k (.toss e) ω, { s with tossed := some (e, ω) })) fun s hs => by
      rw [realStep, KeyOnly.mean_map', ← congrArg Seen.team hs]; rfl, (v.real_weighs κ k).tsum]
  refine tsum_congr fun ω => ?_
  rw [(v.real_weighs κ k).mul, real_open hl, real_open (v := v.move k ball (.toss e) ω) hl, ← mul_assoc, ← mul_assoc]
  have : v.tossMass = 1 := by rw [tossMass, hx.1]; rfl
  rw [this, mul_one]; rfl

theorem open_sum (h : v.Ok k ball) {i} (hi : i ∈ T.crew v.team) (him : v.images i = none) (tw : T.Twist)
    (F : Common.Vec 8 Fq → (T.crew v.team → T.Loc) → ℝ≥0∞) :
    ∑' l : T.crew v.team → T.Loc, (∏ j : T.crew v.team, v.loc κ k j (l j)) * ∑' d, T.draw κ k v.team i tw d *
      F (image k.1.2 d.2) (update l ⟨i, hi⟩ (some (tw, d), (l ⟨i, hi⟩).2)) =
    ∑' w, ∑' l : T.crew v.team → T.Loc, (∏ j : T.crew v.team, (v.move k ball (.draw i tw) w).loc κ k j (l j)) * F w l := by
  have ht : v.twists i = none := (h.twist i).2 him
  have hs : v.scored i = none := by
    cases c : v.scored i with
    | none => rfl
    | some c' => exact absurd him (h.score i c' c).1
  have one (w : Common.Vec 8 Fq) (g : Common.Vec 8 Fq → ℝ≥0∞) : g w = ∑' w', ind (w = w') * g w' := by
    rw [tsum_eq_single w fun t' h => by rw [ind_neg (Ne.symm h), zero_mul], ind_pos rfl, one_mul]
  rw [← tsum_congr fun w => tsum_move (fun j : T.crew v.team => v.loc κ k j)
    (fun j : T.crew v.team => (v.move k ball (.draw i tw) w).loc κ k j) ⟨i, hi⟩
    (fun _ d => T.draw κ k v.team i tw d * ind (image k.1.2 d.2 = w)) (fun u d => (some (tw, d), u.2)) (fun j hj => ?_)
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
theorem opened_slot {i} (hi : i ∈ T.crew v.team) (tw : T.Twist) (d) (l : T.crew v.team → T.Loc) (b : Bool) :
    (v.slot l b).opened k.1.2 i tw d =
      (v.move k ball (.draw i tw) (image k.1.2 d.2)).slot (update l ⟨i, hi⟩ (some (tw, d), (l ⟨i, hi⟩).2)) b :=
  congrArg₂ (fun x y => Slot.mk _ x y b) (extend_update Prod.fst none l hi (some (tw, d), (l ⟨i, hi⟩).2)).symm
    (extend_same Prod.snd none l hi (t := (some (tw, d), (l ⟨i, hi⟩).2)) rfl).symm

theorem step_draw (h : v.Ok k ball) {i tw} (hx : v.Allows (.draw i tw)) (G : (Act.draw i tw).Full × T.Slot → ℝ≥0∞) :
    v.real κ k (fun s => mean (T.realStep κ k ball (.draw i tw) s) G) =
      v.after k ball (.draw i tw) fun r w => w.real κ k fun t => G (r, t) := by
  have hl := h.last_none hx
  have hs := h.draw_shown hx
  rw [after_draw, real_unshown hl hs, tsum_congr fun w => real_unshown (v := v.move k ball (.draw i tw) w) hl hs _]
  erw [ENNReal.tsum_mul_left (a := v.tossMass * v.values)]
  refine congrArg _ (Eq.trans (tsum_congr fun l => congrArg _ ?_) (open_sum h hx.1 hx.2 tw fun w l =>
    G (v.reply k (.draw i tw) w, (v.move k ball (.draw i tw) w).slot l false)))
  rw [realStep, KeyOnly.mean_map']
  exact tsum_congr fun d => congrArg _ (congrArg G (congrArg₂ _ rfl (opened_slot hx.1 tw d l false)))

theorem step_last (h : v.Ok k ball) {i tw msg shift} (hx : v.Allows (.last i tw msg shift))
    (G : (Act.last i tw msg shift).Full × T.Slot → ℝ≥0∞) :
    v.real κ k (fun s => mean (T.realStep κ k ball (.last i tw msg shift) s) G) =
      v.after k ball (.last i tw msg shift) fun r w => w.real κ k fun t => G (r, t) := by
  have hl := h.last_none hx
  have hs := h.last_shown hx
  let u : ℝ≥0∞ := (Fintype.card (Fin 64 → Out) : ℝ≥0∞)⁻¹
  let m := fun r => v.move k ball (.last i tw msg shift) r
  have e (r) (g) : (m r).real κ k g = v.tossMass * ∑' l : T.crew v.team → T.Loc,
      (∏ j : T.crew v.team, (v.move k ball (.draw i tw) r.1).loc κ k j (l j)) * (u * g ((m r).slot l false)) := by
    rw [real_unshown (v := m r) hl hs, mul_assoc, ← ENNReal.tsum_mul_left]
    exact congrArg₂ _ rfl (tsum_congr fun l => mul_left_comm ..)
  have one : v.values = 1 := if_pos hx.2.2.2
  rw [after_last, real_unshown hl hs, one, mul_one]
  refine Eq.trans ?_ (tsum_congr fun w => tsum_congr fun y => e (w, y) _).symm
  simp only [ENNReal.tsum_mul_left (a := v.tossMass)]
  refine congrArg _ ((Eq.trans (tsum_congr fun l => congrArg _ ?_) (open_sum h hx.1 hx.2.1 tw fun w l =>
    ∑' y, u * G (v.reply k (.last i tw msg shift) (w, y), (m (w, y)).slot l false))).trans (tsum_congr fun w => ?_))
  · rw [realStep, mean_bind]
    refine tsum_congr fun d => congrArg _ ?_
    refine (KeyOnly.mean_map' ..).trans (tsum_congr fun y => congrArg₂ _ (unif_apply y) (congrArg G (congrArg₂ _ rfl ?_)))
    exact congrArg (fun z : T.Slot => ({ z with closed := (m (image k.1.2 d.2, y)).closed } : T.Slot))
      (opened_slot (ball := ball) hx.1 tw d l false)
  · rw [ENNReal.tsum_comm]
    exact tsum_congr fun l => ENNReal.tsum_mul_left.symm

theorem scored_slot {i} (hi : i ∈ T.crew v.team) (l : T.crew v.team → T.Loc) (m : ℤ × Bool) (b : Bool) :
    (v.slot (update l ⟨i, hi⟩ ((l ⟨i, hi⟩).1, some m)) b).drawn = (v.slot l false).drawn ∧
    (v.slot (update l ⟨i, hi⟩ ((l ⟨i, hi⟩).1, some m)) b).scores = update (v.slot l false).scores i (some m) :=
  ⟨extend_same Prod.fst none l hi rfl, extend_update Prod.snd none l hi _⟩
theorem sum_scores (l : T.crew v.team → T.Loc) (b : Bool) :
    ∑ j ∈ T.crew v.team, ((v.slot l b).scores j).elim 0 (·.1) = ∑ j, (l j).2.elim 0 (·.1) := by
  rw [← sum_coe_sort]
  exact sum_congr rfl fun j _ => by simp only [slot, dif_pos j.2]
theorem score_sum (h : v.Ok k ball) {i c} (hx : v.Allows (.score i c)) (F : (T.crew v.team → T.Loc) → ℝ≥0∞) :
    ∑' l : T.crew v.team → T.Loc, (∏ j : T.crew v.team, v.loc κ k j (l j)) *
      ∑' m, (l ⟨i, h.crew i hx.1⟩).1.elim 0 (fun d => T.score κ k v.team i d.2.1 c m) *
        F (update l ⟨i, h.crew i hx.1⟩ ((l ⟨i, h.crew i hx.1⟩).1, some m)) =
    ∑' l : T.crew v.team → T.Loc, (∏ j : T.crew v.team, (v.move k ball (.score i c) none).loc κ k j (l j)) * F l := by
  obtain ⟨tw, ht⟩ := Option.ne_none_iff_exists'.1 (mt (h.twist i).1 hx.1)
  refine tsum_move (fun j : T.crew v.team => v.loc κ k j) (fun j : T.crew v.team => (v.move k ball (.score i c) none).loc κ k j)
    ⟨i, h.crew i hx.1⟩ (fun u m => u.1.elim 0 fun d => T.score κ k v.team i d.2.1 c m) (fun u m => (u.1, some m))
    (fun j hj => ?_) (fun ψ => ?_) F
  · have ne : (j : T.Member) ≠ i := fun e => hj (Subtype.ext e)
    funext l; simp only [loc, move, update_of_ne ne]
  · rw [loc_sum, loc_sum]
    simp only [move, update_self, hx.2.1, ht, locLaw, KeyOnly.mean_map', mean_bind, mean_mul, Option.map_some, Option.elim]
    rfl

theorem step_score (h : v.Ok k ball) {i c} (hx : v.Allows (.score i c)) (G : (Act.score i c).Full × T.Slot → ℝ≥0∞) :
    v.real κ k (fun s => mean (T.realStep κ k ball (.score i c) s) G) =
      v.after k ball (.score i c) fun r w => w.real κ k fun t => G (r, t) := by
  have hl := h.last_none hx
  have hs := h.score_shown hx
  have hi := h.crew i hx.1
  let m := fun o => v.move k ball (.score i c) o
  let F : (T.crew v.team → T.Loc) → ℝ≥0∞ := fun l => if v.Others i (v.scored · ≠ none) then
      mean (T.coin v.team) fun E => G (v.reply k (.score i c) (some (E.1 + ∑ j, (l j).2.elim 0 (·.1))),
        (m (some (E.1 + ∑ j, (l j).2.elim 0 (·.1)))).slot l E.2)
    else G (v.reply k (.score i c) none, (m none).slot l false)
  have key : v.real κ k (fun s => mean (T.realStep κ k ball (.score i c) s) G) = v.tossMass * v.values *
      ∑' l : T.crew v.team → T.Loc, (∏ j : T.crew v.team, (m none).loc κ k j (l j)) * F l := by
    rw [real_unshown hl hs, ← score_sum h hx]
    refine congrArg _ (tsum_congr fun l => ?_)
    have dr : (v.slot l false).drawn i = (l ⟨i, hi⟩).1 := dif_pos hi
    cases e : (l ⟨i, hi⟩).1 with
    | none =>
      rw [prod_eq_zero (mem_univ ⟨i, hi⟩) (by rw [loc, e, ind_neg (fun a => hx.1 a.symm), mul_zero]), zero_mul, zero_mul]
    | some d =>
      refine congrArg _ ?_
      rw [realStep, dr, e]
      dsimp only
      rw [mean_bind]
      refine tsum_congr fun n => congrArg₂ _ rfl ?_
      have s := scored_slot hi l n
      rw [e] at s
      by_cases o : v.Others i (v.scored · ≠ none)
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
  by_cases o : v.Others i (v.scored · ≠ none)
  · rw [after_score_last c _ o, tsum_congr fun s => real_open (v := m (some s)) hl _]
    erw [ENNReal.tsum_mul_left (a := v.tossMass * v.values)]
    refine congrArg _ ?_
    refine Eq.trans (tsum_congr fun l => ?_) (ENNReal.tsum_comm (f := fun (l : T.crew v.team → T.Loc) (s : ℤ) =>
      (∏ j : T.crew v.team, (m none).loc κ k j (l j)) *
        ∑' b, (m (some s)).coin l b * G (v.reply k (.score i c) (some s), (m (some s)).slot l b)))
    rw [ENNReal.tsum_mul_left]
    refine congrArg _ ?_
    simp only [F, if_pos o]
    rw [mean, ENNReal.tsum_prod', ← (Equiv.subRight (∑ j, (l j).2.elim 0 (·.1))).tsum_eq]
    refine tsum_congr fun s => tsum_congr fun b => ?_
    exact congrArg (fun z => (T.coin v.team) (s - _, b) * G (v.reply k (.score i c) (some z), (m (some z)).slot l b)) (sub_add_cancel s _)
  · rw [after_score_other c _ o, real_unshown (v := m none) hl hs]
    simp only [F, if_neg o]
    rfl

theorem step_release (h : v.Ok k ball) {π} (hx : v.Allows (.release π)) (G : (Act.release π).Full × T.Slot → ℝ≥0∞) :
    v.real κ k (fun s => mean (T.realStep κ k ball (.release π) s) G) =
      v.after k ball (.release π) fun r w => w.real κ k fun t => G (r, t) := by
  have hl := h.last_none hx
  have e (x) (g) : (v.move k ball (.release π) x).real κ k g =
      v.real κ k fun s => ind (s.extra = x) * g { s with released := True } := by
    rw [real_open hl, real]
    refine congrArg₂ _ rfl (tsum_congr fun l => congrArg₂ _ rfl (tsum_congr fun b => ?_))
    rw [mul_assoc]
    exact congrArg₂ _ rfl (congrArg₂ _ (ind_congr ⟨fun a => a x rfl, fun a _ c => a.trans (Option.some.inj c)⟩) rfl)
  rw [after_release, tsum_congr fun x => e x _, ← (v.real_weighs κ k).tsum]
  refine (v.real_weighs κ k).congr fun s hs => ?_
  rw [tsum_eq_single s.extra fun x hx => by rw [ind_neg (Ne.symm hx), zero_mul], ind_pos rfl, one_mul, realStep]
  erw [mean_pure]
  refine congrArg G (congrArg₂ _ ?_ rfl)
  rw [reply, ← congrArg Seen.team hs, ← congrArg Seen.closed hs, sum_congr rfl fun j hj => (show s.extra.1 j = _ from if_pos hj)]
  rfl

theorem real_step (h : v.Ok k ball) {x : T.Act} (hx : v.Allows x) (G : x.Full × T.Slot → ℝ≥0∞) :
    v.real κ k (fun s => mean (T.realStep κ k ball x s) G) = v.after k ball x fun r w => w.real κ k fun t => G (r, t) := by
  cases x with
  | start => exact hx.elim
  | toss => exact step_toss h hx G
  | draw => exact step_draw h hx G
  | last => exact step_last h hx G
  | score => exact step_score h hx G
  | release => exact step_release h hx G
end Ml87.Pingo.Test.View
