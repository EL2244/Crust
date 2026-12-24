import Pingo.Robust.Proof.Attempts.Hosts
/-! # The calls of the base move the weights of the game and of the middle host -/
noncomputable section
namespace Pingo.Robust.Proof
open Common Common.KeyOnly Common.Ladder Common.Ladder.Inter Function Classical JointTest JointTest.Test JointTest.Proof Units
open Finset hiding image
open scoped ENNReal
open JointTest.Test.View
variable {T : Test} (a : Turn T) (κ : T.Known) (k : Key) (ball : Seed → Out) (v : T.View)

def replyT : (x : T.Act) → x.Sample → x.Full
  | .last i _ msg shift, r => ((some r.1, T.writes k.pub msg (opened a v.team i shift r.1) r.2), 0, False)
  | .release _, e => ((some (∑ j ∈ T.crew v.team, turned (a v.team j) (e.1 j) + shifted ((v.closed.bind (·.1)).getD 0) k.2), []), e)
  | x, s => v.reply k x s
def moveT : (x : T.Act) → x.Sample → T.View
  | .last i tw _ shift, r =>
    let p := T.picked ball k.pub (opened a v.team i shift r.1) r.2
    { v with images := update v.images i (some r.1), twists := update v.twists i (some tw),
             closed := some (p.map (·.2), v.Others i (v.images · ≠ none)), plan := some (T.replan k ball p r.2) }
  | x, s => v.move k ball x s
def afterT (x : T.Act) (F : x.Full → T.View → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' s : x.Sample, if v.Legal x s then F (replyT a k v x s) (moveT a k ball v x s) else 0
/-- The distribution of the nonces in the middle host, their mass once released, and the weighted sum over its states. -/
def cosetsT : PMF (T.crew v.team → Pair) := onCosets T κ k v.team (fun i => back (a v.team i) v.chal) fun i => (v.images i).getD 0
def noncesT : ℝ≥0∞ := v.last.elim 1 fun e => ind (¬ e.2 ∧ ∀ j ∉ T.crew v.team, e.1 j = 0) * cosetsT a κ k v fun i => e.1 i
def midT (g : T.Plan → ℝ≥0∞) : ℝ≥0∞ := v.flat * v.values * noncesT a κ k v * v.ahead fun b => g { v.toSeen with ahead := b }
/-- What holds of each view that calls can reach. -/
structure Fine : Prop where
  ok : ({ v with last := none } : T.View).Ok k ball
  last : v.last ≠ none → v.released ∧ ∃ e ω c s, v.tossed = some (e, ω) ∧ v.closed = some (some c, True) ∧
    (∀ i ∈ T.crew v.team, v.scored i = some (back (a v.team i) c)) ∧ v.shown = some s

variable {a κ k ball v}
theorem mid_eq (hl : v.last = none) : midT a κ k v = v.mid κ k := funext fun g => by
  rw [midT, mid, nonces_none hl, noncesT, hl]; rfl
theorem midT_weighs : Weighs (·.toSeen) v.toSeen (midT a κ k v) := by
  obtain ⟨H, w, f, e, h⟩ := ({ v with last := none } : T.View).mid_weighs κ k
  refine ⟨H, fun b => noncesT a κ k v * w b, f, e, fun g => ?_⟩
  simp only [mul_assoc, ENNReal.tsum_mul_left, ← h]
  rw [mid, nonces_none rfl, mul_one, midT, mul_right_comm, mul_comm]; rfl
theorem Fine.base (h : Fine a k ball v) (hl : v.last = none) : v.Ok k ball := by
  have := h.ok; rwa [← hl] at this
theorem Fine.of_ok (h : v.Ok k ball) (hl : v.last = none) : Fine a k ball v := ⟨by rw [← hl]; exact h, fun c => absurd hl c⟩
/-- After a release no call is allowed. -/
theorem Fine.last_none (h : Fine a k ball v) {x : T.Act} (hx : Lets a v.toSeen x) : v.last = none := by
  by_contra c
  obtain ⟨r, e, ω, c, s, h1, h2, h3, h4⟩ := h.last c
  have hs : v.shown ≠ none := by simp [h4]
  cases x with
  | start => exact hx
  | toss => simpa [h1] using hx.1
  | draw => exact hs (h.ok.draw_shown hx.1)
  | last => exact hs (h.ok.last_shown hx.1)
  | score => exact hs (h.ok.score_shown hx)
  | release => exact hx.1 r
theorem move_last (i tw msg shift) (r) : moveT a k ball v (.last i tw msg shift) r =
    v.move k ball (.last i tw msg (opened a v.team i shift r.1 - cells r.1)) r := by
  simp only [moveT, move, add_sub_cancel]
theorem Fine.move (h : Fine a k ball v) {x : T.Act} (hx : Lets a v.toSeen x) (s : x.Sample) (hs : v.Legal x s) :
    Fine a k ball (moveT a k ball v x s) := by
  have l := h.last_none hx
  have o := h.base l
  cases x with
  | release π =>
    obtain ⟨-, e, ω, c, s', h1, h2, h3, h4, -⟩ := hx
    exact ⟨{ h.ok with last := fun c => absurd rfl c }, fun _ => ⟨trivial, e, ω, c, s', h1, h2, h3, h4⟩⟩
  | last i tw msg shift => 
    have hx' : v.Allows (.last i tw msg (opened a v.team i shift s.1 - cells s.1)) := ⟨hx.1.1, hx.1.2.1, hx.1.2.2.1, hx.1.2.2.2⟩
    rw [move_last]; exact .of_ok (o.move hx' s trivial) l
  | start => exact hx.elim
  | draw => exact .of_ok (o.move hx.1 s hs) l
  | toss | score => exact .of_ok (o.move (hx.base (by simp [Act.isRelease])) s hs) l
theorem replyT_injective (x : T.Act) : Injective (replyT a k v x) := by
  intro s s' e
  cases x with
  | release => exact congrArg (·.2) e
  | last i t msg shift =>
    refine Prod.ext (Option.some.inj (congrArg (·.1.1) e)) (funext fun j => ?_)
    have := congrArg (·.1.2) e
    simp only [replyT, Test.writes, List.cons.injEq, Prod.mk.injEq, List.ofFn_inj, true_and, and_true] at this
    exact congrArg Prod.snd (congrFun this j)
  | _ => exact reply_injective (k := k) (v := v) _ e
theorem afterT_last (i tw msg shift) (F) : afterT a k ball v (.last i tw msg shift) F =
    ∑' w, ∑' y, F (replyT a k v (.last i tw msg shift) (w, y)) (moveT a k ball v (.last i tw msg shift) (w, y)) :=
  (tsum_congr fun _ => if_pos trivial).trans ENNReal.tsum_prod'
theorem afterT_release (π) (F) : afterT a k ball v (.release π) F =
    ∑' e : (T.Member → Pair) × Prop, F (replyT a k v (.release π) e) (v.move k ball (.release π) e) := tsum_congr fun _ => if_pos trivial
theorem afterT_mono {x : T.Act} {F G : x.Full → T.View → ℝ≥0∞}
    (h : ∀ s, v.Legal x s → F (replyT a k v x s) (moveT a k ball v x s) ≤ G (replyT a k v x s) (moveT a k ball v x s)) :
    afterT a k ball v x F ≤ afterT a k ball v x G :=
  ENNReal.tsum_le_tsum fun s => by split_ifs with l; exacts [h s l, le_rfl]
theorem afterT_mul (x : T.Act) (c : ℝ≥0∞) (F : x.Full → T.View → ℝ≥0∞) :
    afterT a k ball v x (fun r w => c * F r w) = c * afterT a k ball v x F := by
  simp only [afterT, ← ENNReal.tsum_mul_left, mul_ite, mul_zero]

/-! ## The game -/
theorem real_last (h : v.Ok k ball) {i tw msg shift} (hx : v.Allows (.last i tw msg shift))
    (G : (Act.last i tw msg shift).Full × T.Slot → ℝ≥0∞) :
    v.real κ k (fun s => mean (stepR a κ k ball (.last i tw msg shift) s) G) =
      afterT a k ball v (.last i tw msg shift) fun r w => w.real κ k fun t => G (r, t) := by
  have hl := h.last_none hx
  have hs := h.last_shown hx
  let u : ℝ≥0∞ := (Fintype.card (Fin 64 → Out) : ℝ≥0∞)⁻¹
  let m := fun r => moveT a k ball v (.last i tw msg shift) r
  have e (r) (g) : (m r).real κ k g = v.tossMass * ∑' l : T.crew v.team → T.Loc,
      (∏ j : T.crew v.team, (v.move k ball (.draw i tw) r.1).loc κ k j (l j)) * (u * g ((m r).slot l false)) := by
    rw [real_unshown (v := m r) hl hs, mul_assoc, ← ENNReal.tsum_mul_left]
    exact congrArg₂ _ rfl (tsum_congr fun l => mul_left_comm ..)
  have one : v.values = 1 := if_pos hx.2.2.2
  rw [afterT_last, real_unshown hl hs, one, mul_one]
  refine Eq.trans ?_ (tsum_congr fun w => tsum_congr fun y => e (w, y) _).symm
  simp only [ENNReal.tsum_mul_left (a := v.tossMass)]
  refine congrArg _ ((Eq.trans (tsum_congr fun l => congrArg _ ?_) (open_sum h hx.1 hx.2.1 tw fun w l =>
    ∑' y, u * G (replyT a k v (.last i tw msg shift) (w, y), (m (w, y)).slot l false))).trans (tsum_congr fun w => ?_))
  · rw [stepR, mean_bind]
    refine tsum_congr fun d => congrArg _ ?_
    refine (KeyOnly.mean_map' ..).trans (tsum_congr fun y => congrArg₂ _ (unif_apply y) (congrArg G (congrArg₂ _ rfl ?_)))
    exact congrArg (fun z : T.Slot => ({ z with closed := (m (image k.1.2 d.2, y)).closed } : T.Slot))
      (opened_slot (ball := ball) hx.1 tw d l false)
  · rw [ENNReal.tsum_comm]
    exact tsum_congr fun l => ENNReal.tsum_mul_left.symm
theorem real_release (hl : v.last = none) (π) (G : (Act.release π).Full × T.Slot → ℝ≥0∞) :
    v.real κ k (fun s => mean (stepR a κ k ball (.release π) s) G) =
      afterT a k ball v (.release π) fun r w => w.real κ k fun t => G (r, t) := by
  have e (x) (g) : (v.move k ball (.release π) x).real κ k g =
      v.real κ k fun s => ind (s.extra = x) * g { s with released := True } := by
    rw [real_open hl, View.real]
    refine congrArg₂ _ rfl (tsum_congr fun l => congrArg₂ _ rfl (tsum_congr fun b => ?_))
    rw [mul_assoc]
    exact congrArg₂ _ rfl (congrArg₂ _ (ind_congr ⟨fun a => a x rfl, fun a _ c => a.trans (Option.some.inj c)⟩) rfl)
  rw [afterT_release, tsum_congr fun x => e x _, ← (v.real_weighs κ k).tsum]
  refine (v.real_weighs κ k).congr fun s hs => ?_
  rw [tsum_eq_single s.extra fun x hx => by rw [ind_neg (Ne.symm hx), zero_mul], ind_pos rfl, one_mul, stepR]
  erw [mean_pure]
  refine congrArg G (congrArg₂ _ ?_ rfl)
  rw [replyT, ← congrArg Seen.team hs, ← congrArg Seen.closed hs,
    sum_congr rfl fun j hj => congrArg (turned (a s.team j)) (show s.extra.1 j = _ from if_pos hj)]
  rfl
theorem real_stepT (h : Fine a k ball v) {x : T.Act} (hx : Lets a v.toSeen x) (G : x.Full × T.Slot → ℝ≥0∞) :
    v.real κ k (fun s => mean (stepR a κ k ball x s) G) = afterT a k ball v x fun r w => w.real κ k fun t => G (r, t) := by
  have l := h.last_none hx
  cases x with
  | start => exact hx.elim
  | toss => exact step_toss (h.base l) hx G
  | draw => exact step_draw (h.base l) hx.1 G
  | last => exact real_last (h.base l) hx.1 G
  | score => exact step_score (h.base l) hx G
  | release π => exact real_release l π G

/-! ## The middle host -/
theorem stepM_last (i tw msg shift) (z : T.Plan) : stepM a κ k ball (.last i tw msg shift) z =
    ((z.ahead.bind (·.pick)).elim (inside.map (·, z.ahead.elim 0 (·.values))) (givenPick (T := T) ball k.pub (opened a z.team i shift))).map fun r =>
      (((some r.1, T.writes k.pub msg (opened a z.team i shift r.1) r.2), 0, False), { z with
        images := update z.images i (some r.1), closed := some ((z.ahead.bind (·.pick)).map (·.2), z.Others i (z.images · ≠ none)) }) := rfl
theorem stepM_release (π) (z : T.Plan) : stepM a κ k ball (.release π) z =
    (onCosets T κ k z.team (fun i => back (a z.team i) ((z.closed.bind (·.1)).getD 0)) fun i => (z.images i).getD 0).map fun y =>
      (((some (∑ i : T.crew z.team, turned (a z.team i) (y i) + shifted ((z.closed.bind (·.1)).getD 0) k.2), []),
        fun j => if h : j ∈ T.crew z.team then y ⟨j, h⟩ else 0, False), { z with released := True }) := rfl
theorem picks_turned (A i) (shift : Pad 10) (g : Picks → ℝ≥0∞) :
    mean (T.picks k ball) g = mean opening fun r => g (T.picked ball k.pub (opened a A i shift r.1) r.2, r.2) := by
  rw [picks_opening shift, opening, mean_bind, mean_bind]
  simp only [mean_map]
  exact (mean_turned (a A i) shift fun x => mean (Common.unif (Fin 64 → Out)) fun y => g (T.picked ball k.pub x y, y)).symm
theorem replan_turned (A i) (shift : Pad 10) (F : Picks → Common.Vec 6 Fq × (Fin 64 → Out) → ℝ≥0∞) :
    mean opening (fun r => mean (T.replan k ball (T.picked ball k.pub (opened a A i shift r.1) r.2) r.2) (F · r)) =
      mean (T.picks k ball) fun p => mean (p.1.elim (inside.map (·, p.2)) (givenPick (T := T) ball k.pub (opened a A i shift))) (F p) := by
  let f := fun r : Common.Vec 6 Fq × (Fin 64 → Out) => T.picked ball k.pub (opened a A i shift r.1) r.2
  refine (mean_split opening f fun c r => mean (T.replan k ball c r.2) (F · r)).trans (.symm ((mean_split (T.picks k ball) (·.1)
    fun c p => mean (c.elim (inside.map (·, p.2)) (givenPick (T := T) ball k.pub (opened a A i shift))) (F p)).trans (tsum_congr fun c => ?_)))
  cases c with
  | none =>
    rw [mul_mean_given, mul_mean_given opening (f · = none), picks_turned (a := a) A i shift]
    simp only [Option.elim, replan, if_true, mean_pure', mean_map, opening, mean_bind, f, picked_none]
    rw [mean_comm inside, mean_comm inside]
    refine mean_congr _ fun y _ => ?_
    by_cases e : ∀ j, ¬ Fit (chals ball y j)
    · have e' (x) : T.picked ball k.pub x y = none := (picked_none ..).2 e
      simp only [if_pos e, e', mean_const]
    · simp only [if_neg e]
  | some c =>
    have m : (T.picks k ball).toOuterMeasure {p | p.1 = some c} = opening.toOuterMeasure {r | f r = some c} := by
      rw [← mean_ind, ← mean_ind, picks_turned (a := a) A i shift]
    rw [m]
    simp only [Option.elim, replan, reduceCtorEq, if_false]
    exact congrArg _ (mean_comm ..)
theorem midT_last (h : v.Ok k ball) {i tw msg shift} (hx : v.Allows (.last i tw msg shift)) (G) :
    (afterT a k ball v (.last i tw msg shift) fun r w => midT a κ k w fun t => G (r, t)) =
      v.mid κ k fun s => mean (stepM a κ k ball (.last i tw msg shift) s) G := by
  have l := h.last_none hx
  obtain ⟨t, b⟩ := Option.ne_none_iff_exists'.1 hx.2.2.1
  let F (p : Picks) (r : Common.Vec 6 Fq × (Fin 64 → Out)) : ℝ≥0∞ := ∑' s, T.tossLaw v.team t.1 p.1 (t.2, s) *
    ind (∀ s', v.shown = some s' → s' = s) * G (replyT a k v (.last i tw msg shift) r, { v.toSeen with
      images := update v.images i (some r.1), closed := some (p.1.map (·.2), v.Others i (v.images · ≠ none)),
      ahead := some ⟨p.1, p.2, s⟩ })
  have left (r : Common.Vec 6 Fq × (Fin 64 → Out)) :
      (midT a κ k (moveT a k ball v (.last i tw msg shift) r) fun t => G (replyT a k v (.last i tw msg shift) r, t)) = v.flat *
        (inside r.1 * (Fintype.card (Fin 64 → Out) : ℝ≥0∞)⁻¹ *
          mean (T.replan k ball (T.picked ball k.pub (opened a v.team i shift r.1) r.2) r.2) (F · r)) := by
    rw [mid_eq (v := moveT a k ball v (.last i tw msg shift) r) l, mid,
      flat_update (v := v) (v' := moveT a k ball v (.last i tw msg shift) r) hx.1 hx.2.1 r.1 rfl rfl,
      nonces_none (v := moveT a k ball v (.last i tw msg shift) r) l, mul_one,
      ahead_some (v := moveT a k ball v (.last i tw msg shift) r) (t := t) rfl b, values, if_neg (by exact Option.some_ne_none _),
      mul_assoc v.flat, mul_assoc v.flat]
    refine congrArg _ (congrArg _ (mean_congr _ fun p hp => ?_))
    have : p.1.map (·.2) = (T.picked ball k.pub (opened a v.team i shift r.1) r.2).map (·.2) := by rw [replan_pick k ball _ _ hp]
    simp only [F, this]; rfl
  rw [afterT_last, mid, nonces_none l, values, if_pos hx.2.2.2, mul_one, mul_one, ahead_some (h.last_plan hx) b]
  simp only [left, ENNReal.tsum_mul_left (a := v.flat)]
  refine congrArg _ (((mean_opening _).symm.trans (replan_turned (k := k) (ball := ball) v.team i shift F)).trans
    (congrArg _ (funext fun p => ?_)))
  simp only [F, stepM_last, mean_map]
  simp only [mean, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_comm.trans (tsum_congr fun s => tsum_congr fun r => ?_)
  rw [mul_left_comm]; rfl
theorem midT_release (hl : v.last = none) (π) (G) :
    (afterT a k ball v (.release π) fun r w => midT a κ k w fun t => G (r, t)) ≤
      v.mid κ k fun s => mean (stepM a κ k ball (.release π) s) G := by
  let emb (y : T.crew v.team → Pair) : (T.Member → Pair) × Prop := (fun j => if h : j ∈ T.crew v.team then y ⟨j, h⟩ else 0, False)
  let H (e : (T.Member → Pair) × Prop) : ℝ≥0∞ :=
    v.ahead fun b => G (replyT a k v (.release π) e, { v.toSeen with released := True, ahead := b })
  have right : (v.mid κ k fun s => mean (stepM a κ k ball (.release π) s) G) =
      v.flat * v.values * ∑' y, cosetsT a κ k v y * H (emb y) := by
    rw [mid, nonces_none hl, mul_one, ← ahead_tsum]
    refine congrArg _ (congrArg _ (funext fun b => ?_))
    simp only [stepM_release, mean_map]
    refine tsum_congr fun y => congrArg _ (congrArg G ?_)
    have : ∑ j ∈ T.crew v.team, turned (a v.team j) ((emb y).1 j) = ∑ i : T.crew v.team, turned (a v.team i) (y i) := by
      rw [← sum_coe_sort]; exact sum_congr rfl fun i _ => by simp only [emb, dif_pos i.2]
    simp only [replyT, this]; rfl
  have left (e : (T.Member → Pair) × Prop) : (midT a κ k (v.move k ball (.release π) e) fun t => G (replyT a k v (.release π) e, t)) ≤
      v.flat * v.values * ∑' y, ind (e = emb y) * (cosetsT a κ k v y * H (emb y)) := by
    rw [midT, mul_assoc]
    refine mul_le_mul_right ?_ _
    show ind (¬ e.2 ∧ ∀ j ∉ T.crew v.team, e.1 j = 0) * cosetsT a κ k v (fun i => e.1 i) * H e ≤ _
    by_cases c : ¬ e.2 ∧ ∀ j ∉ T.crew v.team, e.1 j = 0
    · have m : e = emb fun i => e.1 i := Prod.ext (funext fun j => by
        by_cases hj : j ∈ T.crew v.team
        · simp only [emb, dif_pos hj]
        · simp only [emb, dif_neg hj, c.2 j hj]) (eq_false c.1)
      refine le_trans (le_of_eq ?_) (ENNReal.le_tsum fun i : T.crew v.team => e.1 i)
      rw [ind_pos c, ind_pos m, ← m, mul_assoc]
    · rw [ind_neg c, zero_mul, zero_mul]; exact zero_le
  rw [afterT_release, right]
  refine (ENNReal.tsum_le_tsum left).trans (le_of_eq ?_)
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_comm]
  refine congrArg _ (tsum_congr fun y => ?_)
  rw [tsum_eq_single (emb y) fun e ne => by rw [ind_neg ne, zero_mul], ind_pos rfl, one_mul]
theorem mid_stepT (h : Fine a k ball v) {x : T.Act} (hx : Lets a v.toSeen x) (G : x.Full × T.Plan → ℝ≥0∞) :
    (afterT a k ball v x fun r w => midT a κ k w fun t => G (r, t)) ≤ midT a κ k v fun s => mean (stepM a κ k ball x s) G := by
  have l := h.last_none hx
  have plain {y : T.Act} (hy : v.Allows y) (e : ∀ s, (v.move k ball y s).last = none) (G : y.Full × T.Plan → ℝ≥0∞) :
      (v.after k ball y fun r w => midT a κ k w fun t => G (r, t)) ≤ v.mid κ k fun s => mean (T.midStep κ k ball y s) G :=
    (after_mono fun s _ => by rw [mid_eq (e s)]).trans (mid_step (h.base l) hy G)
  rw [mid_eq l]
  cases x with
  | start => exact hx.elim
  | toss e => exact plain (y := .toss e) hx (fun _ => l) G
  | draw => exact plain hx.1 (fun _ => l) G
  | last => exact (midT_last (h.base l) hx.1 G).le
  | score i c => exact plain (y := .score i c) hx (fun _ => l) G
  | release π => exact midT_release l π G

end Pingo.Robust.Proof
