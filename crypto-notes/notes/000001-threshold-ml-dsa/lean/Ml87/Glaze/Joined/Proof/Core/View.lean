import Ml87.Glaze.Joined.Proof.Core.Steering
import Ml87.Glaze.Joined.Proof.Core.Tree
import Ml87.Glaze.Common.Tools.LatticeSum
-- A copy of `Glaze.Joined.Proof.Core.View` at the constants of ML-DSA-87.
/-! # What the replies show of one attempt, and the weights of the game and of the middle host on it -/
noncomputable section
namespace Glaze.Game.Joined.Test
open Common Common.KeyOnly Function Classical JointTest Core Units
open Finset hiding image
open scoped ENNReal
variable (T : Test) (κ : T.Known) (k : Key) (ball : Dig → Out)

/-- A pick with 1,024 values. -/
abbrev Picks := Option (Dig × Chal) × (Fin 1024 → Out)
/-- The visible part of an attempt. -/
structure View extends T.Shot where
  twists : T.Member → Option T.Twist := fun _ => none
  /-- The distribution of the pick and values that the middle host planned at the toss, given the view. -/
  plan : PMF Picks
  /-- The nonces and the mark of the release. -/
  last : Option T.Aside := none
/-- The planned pick and values. -/
def picks (A : T.Team) : PMF Picks := fixed ball (T.picking A k.pub)
/-- The same, once the pick `p` and the values `y` are shown. -/
def replan (A : T.Team) (p : Option (Dig × Chal)) (y : Fin 1024 → Out) : PMF Picks :=
  if p = none then pure (none, y) else given (T.picks k ball A) (·.1 = p)
/-- The view of an attempt before its first call. -/
def fresh (A : T.Team) : T.View := { plan := T.picks k ball A }
variable {T}
/-- The value that a reply shows. -/
abbrev Act.Sample : T.Act → Type
  | .draw .. => Common.Vec 8 Fq | .last .. => Common.Vec 8 Fq × (Fin 1024 → Out) | .score .. => Option ℤ | .release _ => T.Aside

/-- The pick and values of a uniform image have the planned distribution, for each shift. -/
theorem mean_picks {A} (shift : Pad 11) (g : Picks → ℝ≥0∞) : mean (T.picks k ball A) g =
    ∑' w, ∑' y, inside w * (Fintype.card (Fin 1024 → Out) : ℝ≥0∞)⁻¹ * g (T.picked ball A k.pub (cells w + shift) y, y) := by
  rw [picks, fixed_picking, mean_bind, ← inside_shift shift]
  simp only [KeyOnly.mean_map']
  simp only [mean, unif_apply, ← ENNReal.tsum_mul_left, mul_assoc]
theorem mem_picks {A} {p : Picks} : p ∈ (T.picks k ball A).support ↔ ∃ x, T.picked ball A k.pub x p.2 = p.1 := by
  simp only [picks, fixed_picking, PMF.mem_support_bind_iff, PMF.mem_support_map_iff, PMF.mem_support_uniformOfFintype, true_and]
  exact ⟨fun ⟨x, y, e⟩ => ⟨x, by rw [← e]⟩, fun ⟨x, e⟩ => ⟨x, p.2, by rw [e]⟩⟩
theorem picks_fit {A} {p : Picks} (h : p ∈ (T.picks k ball A).support) {c} (e : p.1 = some c) : Fit c.2 :=
  have ⟨_, a⟩ := (mem_picks k ball).1 h
  (picked_some _ _ _ (a.trans e)).2
/-- Each pick has a positive chance. -/
theorem picks_pos {A} (x y) : (T.picks k ball A).toOuterMeasure {p | p.1 = T.picked ball A k.pub x y} ≠ 0 :=
  event_ne_zero_iff.2 ⟨(_, y), rfl, (mem_picks k ball).2 ⟨x, rfl⟩⟩
theorem replan_pick {A} (x y) {p : Picks} (h : p ∈ (T.replan k ball A (T.picked ball A k.pub x y) y).support) :
    p.1 = T.picked ball A k.pub x y := by
  unfold replan at h
  split_ifs at h with e
  · rw [e, (PMF.mem_support_pure_iff _ _).1 h]
  · exact given_passes (picks_pos k ball x y) h

namespace View
variable (A : T.Team) (v : T.View)
/-- The pick, or zero. -/
def chal : Chal := (v.closed.bind (·.1)).getD 0
def reply : (x : T.Act) → x.Sample → x.Full
  | .draw .., w => T.bareFull (some w)
  | .last _ _ msg shift, r => ((some r.1, T.writes A k.pub msg (cells r.1 + shift) r.2), 0, False)
  | .score .., o => T.bareFull o
  | .release _, e => ((some (∑ j ∈ T.crew A, e.1 j + shifted v.chal k.2), []), e)
/-- The last score of the crew shows a value, and no other does. -/
def Legal : (x : T.Act) → x.Sample → Prop
  | .score i _, o => o ≠ none ↔ T.Others A i (v.scored · ≠ none)
  | _, _ => True
def move : (x : T.Act) → x.Sample → T.View
  | .draw i tw, w => { v with images := update v.images i (some w), twists := update v.twists i (some tw) }
  | .last i tw _ shift, r =>
    let p := T.picked ball A k.pub (cells r.1 + shift) r.2
    { v with images := update v.images i (some r.1), twists := update v.twists i (some tw),
             closed := some (p.map (·.2), T.Others A i (v.images · ≠ none)), plan := T.replan k ball A p r.2 }
  | .score i c, o => { v with scored := update v.scored i (some c), shown := o.or v.shown }
  | .release _, e => { v with last := some e }
/-- The sum over the replies to an allowed call. -/
def after (x : T.Act) (F : x.Full → T.View → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' s : x.Sample, if v.Legal A x s then F (v.reply k A x s) (v.move k ball A x s) else 0
/-- What holds of each view that calls can reach, where `done` says that the block has released. -/
structure Ok (done : Prop) : Prop where
  twist : ∀ i, v.twists i = none ↔ v.images i = none
  crew : ∀ i, v.images i ≠ none → i ∈ T.crew A
  score : ∀ i c, v.scored i = some c → v.images i ≠ none ∧ Fit c
  shown : v.shown ≠ none → ∀ i ∈ T.crew A, v.scored i ≠ none
  fit : ∀ c b, v.closed = some (some c, b) → Fit c
  fresh : v.closed = none → v.plan = T.picks k ball A
  plan : ∀ p ∈ v.plan.support, (∀ c, p.1 = some c → Fit c.2) ∧ ∀ d, v.closed = some d → p.1.map (·.2) = d.1
  last : v.last ≠ none → done ∧ ∃ c s, v.closed = some (some c, True) ∧ (∀ i ∈ T.crew A, v.scored i = some c) ∧ v.shown = some s
/-- The mass of the 1,024 values. -/
def values : ℝ≥0∞ := if v.closed = none then 1 else (Fintype.card (Fin 1024 → Out) : ℝ≥0∞)⁻¹
/-- The mass of the images, were they uniform. -/
def flat : ℝ≥0∞ := ∏ i ∈ T.crew A, (v.images i).elim 1 inside
end View

/-! ## Weights -/
variable (T) in
/-- The secrets of one signer. -/
abbrev Loc := Option (T.Twist × T.Latent × Pair) × Option (ℤ × Bool)
variable (T) in
/-- Their distribution, given the twist of its draw and the challenge of its score. -/
def locLaw (A : T.Team) (i : T.Member) : Option T.Twist → Option Chal → PMF T.Loc
  | none, _ => pure (none, none)
  | some tw, none => (T.draw κ k A i tw).map fun d => (some (tw, d), none)
  | some tw, some c => (T.draw κ k A i tw).bind fun d => (T.score κ k A i d.1 c).map fun n => (some (tw, d), some n)
namespace View
variable (A : T.Team) (mk : T.Slot → Prop) (v : T.View)
/-- The weight of the secrets of one signer. -/
def loc (i : T.Member) (l : T.Loc) : ℝ≥0∞ :=
  T.locLaw κ k A i (v.twists i) (v.scored i) l * ind (l.1.map (image k.1.2 ·.2.2) = v.images i)
/-- The state of the game with this view. -/
def slot (l : T.crew A → T.Loc) (b : Bool) : T.Slot :=
  { v.toShot with drawn := fun j => if h : j ∈ T.crew A then (l ⟨j, h⟩).1 else none,
                  scores := fun j => if h : j ∈ T.crew A then (l ⟨j, h⟩).2 else none, plain := b }
/-- The weight of the coin. -/
def coin (l : T.crew A → T.Loc) (b : Bool) : ℝ≥0∞ :=
  v.shown.elim (ind (b = false)) fun s => (T.coin A) (s - ∑ i, (l i).2.elim 0 (·.1), b)
/-- The weighted sum over the states of the game. -/
def real : Weigh T.Slot := fun g =>
  v.values * ∑' l : T.crew A → T.Loc, (∏ i : T.crew A, v.loc κ k A i (l i)) *
    ∑' b, v.coin A l b * ind (∀ e, v.last = some e → (v.slot A l b).aside A mk = e) * g (v.slot A l b)
/-- The distribution of the nonces in the middle host. -/
def cosets : PMF (T.crew A → Pair) := T.onCosets κ k A v.chal fun i => (v.images i).getD 0
/-- The mass of the released nonces in the middle host. -/
def nonces : ℝ≥0∞ := v.last.elim 1 fun e => ind (¬ e.2 ∧ ∀ j ∉ T.crew A, e.1 j = 0) * v.cosets κ k A fun i => e.1 i
/-- The state of the middle host with this view, for a planned pick and value. -/
def planned (q : Picks × ℤ) : T.Plan := { v.toShot with pick := q.1.1, values := q.1.2, v := q.2 }
/-- The weight of a plan, short of the mass of its value, which the block adds. -/
def ahead (q : Picks × ℤ) : ℝ≥0∞ := v.plan q.1 * ind (∀ s, v.shown = some s → s = q.2)
/-- The weighted sum over the states of the middle host. -/
def mid : Weigh T.Plan := fun g => ∑' q, v.flat A * v.values * v.nonces κ k A * v.ahead q * g (v.planned q)
theorem real_sums : Sums (·.toShot = v.toShot) (v.real κ k A mk) :=
  ⟨(T.crew A → T.Loc) × Bool, fun a => v.values * (∏ i : T.crew A, v.loc κ k A i (a.1 i)) * (v.coin A a.1 a.2 *
    ind (∀ e, v.last = some e → (v.slot A a.1 a.2).aside A mk = e)), fun a => v.slot A a.1 a.2, fun _ => rfl, fun g => by
      simp only [real, ENNReal.tsum_prod', ← ENNReal.tsum_mul_left, mul_assoc]⟩
theorem mid_sums : Sums (·.toShot = v.toShot) (v.mid κ k A) := ⟨_, _, v.planned, fun _ => rfl, fun _ => rfl⟩

variable {k ball A mk v} {p : T.Head} {n : ℕ} {done : Prop}
theorem ok_fresh (A : T.Team) : Ok k ball A (T.fresh k ball A) done :=
  ⟨by simp [fresh], by simp [fresh], by simp [fresh], by simp [fresh], by simp [fresh], fun _ => rfl,
    fun p hp => ⟨fun c => picks_fit k ball hp, by simp [fresh]⟩, by simp [fresh]⟩
theorem Ok.mono {done' : Prop} (h : v.Ok k ball A done) (l : done → done') : v.Ok k ball A done' := { h with last := fun a => ⟨l (h.last a).1, (h.last a).2⟩ }
/-- Once the value is shown, the whole crew has opened. -/
theorem Ok.opened (h : v.Ok k ball A done) (hs : v.shown ≠ none) {i} (hi : i ∈ T.crew A) : v.images i ≠ none := by
  obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.1 (h.shown hs i hi)
  exact (h.score i c hc).1
/-- Once the value is shown, only a release is allowed. -/
theorem Ok.unshown (h : v.Ok k ball p.team done) {x : T.Act} (hx : p.Allows n v.toShot x) (r : ¬ x.isRelease) : v.shown = none := by
  by_contra hs
  cases x with
  | draw => exact h.opened hs hx.1 hx.2
  | last => exact h.opened hs hx.1 hx.2.1
  | score i => exact h.shown hs i (h.crew i hx.1) hx.2.1
  | release => exact r rfl
/-- After a release no call is allowed. -/
theorem Ok.last_none (h : v.Ok k ball p.team p.released) {x : T.Act} (hx : p.Allows n v.toShot x) : v.last = none := by
  by_contra a
  obtain ⟨r, c, s, -, -, h4⟩ := h.last a
  by_cases e : x.isRelease
  · cases x <;> simp only [Act.isRelease, Bool.false_eq_true] at e
    exact hx.1 r
  · rw [h.unshown hx e] at h4; cases h4
theorem Ok.move_score (h : v.Ok k ball p.team p.released) {i c} (hx : p.Allows n v.toShot (.score i c)) (o : Option ℤ)
    (ho : o ≠ none → T.Others p.team i (v.scored · ≠ none)) : (v.move k ball p.team (.score i c) o).Ok k ball p.team done := by
  have e := h.unshown hx Bool.false_ne_true
  refine { h with score := fun j d hj => ?_, shown := fun a j hj => ?_, last := fun a => absurd (h.last_none hx) a }
  · by_cases q : j = i
    · subst q; obtain rfl : c = d := by simpa [View.move] using hj
      exact ⟨hx.1, hx.2.2⟩
    · exact h.score j d (by simpa [View.move, q] using hj)
  · by_cases q : j = i
    · subst q; simp [View.move]
    · simpa [View.move, q] using ho (by simpa [View.move, e] using a) j hj q
/-- A score with no value keeps `Ok`, also where it is the last one. -/
theorem Ok.move_none (h : v.Ok k ball p.team p.released) {i c} (hx : p.Allows n v.toShot (.score i c)) :
    (v.move k ball p.team (.score i c) none).Ok k ball p.team done := h.move_score hx none fun a => absurd rfl a
theorem Ok.move (h : v.Ok k ball p.team p.released) {x : T.Act} (hx : p.Allows n v.toShot x) (s : x.Sample) (hs : v.Legal p.team x s) :
    (v.move k ball p.team x s).Ok k ball p.team (p.after x).released := by
  have l := h.last_none hx
  have tw {i : T.Member} {t w} (j) : update v.twists i (some t) j = none ↔ update v.images i (some w) j = none := by
    by_cases q : j = i
    · subst q; simp
    · simpa [q] using h.twist j
  have cr {i : T.Member} {w} (hi : i ∈ T.crew p.team) (j) (a : update v.images i (some w) j ≠ none) : j ∈ T.crew p.team := by
    by_cases q : j = i
    · exact q ▸ hi
    · exact h.crew j (by simpa [q] using a)
  have sc {i : T.Member} {w} (j c) (a : v.scored j = some c) : update v.images i (some w) j ≠ none ∧ Fit c := by
    refine ⟨?_, (h.score j c a).2⟩
    by_cases q : j = i
    · subst q; simp
    · simpa [q] using (h.score j c a).1
  cases x with
  | draw i t => exact { h with twist := tw, crew := cr hx.1, score := sc, last := fun a => absurd l a }
  | last i t msg shift =>
    refine { h with twist := tw, crew := cr hx.1, score := sc, fit := fun c b a => ?_,
                    fresh := fun a => absurd a (Option.some_ne_none _), plan := fun q hq => ?_, last := fun a => absurd l a }
    · obtain ⟨q, e, rfl⟩ := Option.map_eq_some_iff.1 (congrArg Prod.fst (Option.some.inj a))
      exact (picked_some _ _ _ e).2
    · have e := replan_pick k ball _ _ hq
      exact ⟨fun c b => (picked_some _ _ _ (e.symm.trans b)).2, fun d b => by rw [e, ← Option.some.inj b]⟩
  | score i c => exact h.move_score hx s hs.1
  | release π =>
    obtain ⟨-, c, s, h2, h3, h4, -⟩ := hx
    exact { h with last := fun _ => ⟨.inr rfl, c, s, h2, h3, h4⟩ }
theorem reply_injective (x : T.Act) : Injective (v.reply k A x) := by
  intro s s' e
  cases x with
  | draw => exact Option.some.inj (congrArg (·.1.1) e)
  | score => exact congrArg (·.1.1) e
  | release => exact congrArg (·.2) e
  | last i t msg shift =>
    refine Prod.ext (Option.some.inj (congrArg (·.1.1) e)) (funext fun j => ?_)
    have := congrArg (·.1.2) e
    simp only [reply, writes, List.cons.injEq, Prod.mk.injEq, List.ofFn_inj, true_and, and_true] at this
    exact congrArg Prod.snd (congrFun this j)
theorem after_draw (i tw) (F) :
    v.after k ball A (.draw i tw) F = ∑' w : Common.Vec 8 Fq, F (v.reply k A (.draw i tw) w) (v.move k ball A (.draw i tw) w) :=
  tsum_congr fun _ => if_pos trivial
theorem after_last (i tw msg shift) (F) : v.after k ball A (.last i tw msg shift) F =
    ∑' w, ∑' y, F (v.reply k A (.last i tw msg shift) (w, y)) (v.move k ball A (.last i tw msg shift) (w, y)) :=
  (tsum_congr fun _ => if_pos trivial).trans ENNReal.tsum_prod'
theorem after_score_last {i} (c) (F) (h : T.Others A i (v.scored · ≠ none)) : v.after k ball A (.score i c) F =
    ∑' s : ℤ, F (v.reply k A (.score i c) (some s)) (v.move k ball A (.score i c) (some s)) := by
  rw [after, ← (Option.some_injective ℤ).tsum_eq]
  · exact tsum_congr fun s => if_pos (iff_of_true (Option.some_ne_none _) h)
  · rintro (_ | s) a
    · exact absurd (if_neg fun l : Legal A v (.score i c) none => l.2 h rfl) a
    · exact ⟨s, rfl⟩
theorem after_score_other {i} (c) (F) (h : ¬ T.Others A i (v.scored · ≠ none)) :
    v.after k ball A (.score i c) F = F (v.reply k A (.score i c) none) (v.move k ball A (.score i c) none) := by
  rw [after, tsum_eq_single none fun s hs => if_neg fun l : Legal A v (.score i c) s => h (l.1 hs)]
  exact if_pos (iff_of_false (fun a => a rfl) h)
theorem after_release (π) (F) :
    v.after k ball A (.release π) F = ∑' e : T.Aside, F (v.reply k A (.release π) e) (v.move k ball A (.release π) e) :=
  tsum_congr fun _ => if_pos trivial
theorem after_mono {x : T.Act} {F G : x.Full → T.View → ℝ≥0∞}
    (h : ∀ s, v.Legal A x s → F (v.reply k A x s) (v.move k ball A x s) ≤ G (v.reply k A x s) (v.move k ball A x s)) :
    v.after k ball A x F ≤ v.after k ball A x G :=
  ENNReal.tsum_le_tsum fun s => by split_ifs with l; exacts [h s l, le_rfl]
theorem after_mul (x : T.Act) (c : ℝ≥0∞) (F : x.Full → T.View → ℝ≥0∞) :
    v.after k ball A x (fun r w => c * F r w) = c * v.after k ball A x F := by
  simp only [after, ← ENNReal.tsum_mul_left, mul_ite, mul_zero]
/-- An image that is shown multiplies the flat mass by its own. -/
theorem flat_update {i} (hi : i ∈ T.crew A) (h : v.images i = none) (w : Common.Vec 8 Fq) {v' : T.View}
    (e : v'.images = update v.images i (some w)) : v'.flat A = v.flat A * inside w := by
  rw [flat, flat, e, ← mul_prod_erase _ _ hi, ← mul_prod_erase _ _ hi, update_self, h, mul_comm]
  simp only [Option.elim, one_mul]
  congr 1
  exact prod_congr rfl fun j hj => by rw [update_of_ne (ne_of_mem_erase hj)]
end View
end Glaze.Game.Joined.Test
