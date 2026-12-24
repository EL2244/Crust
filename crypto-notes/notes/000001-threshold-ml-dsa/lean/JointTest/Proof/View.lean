import JointTest.Proof.Steering
import Common.Tools.Given
/-! # What the replies show of one attempt

A *view* holds the visible part of an attempt. Each allowed call moves it by the value that the reply shows. -/
noncomputable section
namespace JointTest.Test
open Common Common.KeyOnly Function Classical Proof
open Finset hiding image
open scoped ENNReal
variable (T : Test) (k : Key) (ball : Seed → Out)

/-- A pick with 64 values. -/
abbrev Picks := Option (Seed × Chal) × (Fin 64 → Out)
/-- The visible part of an attempt. -/
structure View extends T.Seen where
  twists : T.Member → Option T.Twist := fun _ => none
  /-- The distribution of the pick and values that the middle host planned at the toss, given the view. -/
  plan : Option (PMF Picks) := none
  /-- The nonces and the mark of the release. -/
  last : Option ((T.Member → Pair) × Prop) := none
/-- The planned pick and values. -/
def picks : PMF Picks := fixed ball (T.picking k.pub)
/-- The same, once the pick `p` and the values `y` are shown. -/
def replan (p : Option (Seed × Chal)) (y : Fin 64 → Out) : PMF Picks :=
  if p = none then pure (none, y) else given (T.picks k ball) (·.1 = p)
variable {T}
/-- The value that a reply shows. -/
abbrev Act.Sample : T.Act → Type
  | .start _ => Unit | .toss _ => T.Toss | .draw .. => Common.Vec 6 Fq | .last .. => Common.Vec 6 Fq × (Fin 64 → Out)
  | .score .. => Option ℤ | .release _ => (T.Member → Pair) × Prop

/-- The pick and values of a uniform image have the planned distribution, for each shift. -/
theorem mean_picks (shift : Pad 10) (g : Picks → ℝ≥0∞) : mean (T.picks k ball) g =
    ∑' w, ∑' y, inside w * (Fintype.card (Fin 64 → Out) : ℝ≥0∞)⁻¹ * g (T.picked ball k.pub (cells w + shift) y, y) := by
  rw [picks, fixed_picking, ← inside_cells shift, mean_bind, KeyOnly.mean_map']
  simp only [KeyOnly.mean_map']
  simp only [mean, unif_apply, ← ENNReal.tsum_mul_left, mul_assoc]
theorem mem_picks {p : Picks} : p ∈ (T.picks k ball).support ↔ ∃ x, T.picked ball k.pub x p.2 = p.1 := by
  simp only [picks, fixed_picking, PMF.mem_support_bind_iff, PMF.mem_support_map_iff, PMF.mem_support_uniformOfFintype, true_and]
  exact ⟨fun ⟨x, y, e⟩ => ⟨x, by rw [← e]⟩, fun ⟨x, e⟩ => ⟨x, p.2, by rw [e]⟩⟩
theorem picks_fit {p : Picks} (h : p ∈ (T.picks k ball).support) {c} (e : p.1 = some c) : Fit c.2 :=
  have ⟨_, a⟩ := (mem_picks k ball).1 h
  (picked_some _ _ _ (a.trans e)).2
/-- Each pick has a positive chance. -/
theorem picks_pos (x y) : (T.picks k ball).toOuterMeasure {p | p.1 = T.picked ball k.pub x y} ≠ 0 :=
  event_ne_zero_iff.2 ⟨(_, y), rfl, (mem_picks k ball).2 ⟨x, rfl⟩⟩
theorem replan_pick (x y) {p : Picks} (h : p ∈ (T.replan k ball (T.picked ball k.pub x y) y).support) :
    p.1 = T.picked ball k.pub x y := by
  unfold replan at h
  split_ifs at h with e
  · rw [e, (PMF.mem_support_pure_iff _ _).1 h]
  · exact given_passes (picks_pos k ball x y) h

namespace View
variable (v : T.View)
def reply : (x : T.Act) → x.Sample → x.Full
  | .start _, _ => (((), []), 0, False)
  | .toss _, ω => ((some ω, []), 0, False)
  | .draw .., w => ((some w, []), 0, False)
  | .last _ _ msg shift, r => ((some r.1, T.writes k.pub msg (cells r.1 + shift) r.2), 0, False)
  | .score .., o => ((o, []), 0, False)
  | .release _, e => ((some (∑ j ∈ T.crew v.team, e.1 j + shifted ((v.closed.bind (·.1)).getD 0) k.2), []), e)
/-- The last score of the crew shows a value, and no other does. -/
def Legal : (x : T.Act) → x.Sample → Prop
  | .score i _, o => o ≠ none ↔ v.Others i (v.scored · ≠ none)
  | _, _ => True
def move : (x : T.Act) → x.Sample → T.View
  | .start _, _ => v
  | .toss e, ω => { v with tossed := some (e, ω), plan := if v.shown = none then some (T.picks k ball) else none }
  | .draw i tw, w => { v with images := update v.images i (some w), twists := update v.twists i (some tw) }
  | .last i tw _ shift, r =>
    let p := T.picked ball k.pub (cells r.1 + shift) r.2
    { v with images := update v.images i (some r.1), twists := update v.twists i (some tw),
             closed := some (p.map (·.2), v.Others i (v.images · ≠ none)), plan := some (T.replan k ball p r.2) }
  | .score i c, o => { v with scored := update v.scored i (some c), shown := o.or v.shown }
  | .release _, e => { v with released := True, last := some e }
/-- The sum over the replies to an allowed call. -/
def after (x : T.Act) (F : x.Full → T.View → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' s : x.Sample, if v.Legal x s then F (v.reply k x s) (v.move k ball x s) else 0
/-- What holds of each view that calls can reach. -/
structure Ok : Prop where
  twist : ∀ i, v.twists i = none ↔ v.images i = none
  crew : ∀ i, v.images i ≠ none → i ∈ T.crew v.team
  score : ∀ i c, v.scored i = some c → v.images i ≠ none ∧ Fit c
  shown : v.shown ≠ none → ∀ i ∈ T.crew v.team, v.scored i ≠ none
  close : v.closed ≠ none → v.plan ≠ none
  fit : ∀ c b, v.closed = some (some c, b) → Fit c
  toss : v.plan ≠ none → v.tossed ≠ none
  early : v.tossed ≠ none → v.plan = none → v.shown ≠ none
  fresh : v.closed = none → ∀ π, v.plan = some π → π = T.picks k ball
  plan : ∀ π, v.plan = some π → ∀ p ∈ π.support, (∀ c, p.1 = some c → Fit c.2) ∧ ∀ d, v.closed = some d → p.1.map (·.2) = d.1
  last : v.last ≠ none → v.released ∧ ∃ e ω c s, v.tossed = some (e, ω) ∧ v.closed = some (some c, True) ∧
    (∀ i ∈ T.crew v.team, v.scored i = some c) ∧ v.shown = some s
/-- The mass of the toss. -/
def tossMass : ℝ≥0∞ := v.tossed.elim 1 fun t => T.toss v.team t.2
/-- The mass of the 64 values. -/
def values : ℝ≥0∞ := if v.closed = none then 1 else (Fintype.card (Fin 64 → Out) : ℝ≥0∞)⁻¹
/-- The mass of the images, were they uniform. -/
def flat : ℝ≥0∞ := ∏ i ∈ T.crew v.team, (v.images i).elim 1 inside

variable {k ball v}
theorem ok_new (A : T.Team) : Ok k ball ({ team := A } : T.View) := by
  constructor <;> simp
/-- Once the value is shown, the whole crew has opened. -/
theorem Ok.opened (h : v.Ok k ball) (hs : v.shown ≠ none) {i} (hi : i ∈ T.crew v.team) : v.images i ≠ none := by
  obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.1 (h.shown hs i hi)
  exact (h.score i c hc).1
theorem Ok.draw_shown (h : v.Ok k ball) {i tw} (hx : v.Allows (.draw i tw)) : v.shown = none :=
  by_contra fun hs => h.opened hs hx.1 hx.2
theorem Ok.last_shown (h : v.Ok k ball) {i tw msg shift} (hx : v.Allows (.last i tw msg shift)) : v.shown = none :=
  by_contra fun hs => h.opened hs hx.1 hx.2.1
theorem Ok.last_plan (h : v.Ok k ball) {i tw msg shift} (hx : v.Allows (.last i tw msg shift)) : v.plan = some (T.picks k ball) := by
  obtain ⟨π, e⟩ := Option.ne_none_iff_exists'.1 fun e => h.early hx.2.2.1 e (h.last_shown hx)
  rw [e, h.fresh hx.2.2.2 π e]
theorem Ok.score_shown (h : v.Ok k ball) {i c} (hx : v.Allows (.score i c)) : v.shown = none :=
  by_contra fun hs => h.shown hs i (h.crew i hx.1) hx.2.1
theorem Ok.toss_plan (h : v.Ok k ball) {e} (hx : v.Allows (.toss e)) : v.plan = none :=
  by_contra fun a => h.toss a hx.1
/-- After a release no call is allowed. -/
theorem Ok.last_none (h : v.Ok k ball) {x : T.Act} (hx : v.Allows x) : v.last = none := by
  by_contra a
  obtain ⟨r, e, ω, c, s, h1, h2, h3, h4⟩ := h.last a
  have hs : v.shown ≠ none := by simp [h4]
  cases x with
  | start => exact hx
  | toss => simpa [h1] using hx.1
  | draw => exact hs (h.draw_shown hx)
  | last => exact hs (h.last_shown hx)
  | score => exact hs (h.score_shown hx)
  | release => exact hx.1 r
theorem Ok.move_score (h : v.Ok k ball) {i c} (hx : v.Allows (.score i c)) (o : Option ℤ)
    (ho : o ≠ none → v.Others i (v.scored · ≠ none)) : (v.move k ball (.score i c) o).Ok k ball := by
  have e := h.score_shown hx
  refine { h with score := fun j d hj => ?_, shown := fun a j hj => ?_, early := fun a b => absurd e (h.early a b),
                  last := fun a => absurd (h.last_none hx) a }
  · by_cases q : j = i
    · subst q; obtain rfl : c = d := by simpa [View.move] using hj
      exact ⟨hx.1, hx.2.2⟩
    · exact h.score j d (by simpa [View.move, q] using hj)
  · by_cases q : j = i
    · subst q; simp [View.move]
    · simpa [View.move, q] using ho (by simpa [View.move, e] using a) j hj q
theorem Ok.move (h : v.Ok k ball) {x : T.Act} (hx : v.Allows x) (s : x.Sample) (hs : v.Legal x s) : (v.move k ball x s).Ok k ball := by
  have l := h.last_none hx
  have tw {i : T.Member} {t w} (j) : update v.twists i (some t) j = none ↔ update v.images i (some w) j = none := by
    by_cases q : j = i
    · subst q; simp
    · simpa [q] using h.twist j
  have cr {i : T.Member} {w} (hi : i ∈ T.crew v.team) (j) (a : update v.images i (some w) j ≠ none) : j ∈ T.crew v.team := by
    by_cases q : j = i
    · exact q ▸ hi
    · exact h.crew j (by simpa [q] using a)
  have sc {i : T.Member} {w} (j c) (a : v.scored j = some c) : update v.images i (some w) j ≠ none ∧ Fit c := by
    refine ⟨?_, (h.score j c a).2⟩
    by_cases q : j = i
    · subst q; simp
    · simpa [q] using (h.score j c a).1
  cases x with
  | start => exact h
  | toss e =>
    refine { h with close := fun a => absurd hx.2 a, toss := fun _ => Option.some_ne_none _, early := fun _ a b => ?_,
                    fresh := fun _ π a => ?_, plan := fun π a p hp => ⟨fun c => ?_, fun d b => ?_⟩, last := fun a => absurd l a }
    · simp [View.move, show v.shown = none from b] at a
    · simp only [View.move] at a; split_ifs at a; exact (Option.some.inj a).symm
    · simp only [View.move] at a; split_ifs at a; exact picks_fit k ball (Option.some.inj a ▸ hp)
    · exact absurd (hx.2.symm.trans b) (Option.some_ne_none _).symm
  | draw i t => exact { h with twist := tw, crew := cr hx.1, score := sc, last := fun a => absurd l a }
  | last i t msg shift =>
    refine { h with twist := tw, crew := cr hx.1, score := sc, close := fun _ => Option.some_ne_none _, fit := fun c b a => ?_,
                    toss := fun _ => hx.2.2.1, early := fun _ a => absurd a (Option.some_ne_none _),
                    fresh := fun a => absurd a (Option.some_ne_none _), plan := fun π a p hp => ?_, last := fun a => absurd l a }
    · obtain ⟨p, e, rfl⟩ := Option.map_eq_some_iff.1 (congrArg Prod.fst (Option.some.inj a))
      exact (picked_some _ _ _ e).2
    · have e := replan_pick k ball _ _ (Option.some.inj a ▸ hp)
      exact ⟨fun c b => (picked_some _ _ _ (e.symm.trans b)).2, fun d b => by rw [e, ← Option.some.inj b]⟩
  | score i c => exact h.move_score hx s hs.1
  | release π =>
    obtain ⟨-, e, ω, c, s, h1, h2, h3, h4, -⟩ := hx
    exact { h with last := fun _ => ⟨trivial, e, ω, c, s, h1, h2, h3, h4⟩ }
/-- A score with no value keeps `Ok`, also where it is the last one. -/
theorem Ok.move_none (h : v.Ok k ball) {i c} (hx : v.Allows (.score i c)) : (v.move k ball (.score i c) none).Ok k ball :=
  h.move_score hx none fun a => absurd rfl a
theorem reply_injective (x : T.Act) : Injective (v.reply k x) := by
  intro s s' e
  cases x with
  | start => rfl
  | toss | draw => exact Option.some.inj (congrArg (·.1.1) e)
  | score => exact congrArg (·.1.1) e
  | release => exact congrArg (·.2) e
  | last i t msg shift =>
    refine Prod.ext (Option.some.inj (congrArg (·.1.1) e)) (funext fun j => ?_)
    have := congrArg (·.1.2) e
    simp only [reply, writes, List.cons.injEq, Prod.mk.injEq, List.ofFn_inj, true_and, and_true] at this
    exact congrArg Prod.snd (congrFun this j)
theorem move_team (x : T.Act) (s : x.Sample) : (v.move k ball x s).team = v.team := by cases x <;> rfl

theorem after_toss (e) (F) : v.after k ball (.toss e) F = ∑' ω : T.Toss, F (v.reply k (.toss e) ω) (v.move k ball (.toss e) ω) :=
  tsum_congr fun _ => if_pos trivial
theorem after_draw (i tw) (F) :
    v.after k ball (.draw i tw) F = ∑' w : Common.Vec 6 Fq, F (v.reply k (.draw i tw) w) (v.move k ball (.draw i tw) w) :=
  tsum_congr fun _ => if_pos trivial
theorem after_last (i tw msg shift) (F) : v.after k ball (.last i tw msg shift) F =
    ∑' w, ∑' y, F (v.reply k (.last i tw msg shift) (w, y)) (v.move k ball (.last i tw msg shift) (w, y)) :=
  (tsum_congr fun _ => if_pos trivial).trans ENNReal.tsum_prod'
theorem after_score_last {i} (c) (F) (h : v.Others i (v.scored · ≠ none)) : v.after k ball (.score i c) F =
    ∑' s : ℤ, F (v.reply k (.score i c) (some s)) (v.move k ball (.score i c) (some s)) := by
  rw [after, ← (Option.some_injective ℤ).tsum_eq]
  · exact tsum_congr fun s => if_pos (iff_of_true (Option.some_ne_none _) h)
  · rintro (_ | s) a
    · exact absurd (if_neg fun l : Legal v (.score i c) none => l.2 h rfl) a
    · exact ⟨s, rfl⟩
theorem after_score_other {i} (c) (F) (h : ¬ v.Others i (v.scored · ≠ none)) :
    v.after k ball (.score i c) F = F (v.reply k (.score i c) none) (v.move k ball (.score i c) none) := by
  rw [after, tsum_eq_single none fun s hs => if_neg fun l : Legal v (.score i c) s => h (l.1 hs)]
  exact if_pos (iff_of_false (fun a => a rfl) h)
theorem after_release (π) (F) :
    v.after k ball (.release π) F = ∑' e : (T.Member → Pair) × Prop, F (v.reply k (.release π) e) (v.move k ball (.release π) e) :=
  tsum_congr fun _ => if_pos trivial
theorem after_mono {x : T.Act} {F G : x.Full → T.View → ℝ≥0∞}
    (h : ∀ s, v.Legal x s → F (v.reply k x s) (v.move k ball x s) ≤ G (v.reply k x s) (v.move k ball x s)) :
    v.after k ball x F ≤ v.after k ball x G :=
  ENNReal.tsum_le_tsum fun s => by split_ifs with l; exacts [h s l, le_rfl]
theorem after_mul (x : T.Act) (c : ℝ≥0∞) (F : x.Full → T.View → ℝ≥0∞) :
    v.after k ball x (fun r w => c * F r w) = c * v.after k ball x F := by
  simp only [after, ← ENNReal.tsum_mul_left, mul_ite, mul_zero]
/-- An image that is shown multiplies the flat mass by its own. -/
theorem flat_update {i} (hi : i ∈ T.crew v.team) (h : v.images i = none) (w : Common.Vec 6 Fq) {v' : T.View} (ht : v'.team = v.team)
    (e : v'.images = update v.images i (some w)) : v'.flat = v.flat * inside w := by
  rw [flat, flat, ht, e, ← mul_prod_erase _ _ hi, ← mul_prod_erase _ _ hi, update_self, h, mul_comm]
  simp only [Option.elim, one_mul]
  congr 1
  exact prod_congr rfl fun j hj => by rw [update_of_ne (ne_of_mem_erase hj)]
end View

/-- `Λ g` is a weighted sum of `g` over states with the visible part `z`. -/
def Weighs {σ : Type} (seen : σ → T.Seen) (z : T.Seen) (Λ : (σ → ℝ≥0∞) → ℝ≥0∞) : Prop :=
  ∃ (H : Type) (w : H → ℝ≥0∞) (f : H → σ), (∀ a, seen (f a) = z) ∧ ∀ g, Λ g = ∑' a, w a * g (f a)
namespace Weighs
variable {σ : Type} {seen : σ → T.Seen} {z : T.Seen} {Λ : (σ → ℝ≥0∞) → ℝ≥0∞} (h : Weighs seen z Λ)
include h
theorem mono {g g' : σ → ℝ≥0∞} (le : ∀ s, seen s = z → g s ≤ g' s) : Λ g ≤ Λ g' := by
  obtain ⟨H, w, f, e, h⟩ := h
  rw [h, h]; exact ENNReal.tsum_le_tsum fun a => mul_le_mul_right (le _ (e a)) _
theorem congr {g g' : σ → ℝ≥0∞} (e : ∀ s, seen s = z → g s = g' s) : Λ g = Λ g' :=
  (h.mono fun s hs => (e s hs).le).antisymm (h.mono fun s hs => (e s hs).ge)
theorem tsum {ι : Type} (g : ι → σ → ℝ≥0∞) : Λ (fun s => ∑' i, g i s) = ∑' i, Λ (g i) := by
  obtain ⟨H, w, f, -, h⟩ := h
  simp only [h, ← ENNReal.tsum_mul_left]; exact ENNReal.tsum_comm
theorem mul (c : ℝ≥0∞) (g : σ → ℝ≥0∞) : Λ (fun s => c * g s) = c * Λ g := by
  obtain ⟨H, w, f, -, h⟩ := h
  simp only [h, ← ENNReal.tsum_mul_left, mul_left_comm]
theorem zero : Λ (fun _ => 0) = 0 := by simpa using h.mul 0 fun _ => 0
theorem sum {ι : Type} (S : Finset ι) (g : ι → σ → ℝ≥0∞) : Λ (fun s => ∑ i ∈ S, g i s) = ∑ i ∈ S, Λ (g i) := by
  obtain ⟨H, w, f, -, h⟩ := h
  simp only [h, mul_sum]; exact Summable.tsum_finsetSum fun _ _ => ENNReal.summable
theorem points (g : σ → ℝ≥0∞) : ∑' t, Λ (fun s => ind (s = t)) * g t = Λ g := by
  simp only [mul_comm _ (g _), ← h.mul, ← h.tsum]
  refine congrArg Λ (funext fun s => ?_)
  rw [tsum_eq_single s fun t ht => by rw [ind_neg (Ne.symm ht), mul_zero], ind_pos rfl, mul_one]
end Weighs
end JointTest.Test
