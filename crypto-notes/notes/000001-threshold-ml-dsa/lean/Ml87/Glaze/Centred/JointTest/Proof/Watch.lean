import Ml87.Glaze.Centred.JointTest.Proof.RealStep
import Ml87.Glaze.Centred.JointTest.Proof.RealMass
-- A copy of `Glaze.Centred.JointTest.Proof.Watch` at the constants of ML-DSA-87.
/-! # A potential for the failure of one signer -/
noncomputable section
namespace JointTest.Test.View
open Common Common.KeyOnly Common.Ladder Common.Ladder.Inter Function Classical Proof Units
open Finset hiding image
open scoped ENNReal
variable {T : Test} {good : T.Known → Key → Prop} {n : Figures} {κ : T.Known} {k : Key} {ball : Dig → Out} {v : T.View}

theorem real_mono {g g' : T.Slot → ℝ≥0∞} (h : ∀ l b, g (v.slot l b) ≤ g' (v.slot l b)) : v.real κ k g ≤ v.real κ k g' :=
  mul_le_mul_right (ENNReal.tsum_le_tsum fun l => mul_le_mul_right (ENNReal.tsum_le_tsum fun b => mul_le_mul_right (h l b) _) _) _
/-- The weight of a failure of one signer. -/
theorem loc_fail (h : v.Ok k ball) (i : T.Member) (P : T.Twist → Prop) {B : ℝ≥0∞}
    (hB : ∀ tw c w, v.scored i = some c → P tw → T.failing κ k v.team i tw c w ≤ inside w * B) :
    ∑' l, v.loc κ k i l * ind (∃ m, l.2 = some (m, true) ∧ ∀ t, l.1 = some t → P t.1) ≤ (v.images i).elim 1 inside * B := by
  simp only [loc, mul_assoc]
  change mean (T.locLaw κ k v.team i _ _) _ ≤ _
  cases a : v.twists i with
  | none => rw [locLaw, show mean (pure _) _ = _ from mean_pure ..]; simp [ind]
  | some tw => cases c : v.scored i with
    | none => rw [locLaw, KeyOnly.mean_map']; exact mean_le _ fun d _ => by simp [ind]
    | some c' =>
      obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.1 (h.score i c' c).1
      by_cases p : P tw
      · rw [hw]
        refine le_trans (le_of_eq ?_) (hB tw c' w c p)
        rw [failing, ← mean_ind_eq, locLaw, mean_bind]
        erw [mean_bind]
        refine mean_congr _ fun d _ => ?_
        rw [KeyOnly.mean_map']
        erw [mean_bind]
        refine mean_congr _ fun m _ => ?_
        erw [mean_pure]
        rw [← ind_and]
        obtain ⟨m, b⟩ := m
        exact ind_congr (by simp [p])
      · rw [locLaw, mean_bind]
        refine mean_le _ fun d _ => ?_
        rw [KeyOnly.mean_map']
        exact mean_le _ fun m _ => by simp [ind, p]

variable (κ k) (i : T.Member) (E : T.Slot → Prop) (G : Option (T.Entries × T.Toss) → Option (Option Chal × Prop) → ℝ≥0∞)
/-- The masses of the images, with the uniform one for the signer `i`. -/
def rest (v : T.View) : ℝ≥0∞ := ∏ j ∈ T.crew v.team, if j = i then (v.images j).elim 1 inside else
  (v.twists j).elim 1 fun tw => (T.draw κ k v.team j tw).map (image k.1.2 ·.2) ((v.images j).getD 0)
/-- The potential before the value is shown. -/
def pre (v : T.View) : ℝ≥0∞ := v.tossMass * v.values * rest κ k i v * G v.tossed v.closed
/-- The potential. -/
def watch (v : T.View) : ℝ≥0∞ := if v.shown = none then pre κ k i G v else v.real κ k fun s => ind (E s)
variable {κ k i E G}

theorem cover_of (h : v.Ok k ball) (hs : v.shown = none) (hi : i ∈ T.crew v.team) (P : T.Twist → Prop)
    (hE : ∀ s, s.toSeen = v.toSeen → E s → ∃ m, s.scores i = some (m, true) ∧ ∀ t, s.drawn i = some t → P t.1)
    (hB : ∀ tw c w, v.scored i = some c → P tw → T.failing κ k v.team i tw c w ≤ inside w * G v.tossed v.closed) :
    v.real κ k (fun s => ind (E s)) ≤ pre κ k i G v := by
  refine ((v.real_weighs κ k).mono fun s hs => ind_mono (hE s hs)).trans ?_
  refine (real_one h hs hi fun l => ind (∃ m, l.2 = some (m, true) ∧ ∀ t, l.1 = some t → P t.1)).trans_le ?_
  refine (mul_le_mul_right (loc_fail h i P hB) _).trans_eq ?_
  rw [pre, rest, ← mul_prod_erase _ _ hi, if_pos rfl, prod_congr rfl fun j hj => (mass_eq h j).trans
    (if_neg (ne_of_mem_erase hj)).symm]
  ring
theorem rest_open (h : v.Ok k ball) {j tw w} (hj : j ∈ T.crew v.team) (e : v.images j = none) {v' : T.View} (ht : v'.team = v.team)
    (hi : v'.images = update v.images j (some w)) (hw : v'.twists = update v.twists j (some tw)) :
    rest κ k i v' = rest κ k i v * (if j = i then inside else (T.draw κ k v.team j tw).map (image k.1.2 ·.2)) w := by
  rw [rest, rest, ht, hi, hw, ← mul_prod_erase _ _ hj, ← mul_prod_erase _ _ hj, update_self, update_self, e, (h.twist j).2 e,
    prod_congr rfl fun l hl => by rw [update_of_ne (ne_of_mem_erase hl), update_of_ne (ne_of_mem_erase hl)]]
  split_ifs <;> simp only [Option.elim, Option.getD, one_mul, mul_comm]

theorem watch_fall (meets : T.Meets good n) (hk : good κ k) (h : v.Ok k ball) {x : T.Act} (hx : v.Allows x)
    (cover : ∀ w : T.View, w.Ok k ball → w.shown = none → w.team = v.team → w.real κ k (fun s => ind (E s)) ≤ pre κ k i G w)
    (blind : ∀ (s : T.Slot) o b, E { s with shown := o, plain := b } ↔ E s)
    (late : ∀ (s : T.Slot) t, s.closed = none → E { s with tossed := t } → E s)
    (done : ∀ s : T.Slot, E { s with released := True } → E s)
    (gt : ∀ e, ∑' ω, T.toss v.team ω * G (some (e, ω)) none ≤ G none none)
    (gl : ∀ t shift b (ρ : PMF (Common.Vec 8 Fq)), RatioLe (.ofReal n.k) ρ inside → ∑' w, ∑' y, ρ w *
      (Fintype.card (Fin 64 → Out) : ℝ≥0∞)⁻¹ * G (some t) (some ((T.picked ball v.team k.pub (cellsAt (T.rules v.team).ten w + shift) y).map (·.2), b)) ≤
        G (some t) none) :
    v.after k ball x (fun _ => watch κ k i E G) ≤ watch κ k i E G v := by
  have flat {j} (hj : j ∈ T.crew v.team) (tw) :
      RatioLe (.ofReal n.k) (if j = i then inside else (T.draw κ k v.team j tw).map (image k.1.2 ·.2)) inside := by
    split_ifs
    · exact fun w => le_mul_of_one_le_left' (ENNReal.one_le_ofReal.2 meets.ranges.1)
    · exact meets.flat κ k hk _ j hj tw
  by_cases hs : v.shown = none
  · rw [watch, if_pos hs]
    cases x with
    | start A => exact hx.elim
    | toss e =>
      rw [after_toss, pre, hx.1, hx.2]
      refine le_trans (le_of_eq ?_) (mul_le_mul_right (gt e) _)
      rw [← ENNReal.tsum_mul_left]
      refine tsum_congr fun ω => (if_pos hs).trans ?_
      show T.toss v.team ω * v.values * rest κ k i v * G (some (e, ω)) v.closed = _
      rw [hx.2, tossMass, hx.1, Option.elim]
      ring
    | draw j tw =>
      rw [after_draw]
      refine le_of_eq ((tsum_congr fun w => (if_pos hs).trans ?_).trans ((ENNReal.tsum_mul_left (a := pre κ k i G v)
        (f := (if j = i then inside else (T.draw κ k v.team j tw).map (image k.1.2 ·.2) : PMF _))).trans (by rw [PMF.tsum_coe, mul_one])))
      show v.tossMass * v.values * rest κ k i _ * G v.tossed v.closed = _
      rw [rest_open (v' := v.move k ball (.draw j tw) w) h hx.1 hx.2 rfl rfl rfl, pre]
      ring
    | last j tw msg shift =>
      obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.1 hx.2.2.1
      rw [after_last, pre, ht, hx.2.2.2]
      refine le_trans (le_of_eq ?_) (mul_le_mul_right (gl t shift (v.Others j (v.images · ≠ none)) _ (flat hx.1 tw)) _)
      simp only [← ENNReal.tsum_mul_left]
      refine tsum_congr fun w => tsum_congr fun y => (if_pos hs).trans ?_
      show v.tossMass * (Fintype.card (Fin 64 → Out) : ℝ≥0∞)⁻¹ * rest κ k i _ * G v.tossed (some (Option.map _ (T.picked ..), _)) = _
      rw [rest_open (v' := v.move k ball (.last j tw msg shift) (w, y)) h hx.1 hx.2.1 rfl rfl rfl, values, if_pos hx.2.2.2, ht]
      ring
    | score j c =>
      by_cases o : v.Others j (v.scored · ≠ none)
      · rw [after_score_last c _ o]
        have ok := h.move_none hx
        exact ((tsum_congr fun s => if_neg (Option.some_ne_none s)).trans (real_shown (v := v.move k ball (.score j c) none)
          (g := fun s => ind (E s)) hs (h.last_none hx) fun s o b => ind_congr (blind s o b))).le.trans
          (cover (v.move k ball (.score j c) none) ok hs rfl)
      · rw [after_score_other c _ o]
        exact (if_pos hs).le
    | release π => obtain ⟨-, e, ω, c, s, -, -, -, a, -⟩ := hx; rw [hs] at a; cases a
  · have step := real_step (κ := κ) h hx fun r => ind (E r.2)
    rw [watch, if_neg hs]
    cases x with
    | start A => exact hx.elim
    | draw j tw => exact absurd (h.draw_shown hx) hs
    | last j tw msg shift => exact absurd (h.last_shown hx) hs
    | score j c => exact absurd (h.score_shown hx) hs
    | toss e =>
      refine (after_mono fun s _ => (if_neg hs).le).trans (step.ge.trans ((v.real_weighs κ k).mono fun s e => ?_))
      rw [realStep, KeyOnly.mean_map']
      exact mean_le _ fun ω _ => ind_mono (late s _ ((congrArg (·.closed) e).trans hx.2))
    | release π =>
      refine (after_mono fun s _ => (if_neg hs).le).trans (step.ge.trans ((v.real_weighs κ k).mono fun s e => ?_))
      rw [realStep]
      exact (mean_pure ..).le.trans (ind_mono (done s))
end JointTest.Test.View
