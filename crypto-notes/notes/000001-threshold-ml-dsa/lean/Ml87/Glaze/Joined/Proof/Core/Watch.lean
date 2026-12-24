import Ml87.Glaze.Joined.Proof.Core.RealStep
import Ml87.Glaze.Joined.Proof.Core.RealMass
-- A copy of `Glaze.Joined.Proof.Core.Watch` at the constants of ML-DSA-87.
/-! # A potential for the failure of one signer -/
noncomputable section
namespace Glaze.Game.Joined.Test.View
open Common Common.KeyOnly Common.Ladder.Inter Function Classical JointTest Core Units
open Finset hiding image
open scoped ENNReal
variable {T : Test} {κ : T.Known} {k : Key} {ball : Dig → Out} {A : T.Team} {mk : T.Slot → Prop} {v : T.View} {p : T.Head} {n : ℕ} {done : Prop}
variable {good : T.Known → Key → Prop} {F : Figures}
attribute [local irreducible] writes picked givenPick picks replan
theorem real_mono {g g' : T.Slot → ℝ≥0∞} (h : ∀ l b, g (v.slot A l b) ≤ g' (v.slot A l b)) : v.real κ k A mk g ≤ v.real κ k A mk g' :=
  mul_le_mul_right (ENNReal.tsum_le_tsum fun l => mul_le_mul_right (ENNReal.tsum_le_tsum fun b => mul_le_mul_right (h l b) _) _) _
/-- The weight of a failure of one signer. -/
theorem loc_fail (h : v.Ok k ball A done) (i : T.Member) (P : T.Twist → Prop) {B : ℝ≥0∞}
    (hB : ∀ tw c w, v.scored i = some c → P tw → T.failing κ k A i tw c w ≤ inside w * B) :
    ∑' l, v.loc κ k A i l * ind (∃ m, l.2 = some (m, true) ∧ ∀ t, l.1 = some t → P t.1) ≤ (v.images i).elim 1 inside * B := by
  simp only [loc, mul_assoc]
  change mean (T.locLaw κ k A i _ _) _ ≤ _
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

variable (κ k A mk) (i : T.Member) (E : T.Slot → Prop) (G : Option (Option Chal × Prop) → ℝ≥0∞)
/-- The masses of the images, with the uniform one for the signer `i`. -/
def rest (v : T.View) : ℝ≥0∞ := ∏ j ∈ T.crew A, if j = i then (v.images j).elim 1 inside else
  (v.twists j).elim 1 fun tw => (T.draw κ k A j tw).map (image k.1.2 ·.2) ((v.images j).getD 0)
/-- The potential before the value is shown. -/
def pre (v : T.View) : ℝ≥0∞ := v.values * rest κ k A i v * G v.closed
/-- The potential. -/
def watch (v : T.View) : ℝ≥0∞ := if v.shown = none then pre κ k A i G v else v.real κ k A mk fun s => ind (E s)
variable {κ k A mk i E G}

theorem cover_of (h : v.Ok k ball A done) (hs : v.shown = none) (hi : i ∈ T.crew A) (P : T.Twist → Prop)
    (hE : ∀ s, s.toShot = v.toShot → E s → ∃ m, s.scores i = some (m, true) ∧ ∀ t, s.drawn i = some t → P t.1)
    (hB : ∀ tw c w, v.scored i = some c → P tw → T.failing κ k A i tw c w ≤ inside w * G v.closed) :
    v.real κ k A mk (fun s => ind (E s)) ≤ pre κ k A i G v := by
  refine ((v.real_sums κ k A mk).mono fun s hs => ind_mono (hE s hs)).trans ?_
  refine (real_one h hs hi fun l => ind (∃ m, l.2 = some (m, true) ∧ ∀ t, l.1 = some t → P t.1)).trans_le ?_
  refine (mul_le_mul_right (loc_fail h i P hB) _).trans_eq ?_
  rw [pre, rest, ← mul_prod_erase _ _ hi, if_pos rfl, prod_congr rfl fun j hj => (mass_eq h j).trans
    (if_neg (ne_of_mem_erase hj)).symm]
  ring
theorem rest_open (h : v.Ok k ball A done) {j tw w} (hj : j ∈ T.crew A) (e : v.images j = none) {v' : T.View}
    (hi : v'.images = update v.images j (some w)) (hw : v'.twists = update v.twists j (some tw)) :
    rest κ k A i v' = rest κ k A i v * (if j = i then inside else (T.draw κ k A j tw).map (image k.1.2 ·.2)) w := by
  rw [rest, rest, hi, hw, ← mul_prod_erase _ _ hj, ← mul_prod_erase _ _ hj, update_self, update_self, e, (h.twist j).2 e,
    prod_congr rfl fun l hl => by rw [update_of_ne (ne_of_mem_erase hl), update_of_ne (ne_of_mem_erase hl)]]
  split_ifs <;> simp only [Option.elim, Option.getD, one_mul, mul_comm]

theorem watch_fall (meets : T.Meets good F) (hk : good κ k) (h : v.Ok k ball p.team p.released) {x : T.Act} (hx : p.Allows n v.toShot x)
    (cover : ∀ w : T.View, w.Ok k ball p.team False → w.shown = none → w.real κ k p.team mk (fun s => ind (E s)) ≤ pre κ k p.team i G w)
    (blind : ∀ (s : T.Slot) o b, E { s with shown := o, plain := b } ↔ E s)
    (gl : ∀ shift b (ρ : PMF (Common.Vec 8 Fq)), RatioLe (.ofReal F.k) ρ inside → ∑' w, ∑' y, ρ w *
      (Fintype.card (Fin 1024 → Out) : ℝ≥0∞)⁻¹ * G (some ((T.picked ball p.team k.pub (cells w + shift) y).map (·.2), b)) ≤ G none) :
    v.after k ball p.team x (fun _ => watch κ k p.team mk i E G) ≤ watch κ k p.team mk i E G v := by
  have flat {j} (hj : j ∈ T.crew p.team) (tw) :
      RatioLe (.ofReal F.k) (if j = i then inside else (T.draw κ k p.team j tw).map (image k.1.2 ·.2)) inside := by
    split_ifs
    · exact fun w => le_mul_of_one_le_left' (ENNReal.one_le_ofReal.2 meets.ranges.1)
    · exact meets.flat κ k hk _ j hj tw
  by_cases hs : v.shown = none
  · rw [watch, if_pos hs]
    cases x with
    | draw j tw =>
      rw [after_draw]
      refine le_of_eq ((tsum_congr fun w => (if_pos hs).trans ?_).trans ((ENNReal.tsum_mul_left (a := pre κ k p.team i G v)
        (f := (if j = i then inside else (T.draw κ k p.team j tw).map (image k.1.2 ·.2) : PMF _))).trans (by rw [PMF.tsum_coe, mul_one])))
      show v.values * rest κ k p.team i _ * G v.closed = _
      rw [rest_open (v' := v.move k ball p.team (.draw j tw) w) h hx.1 hx.2 rfl rfl, pre]
      ring
    | last j tw msg shift =>
      rw [after_last, pre, hx.2.2]
      refine le_trans (le_of_eq ?_) (mul_le_mul_right (gl shift (T.Others p.team j (v.images · ≠ none)) _ (flat hx.1 tw)) _)
      simp only [← ENNReal.tsum_mul_left]
      refine tsum_congr fun w => tsum_congr fun y => (if_pos hs).trans ?_
      rw [pre, rest_open (v' := v.move k ball p.team (.last j tw msg shift) (w, y)) h hx.1 hx.2.1 rfl rfl, values, values, if_pos hx.2.2, if_neg (by simp [move])]
      simp only [move]
      ring
    | score j c =>
      by_cases o : T.Others p.team j (v.scored · ≠ none)
      · rw [after_score_last c _ o]
        exact ((tsum_congr fun s => if_neg (Option.some_ne_none s)).trans (real_shown (v := v.move k ball p.team (.score j c) none)
          (g := fun s => ind (E s)) hs (h.last_none hx) fun s o b => ind_congr (blind s o b))).le.trans (cover _ (h.move_none hx) hs)
      · rw [after_score_other c _ o]
        exact (if_pos hs).le
    | release π => obtain ⟨-, c, s, -, -, a, -⟩ := hx; rw [hs] at a; cases a
  · have step := real_step (κ := κ) (mk := mk) h hx fun r => ind (E r.2)
    rw [watch, if_neg hs]
    cases x with
    | release π =>
      refine (after_mono fun s _ => (if_neg hs).le).trans (step.ge.trans ((v.real_sums κ k p.team mk).mono fun s e => ?_))
      rw [realStep]
      exact (mean_pure ..).le
    | _ => exact absurd (h.unshown hx Bool.false_ne_true) hs
end Glaze.Game.Joined.Test.View
