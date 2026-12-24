import Ml87.Pingo.Proof.Core.ViewRules
import Ml87.Pingo.Proof.Core.RealMass
-- A copy of `Ml87.Glaze.JointTest.Proof.RealTail` with the bits of a cell free.
/-! # A release outside the safe case is rare -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Ml87.Pingo.Test.View
open _root_.JointTest hiding Test Rules cells summed Forges ForgerCalls CellsUniform
open Common Common.KeyOnly Common.Ladder Common.Ladder.Inter Function Classical Ml87.Pingo.Proof _root_.JointTest.Units
open _root_.JointTest.Proof hiding high_injective high_rare pick_fit pick_none pick_first inside_cells inside_low fixed_picking picked_some picked_none cellsUniform card_cell cells_uniform cell_high
open Finset hiding image
open scoped ENNReal
variable {T : Test} [T.Sized] {good : T.Known → Key → Prop} {n : Figures} {κ : T.Known} {k : Key} {ball : Dig → Out}

/-- The test can pass outside the safe case. -/
def Risky (A : T.Team) (t : T.Entries × T.Toss) (c : Chal) (x : ℤ × Bool) : Prop :=
  (∃ π, T.passes A t.1 t.2 c x.1 π) ∧ ¬ (x.2 ∧ T.safe A t.1 t.2 c x.1)
/-- Its chance, on the value `o` if one is shown. -/
def risk (A : T.Team) (t : T.Entries × T.Toss) (o : Option ℤ) (c : Chal) : ℝ≥0∞ :=
  mean (T.total A) fun x => ind (∀ s, o = some s → s = x.1) * ind (Risky A t c x)
variable (k ball) in
/-- The chance over what the view does not show yet. -/
def ahead' (ε : ℝ≥0∞) (v : T.View) : ℝ≥0∞ :=
  v.closed.elim (if v.shown = none then v.tossed.elim ε fun t => mean (T.picks k ball v.team) fun p =>
      (p.1.map (·.2)).elim 0 (risk v.team t none) else 0)
    fun d => v.tossed.elim 0 fun t => d.1.elim 0 (risk v.team t v.shown)
variable (k ball) in
/-- The potential. -/
def tailPot (K ε : ℝ≥0∞) (v : T.View) : ℝ≥0∞ :=
  if v.last = none then K * v.flat * v.values * v.tossMass * ahead' k ball ε v else 0

theorem risk_sum (A : T.Team) (t c) : ∑' s, risk A t (some s) c = risk A t none c := by
  simp only [risk, mean]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun x => ?_
  rw [tsum_eq_single x.1 fun s hs => by rw [ind_neg fun a => hs (a s rfl), zero_mul, mul_zero],
    ind_pos (p := ∀ _, some _ = _ → _) (by simp), ind_pos (p := ∀ _, none = _ → _) (by simp)]
theorem risk_some (A : T.Team) (t c s) : ∑' b, T.total A (s, b) * ind (Risky A t c (s, b)) ≤ risk A t (some s) c := by
  rw [risk, mean, ENNReal.tsum_prod']
  refine le_trans (le_of_eq (tsum_congr fun b => ?_)) (le_of_eq_of_le (by rfl) (ENNReal.le_tsum s))
  rw [ind_pos (p := ∀ _, _ → _) (by simp), one_mul]

theorem tail_fall (meets : T.Meets good n) (hk : good κ k) (v : T.View) (x : T.Act) (h : v.Ok k ball) (hx : v.Allows x) :
    v.after k ball x (fun r w => if r.2.2 then w.real κ k fun _ => 1 else tailPot k ball (.ofReal n.k ^ n.h) (.ofReal n.tail) w) ≤
      tailPot k ball (.ofReal n.k ^ n.h) (.ofReal n.tail) v := by
  have hl := h.last_none hx
  set K := ENNReal.ofReal n.k ^ n.h
  set ε := ENNReal.ofReal n.tail
  have now : tailPot k ball K ε v = K * v.flat * v.values * v.tossMass * ahead' k ball ε v := if_pos hl
  rw [now]
  cases x with
  | start A => exact hx.elim
  | toss e =>
    have next (ω) : tailPot k ball K ε (v.move k ball (.toss e) ω) = K * v.flat * v.values * (T.toss v.team ω *
        if v.shown = none then mean (T.picks k ball v.team) fun p => (p.1.map (·.2)).elim 0 (risk v.team (e, ω) none) else 0) := by
      rw [tailPot, if_pos (by exact hl), mul_assoc (K * _ * _)]
      refine congrArg _ (congrArg _ ?_)
      simp only [ahead', move, hx.2, Option.elim_none, Option.elim_some]
    rw [after_toss, tsum_congr fun ω => (if_neg (by exact id)).trans (next ω), ENNReal.tsum_mul_left, tossMass, ahead', hx.1, hx.2,
      Option.elim_none, Option.elim_none, Option.elim_none, mul_one]
    refine mul_le_mul_right ?_ _
    split_ifs
    · refine (mean_comm ..).trans_le (mean_le _ fun p hp => ?_)
      cases a : p.1 with
      | none => simp
      | some c =>
        refine le_trans (le_of_eq ?_) (meets.tail v.team e c.2 (picks_fit k ball hp a))
        simp [risk, Risky, ind_pos]
    · simp
  | draw i tw =>
    have next (w) : tailPot k ball K ε (v.move k ball (.draw i tw) w) =
        K * v.flat * v.values * v.tossMass * ahead' k ball ε v * inside w := by
      rw [tailPot, if_pos (by exact hl), flat_update (v' := v.move k ball (.draw i tw) w) hx.1 hx.2 w rfl rfl]
      exact (by intros; ring : ∀ a b c d e f : ℝ≥0∞, a * (b * c) * d * e * f = a * b * d * e * f * c) _ _ _ _ _ _
    rw [after_draw, tsum_congr fun w => (if_neg (by exact id)).trans (next w), ENNReal.tsum_mul_left, PMF.tsum_coe, mul_one]
  | last i tw msg shift =>
    obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.1 hx.2.2.1
    have hs := h.last_shown hx
    have next (w y) : tailPot k ball K ε (v.move k ball (.last i tw msg shift) (w, y)) = K * v.flat * v.tossMass *
        (inside w * (Fintype.card (Fin 64 → Out) : ℝ≥0∞)⁻¹ *
          ((T.picked ball v.team k.pub (cells T.bits w + shift) y).map (·.2)).elim 0 (risk v.team t none)) := by
      rw [tailPot, if_pos (by exact hl), 
        flat_update (v' := v.move k ball (.last i tw msg shift) (w, y)) hx.1 hx.2.1 w rfl rfl, values, if_neg (by simp [move])]
      simp only [ahead', move, ht, hs, Option.elim_some, tossMass]
      ring
    rw [after_last, tsum_congr fun w => tsum_congr fun y => (if_neg (by exact id)).trans (next w y)]
    simp only [ENNReal.tsum_mul_left (a := K * v.flat * v.tossMass)]
    rw [← mean_picks k ball shift fun p => (p.1.map (·.2)).elim 0 (risk v.team t none), values, if_pos hx.2.2.2, ahead', hx.2.2.2, ht,
      Option.elim_none, if_pos hs, Option.elim_some, mul_one]
  | score i c =>
    have hs := h.score_shown hx
    have next (o) : tailPot k ball K ε (v.move k ball (.score i c) o) =
        K * v.flat * v.values * v.tossMass * ahead' k ball ε (v.move k ball (.score i c) o) := if_pos hl
    by_cases o : v.Others i (v.scored · ≠ none)
    · rw [after_score_last c _ o, tsum_congr fun s => (if_neg (by exact id)).trans (next (some s)), ENNReal.tsum_mul_left]
      refine mul_le_mul_right ?_ _
      simp only [ahead', move, Option.some_or, hs]
      rcases v.closed with _ | ⟨_ | c, b⟩ <;> cases v.tossed <;> simp [risk_sum]
    · rw [after_score_other c _ o]
      exact ((if_neg (by exact id)).trans (next none)).le
  | release π =>
    obtain ⟨-, e, ω, c, s, ht, hc, -, hs, pass⟩ := id hx
    have step := real_step (κ := κ) h hx fun r => ind r.1.2.2
    refine le_trans (after_mono fun r _ => ?_) (step.ge.trans ?_)
    · by_cases m : r.2
      · rw [if_pos (by exact m)]
        exact (real_weighs κ k _).mono fun _ _ => (ind_pos m).ge
      · rw [if_neg (by exact m), tailPot, if_neg (by simp [move])]; exact zero_le
    refine ((real_weighs κ k v).mono (g' := fun t => ind (Risky v.team (e, ω) c (s, t.plain))) fun t same => ?_).trans
      ((real_plain meets hk h hs hl fun b => ind (Risky v.team (e, ω) c (s, b))).trans (mul_le_mul_right ?_ _))
    · refine (mean_pure ..).trans_le (ind_mono fun ⟨e', ω', c', b, s', a₁, a₂, a₃, a₄⟩ => ⟨⟨π, pass⟩, ?_⟩)
      have same : t.toSeen = v.toSeen := same
      rw [same, ht] at a₁; rw [same, hc] at a₂; rw [same, hs] at a₃; rw [same] at a₄
      cases a₁; cases a₂; cases a₃
      exact a₄
    · rw [ahead', hc, ht, hs]; exact risk_some ..

theorem tail_start (K ε : ℝ≥0∞) (A : T.Team) : tailPot k ball K ε { team := A } = K * ε := by
  have a : flat ({ team := A } : T.View) = 1 := prod_eq_one fun _ _ => rfl
  have b : values ({ team := A } : T.View) = 1 := if_pos rfl
  have c : ahead' k ball ε ({ team := A } : T.View) = ε := by simp only [ahead', Option.elim_none, if_true]
  have d : tossMass ({ team := A } : T.View) = 1 := rfl
  refine (if_pos rfl).trans ?_
  rw [a, b, c, d, mul_one, mul_one, mul_one]
theorem tail_le (meets : T.Meets good n) (hk : good κ k) (u : Prog T.Act Act.Full Unit) :
    faulty (T.realUnit κ k ball) (fun _ r => ¬ r.2.2) u none ≤ .ofReal (n.k ^ n.h * n.tail) := by
  have k0 : 0 ≤ n.k := zero_le_one.trans meets.ranges.1
  have e : ENNReal.ofReal n.k ^ n.h * .ofReal n.tail = .ofReal (n.k ^ n.h * n.tail) := by
    rw [ENNReal.ofReal_mul (pow_nonneg k0 _), ENNReal.ofReal_pow k0]
  refine faulty_view (tailPot k ball (.ofReal n.k ^ n.h) (.ofReal n.tail)) (fun A => ((tail_start ..).trans e).le) (fun v x h hx => ?_) u
  exact tail_fall meets hk v x h hx
end Ml87.Pingo.Test.View
