import Ml87.Pingo.Proof.Core.View
import Ml87.Glaze.Common.Tools.LatticeSum
-- A copy of `Ml87.Glaze.JointTest.Proof.Weights` with the bits of a cell free.
/-! # The weights of the game and of the middle host on a view -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Ml87.Pingo.Test
open _root_.JointTest hiding Test Rules cells summed Forges ForgerCalls CellsUniform
open Common Common.KeyOnly Function Classical Ml87.Pingo.Proof
open _root_.JointTest.Proof hiding high_injective high_rare pick_fit pick_none pick_first inside_cells inside_low fixed_picking picked_some picked_none cellsUniform card_cell cells_uniform cell_high
open Finset hiding image
open scoped ENNReal
variable (T : Test) [T.Sized] (κ : T.Known) (k : Key) (ball : Dig → Out)

/-- The secrets of one signer. -/
abbrev Loc := Option (T.Twist × T.Latent × Pair) × Option (ℤ × Bool)
/-- Their distribution, given the twist of its draw and the challenge of its score. -/
def locLaw (A : T.Team) (i : T.Member) : Option T.Twist → Option Chal → PMF T.Loc
  | none, _ => pure (none, none)
  | some tw, none => (T.draw κ k A i tw).map fun d => (some (tw, d), none)
  | some tw, some c => (T.draw κ k A i tw).bind fun d => (T.score κ k A i d.1 c).map fun n => (some (tw, d), some n)
/-- The planned toss and value, given the pick. -/
def tossLaw (A : T.Team) (e : T.Entries) (p : Option (Dig × Chal)) : PMF (T.Toss × ℤ) :=
  p.elim (do pure (← T.toss A, (← T.total A).1)) fun p => T.tilted A e p.2
variable {T}
/-- What a release shows beside the sum. -/
def Slot.extra (s : T.Slot) : (T.Member → Pair) × Prop :=
  (fun j => if j ∈ T.crew s.team then (s.drawn j).elim 0 (·.2.2) else 0, s.Marked)

namespace View
variable (v : T.View)
/-- The weight of the secrets of one signer. -/
def loc (i : T.Member) (l : T.Loc) : ℝ≥0∞ :=
  T.locLaw κ k v.team i (v.twists i) (v.scored i) l * ind (l.1.map (image k.1.2 ·.2.2) = v.images i)
/-- The state of the game with this view. -/
def slot (l : T.crew v.team → T.Loc) (b : Bool) : T.Slot :=
  { v.toSeen with drawn := fun j => if h : j ∈ T.crew v.team then (l ⟨j, h⟩).1 else none,
                  scores := fun j => if h : j ∈ T.crew v.team then (l ⟨j, h⟩).2 else none, plain := b }
/-- The weight of the coin. -/
def coin (l : T.crew v.team → T.Loc) (b : Bool) : ℝ≥0∞ :=
  v.shown.elim (ind (b = false)) fun s => (T.coin v.team) (s - ∑ i, (l i).2.elim 0 (·.1), b)
/-- The weighted sum over the states of the game. -/
def real (g : T.Slot → ℝ≥0∞) : ℝ≥0∞ :=
  v.tossMass * v.values * ∑' l : T.crew v.team → T.Loc, (∏ i : T.crew v.team, v.loc κ k i (l i)) *
    ∑' b, v.coin l b * ind (∀ e, v.last = some e → (v.slot l b).extra = e) * g (v.slot l b)
/-- The pick, or zero. -/
def chal : Chal := (v.closed.bind (·.1)).getD 0
/-- The distribution of the nonces in the middle host. -/
def cosets : PMF (T.crew v.team → Pair) := T.onCosets κ k v.team v.chal fun i => (v.images i).getD 0
/-- The mass of the released nonces in the middle host. -/
def nonces : ℝ≥0∞ := v.last.elim 1 fun e => ind (¬ e.2 ∧ ∀ j ∉ T.crew v.team, e.1 j = 0) * v.cosets κ k fun i => e.1 i
/-- The weighted sum over plans. -/
def ahead (g : Option Ahead → ℝ≥0∞) : ℝ≥0∞ :=
  match v.plan, v.tossed with
  | some π, some t => mean π fun p => ∑' s, T.tossLaw v.team t.1 p.1 (t.2, s) * ind (∀ s', v.shown = some s' → s' = s) *
      g (some ⟨p.1, p.2, s⟩)
  | _, _ => v.tossMass * v.shown.elim 1 ((T.total v.team).map (·.1)) * g none
/-- The weighted sum over the states of the middle host. -/
def mid (g : T.Plan → ℝ≥0∞) : ℝ≥0∞ := v.flat * v.values * v.nonces κ k * v.ahead fun a => g { v.toSeen with ahead := a }

variable {v} in
theorem ahead_some {π t} (a : v.plan = some π) (b : v.tossed = some t) (g) : v.ahead g = mean π fun p =>
    ∑' s, T.tossLaw v.team t.1 p.1 (t.2, s) * ind (∀ s', v.shown = some s' → s' = s) * g (some ⟨p.1, p.2, s⟩) := by
  simp only [ahead, a, b]
variable {v} in
theorem ahead_none (h : v.plan = none ∨ v.tossed = none) (g) :
    v.ahead g = v.tossMass * v.shown.elim 1 ((T.total v.team).map (·.1)) * g none := by
  rcases h with h | h
  · simp only [ahead, h]
  · cases a : v.plan <;> simp only [ahead, h, a]
theorem real_weighs : Weighs (·.toSeen) v.toSeen (v.real κ k) :=
  ⟨(T.crew v.team → T.Loc) × Bool, fun a => v.tossMass * v.values * (∏ i : T.crew v.team, v.loc κ k i (a.1 i)) * (v.coin a.1 a.2 *
    ind (∀ e, v.last = some e → (v.slot a.1 a.2).extra = e)), fun a => v.slot a.1 a.2, fun _ => rfl, fun g => by
      simp only [real, ENNReal.tsum_prod', ← ENNReal.tsum_mul_left, mul_assoc]⟩
theorem mid_weighs : Weighs (·.toSeen) v.toSeen (v.mid κ k) := by
  have two (π t) (a : v.plan = some π) (b : v.tossed = some t) : Weighs (·.toSeen) v.toSeen (v.mid κ k) :=
    ⟨Picks × ℤ, fun a => v.flat * v.values * v.nonces κ k * (π a.1 * (T.tossLaw v.team t.1 a.1.1 (t.2, a.2) *
      ind (∀ s', v.shown = some s' → s' = a.2))), fun a => { v.toSeen with ahead := some ⟨a.1.1, a.1.2, a.2⟩ }, fun _ => rfl, fun g => by
        simp only [mid, ahead, a, b, mean, ← ENNReal.tsum_mul_left, mul_assoc]; symm; exact ENNReal.tsum_prod'⟩
  have one (h : v.plan = none ∨ v.tossed = none) : Weighs (·.toSeen) v.toSeen (v.mid κ k) :=
    ⟨Unit, fun _ => v.flat * v.values * v.nonces κ k * (v.tossMass * v.shown.elim 1 ((T.total v.team).map (·.1))),
      fun _ => { v.toSeen with ahead := none }, fun _ => rfl, fun g => by
        rw [tsum_fintype, Fintype.sum_unique, mid, mul_assoc (_ * _ * _), ahead_none h]⟩
  cases a : v.plan with
  | none => exact one (.inl a)
  | some π => cases b : v.tossed with
    | none => exact one (.inr b)
    | some t => exact two π t a b
end View
end Ml87.Pingo.Test
