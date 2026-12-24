import Ml87.Glaze.Centred.JointTest.Proof.RealStep
import Ml87.Glaze.Centred.JointTest.Proof.MidStep
-- A copy of `Glaze.Centred.JointTest.Proof.ViewRules` at the constants of ML-DSA-87.
/-! # The rules for one unit, with potentials on views -/
noncomputable section
namespace JointTest.Test
open Common Common.KeyOnly Common.Ladder Common.Ladder.Inter Function Classical Proof Units
open Finset hiding image
open scoped ENNReal
variable {T : Test} {κ : T.Known} (k : Key) (ball : Dig → Out)

variable (T) in
/-- A unit before its start, or with a view, or after a reply that it cannot give. -/
inductive Stage | bad | fresh | live (v : T.View)
namespace Stage
/-- The stage after a call on a unit that has not started. -/
def first : T.Act → T.Stage | .start A => live { team := A } | _ => fresh
def next : T.Stage → (x : T.Act) → x.Full → T.Stage
  | bad, _, _ => bad
  | fresh, x, r => if r = x.noFull then first x else bad
  | live v, x, r => if v.Allows x then if h : ∃ s, v.Legal x s ∧ v.reply k x s = r then live (v.move k ball x h.choose) else bad
      else if r = x.noFull then live v else bad
def Ok : T.Stage → Prop | bad => False | fresh => True | live v => v.Ok k ball
/-- The weights on states. -/
def wts {σ : Type} (Λ : T.View → (σ → ℝ≥0∞) → ℝ≥0∞) : T.Stage → Option σ → ℝ≥0∞
  | bad => 0
  | fresh => point none
  | live v => fun o => o.elim 0 fun t => Λ v fun s => ind (s = t)
/-- A potential on stages. -/
def lift (Φ : T.View → ℝ≥0∞) (b : ℝ≥0∞) : T.Stage → ℝ≥0∞ | bad => 0 | fresh => b | live v => Φ v
variable {k ball}
theorem pure_ind {α : Type} (a b : α) : (pure a : PMF α) b = ind (b = a) := by
  rw [ind]; convert PMF.pure_apply a b
theorem next_move {v : T.View} {x : T.Act} (hx : v.Allows x) {s} (hs : v.Legal x s) :
    next k ball (live v) x (v.reply k x s) = live (v.move k ball x s) := by
  have e : ∃ s', v.Legal x s' ∧ v.reply k x s' = v.reply k x s := ⟨s, hs, rfl⟩
  rw [next, if_pos hx, dif_pos e, View.reply_injective x e.choose_spec.2]
theorem next_bad {v : T.View} {x : T.Act} (hx : v.Allows x) {r} (h : ¬ ∃ s, v.Legal x s ∧ v.reply k x s = r) :
    next k ball (live v) x r = bad := by rw [next, if_pos hx, dif_neg h]
theorem ok_next {z : T.Stage} (hz : z.Ok k ball) (x r) : (next k ball z x r).Ok k ball ∨ next k ball z x r = bad := by
  cases z with
  | bad => exact hz.elim
  | fresh =>
    rw [next]; split_ifs
    · cases x <;> first | exact .inl (View.ok_new _) | exact .inl trivial
    · exact .inr rfl
  | live v =>
    rw [next]; split_ifs with a b
    exacts [.inl (View.Ok.move hz a _ b.choose_spec.1), .inr rfl, .inl hz, .inr rfl]
/-- The sum over replies. -/
theorem sum_next {z : T.Stage} (x) (F : x.Full → T.Stage → ℝ≥0∞) (hF : ∀ r, F r bad = 0) :
    ∑' r, F r (next k ball z x r) = match z with
      | bad => 0
      | fresh => F x.noFull (first x)
      | live v => if v.Allows x then v.after k ball x fun r w => F r (live w) else F x.noFull z := by
  cases z with
  | bad => simp only [next, hF, tsum_zero]
  | fresh => rw [tsum_eq_single x.noFull fun r a => by rw [next, if_neg a, hF], next, if_pos rfl]
  | live v =>
    by_cases a : v.Allows x
    · simp only [if_pos a, View.after]
      have e (s) : (if v.Legal x s then F (v.reply k x s) (live (v.move k ball x s)) else 0) =
          (fun r => if ∃ s, v.Legal x s ∧ v.reply k x s = r then F r (next k ball (live v) x r) else 0) (v.reply k x s) := by
        by_cases l : v.Legal x s
        · simp only [if_pos l]; rw [if_pos ⟨s, l, rfl⟩, next_move a l]
        · simp only [if_neg l]; rw [if_neg fun ⟨s', l', e⟩ => l (View.reply_injective x e ▸ l')]
      refine Eq.trans ?_ ((tsum_congr e).trans ((View.reply_injective x).tsum_eq (f := fun r =>
        if ∃ s, v.Legal x s ∧ v.reply k x s = r then F r (next k ball (live v) x r) else 0) ?_)).symm
      · refine tsum_congr fun r => ?_
        split_ifs with b
        · rfl
        · rw [next_bad a b, hF]
      · intro r b
        by_contra c
        exact b (if_neg fun ⟨s, _, e⟩ => c ⟨s, e⟩)
    · simp only [if_neg a]
      rw [tsum_eq_single x.noFull fun r b => by rw [next, if_neg a, if_neg b, hF], next, if_neg a, if_pos rfl]

section Host
variable {σ : Type} {seen : σ → T.Seen} {new : T.Team → σ} {run : (x : T.Act) → σ → PMF (x.Full × σ)}
  {Λ : T.View → (σ → ℝ≥0∞) → ℝ≥0∞} (W : ∀ v, Weighs seen v.toSeen (Λ v))
include W
theorem tsum_on (v) (g : Option σ → ℝ≥0∞) : ∑' o, wts Λ (live v) o * g o = Λ v fun s => g (some s) := by
  rw [← (Option.some_injective σ).tsum_eq]
  · exact (W v).points _
  · rintro (_ | s) a
    · exact absurd (zero_mul _) a
    · exact ⟨s, rfl⟩
theorem step_fresh (N : ∀ A g, Λ { team := A } g = g (new A)) (x r) :
    step (T.unit seen new Act.noFull run) (wts Λ fresh) x r = wts Λ (next k ball fresh x r) := by
  funext o
  simp only [step, wts, tsum_point, unit, next, pure_ind, Prod.mk.injEq]
  by_cases a : r = x.noFull
  · cases x <;> cases o <;> simp [a, first, wts, point, N, ind, eq_comm]
  · simp [a, wts, ind]
theorem step_refused {v : T.View} {x} (hx : ¬ v.Allows x) (r) :
    step (T.unit seen new Act.noFull run) (wts Λ (live v)) x r = wts Λ (next k ball (live v) x r) := by
  funext o
  rw [step, tsum_on W, (W v).congr (g' := fun s => ind (r = x.noFull) * ind (o = some s)) fun s hs => by
    rw [unit, hs, if_neg hx, ← ind_and, pure_ind, Prod.mk.injEq], (W v).mul, next, if_neg hx]
  split_ifs with a
  · rw [ind_pos a, one_mul]
    cases o with
    | none => simpa [ind, wts] using (W v).zero
    | some t => simp only [wts, Option.elim, Option.some.injEq, eq_comm]
  · rw [ind_neg a, zero_mul]; rfl
theorem step_allowed {v : T.View} {x} (hx : v.Allows x) (r o) :
    step (T.unit seen new Act.noFull run) (wts Λ (live v)) x r o =
      Λ v fun s => mean (run x s) fun y => ind (y.1 = r ∧ some y.2 = o) := by
  rw [step, tsum_on W]
  refine (W v).congr fun s hs => ?_
  rw [unit, hs, if_pos hx, ← mean_ind_eq, KeyOnly.mean_map']
  simp only [Prod.mk.injEq]
theorem after_point {v : T.View} {x} (hx : v.Allows x) (r o) :
    (v.after k ball x fun r' w => Λ w fun t => ind (r' = r ∧ some t = o)) = wts Λ (next k ball (live v) x r) o := by
  have := sum_next (k := k) (ball := ball) (z := live v) x (fun r' z => ind (r' = r) * wts Λ z o) fun _ => mul_zero _
  rw [tsum_eq_single r fun r' a => by rw [ind_neg a, zero_mul], ind_pos rfl, one_mul] at this
  simp only [this, if_pos hx]
  refine congrArg _ (funext₂ fun r' w => ?_)
  simp only [ind_and, (W w).mul]
  cases o with
  | none => simp [ind, wts, (W w).zero]
  | some t => simp only [wts, Option.elim, Option.some.injEq]
end Host

theorem real_next {z : T.Stage} (hz : z.Ok k ball) (x r) :
    step (T.realUnit κ k ball) (wts (View.real κ k) z) x r = wts (View.real κ k) (next k ball z x r) := by
  cases z with
  | bad => exact hz.elim
  | fresh => exact step_fresh (View.real_weighs κ k) View.real_new x r
  | live v =>
    by_cases a : v.Allows x
    · funext o
      rw [realUnit, step_allowed (View.real_weighs κ k) a, View.real_step hz a, after_point (View.real_weighs κ k) a]
    · exact step_refused (View.real_weighs κ k) a r
theorem mid_next {z : T.Stage} (hz : z.Ok k ball) (x r) :
    wts (View.mid κ k) (next k ball z x r) ≤ step (T.midUnit κ k ball) (wts (View.mid κ k) z) x r := by
  cases z with
  | bad => exact hz.elim
  | fresh => exact (step_fresh (View.mid_weighs κ k) View.mid_new x r).ge
  | live v =>
    by_cases a : v.Allows x
    · intro o
      rw [midUnit, step_allowed (View.mid_weighs κ k) a, ← after_point (View.mid_weighs κ k) a]
      exact View.mid_step hz a fun y => ind (y.1 = r ∧ some y.2 = o)
    · exact (step_refused (View.mid_weighs κ k) a r).ge
theorem keep {z : T.Stage} (hz : z.Ok k ball) (x r) :
    (next k ball z x r).Ok k ball ∨ step (T.realUnit κ k ball) (wts (View.real κ k) z) x r = 0 :=
  (ok_next hz x r).imp_right fun e => by rw [real_next hz, e]; rfl
theorem lift_first {Φ : T.View → ℝ≥0∞} {b : ℝ≥0∞} (start : ∀ A, Φ { team := A } ≤ b) (x : T.Act) : lift Φ b (first x) ≤ b := by
  cases x <;> first | exact start _ | exact le_rfl
theorem tsum_one {σ : Type} {seen : σ → T.Seen} {Λ : T.View → (σ → ℝ≥0∞) → ℝ≥0∞} (W : ∀ v, Weighs seen v.toSeen (Λ v)) (v) :
    ∑' o, wts Λ (live v) o = Λ v fun _ => 1 := by simpa using tsum_on W v fun _ => 1
end Stage

namespace View
open Stage
variable {k ball} (Φ : T.View → ℝ≥0∞) {b : ℝ≥0∞}
theorem ends_view (E : T.Slot → Prop) (start : ∀ A, Φ { team := A } ≤ b)
    (last : ∀ v, v.Ok k ball → v.real κ k (fun s => ind (E s)) ≤ Φ v)
    (fall : ∀ v x, v.Ok k ball → v.Allows x → v.after k ball x (fun _ => Φ) ≤ Φ v) (u : Prog T.Act Act.Full Unit) :
    mean (lawWith (T.realUnit κ k ball) u none) (fun r => ind (∃ z, r.2 = some z ∧ E z)) ≤ b := by
  refine ends_le (Stage.Ok k ball) (next k ball) (wts (real κ k)) (lift Φ b) (fun o => ∃ z, o = some z ∧ E z)
    (fun z x r hz => keep hz x r) (fun z x r hz => (real_next hz x r).le) (fun z hz => ?_) (fun z x hz => ?_) u
    (z := .fresh) trivial le_rfl
  · cases z with
    | bad => exact hz.elim
    | fresh => rw [wts, tsum_point, ind_neg (by simp)]; exact zero_le
    | live v => rw [tsum_on (real_weighs κ k)]; simpa [lift] using last v hz
  · refine (ENNReal.tsum_le_tsum fun r => (by split_ifs <;> simp : _ ≤ lift Φ b (next k ball z x r))).trans ?_
    rw [sum_next x (fun _ => lift Φ b) fun _ => rfl]
    cases z with
    | bad => exact hz.elim
    | fresh => exact lift_first start x
    | live v => dsimp only; split_ifs with a; exacts [fall v x hz a, le_rfl]
theorem faulty_view (start : ∀ A, Φ { team := A } ≤ b)
    (fall : ∀ v x, v.Ok k ball → v.Allows x →
      v.after k ball x (fun r w => if r.2.2 then w.real κ k fun _ => 1 else Φ w) ≤ Φ v) (u : Prog T.Act Act.Full Unit) :
    faulty (T.realUnit κ k ball) (fun _ r => ¬ r.2.2) u none ≤ b := by
  refine faulty_le (Stage.Ok k ball) (next k ball) (wts (real κ k)) (lift Φ b)
    (fun z x r hz _ => keep hz x r) (fun z x r hz _ => (real_next hz x r).le) (fun z x hz => ?_) u (z := .fresh) trivial le_rfl
  let F : x.Full → T.Stage → ℝ≥0∞ := fun r z => if r.2.2 then ∑' o, wts (real κ k) z o else lift Φ b z
  refine (ENNReal.tsum_le_tsum fun r => (?_ : _ ≤ F r (next k ball z x r))).trans ?_
  · simp only [F, real_next hz]; split_ifs <;> simp
  rw [sum_next x F fun _ => by simp [F, wts, lift]]
  cases z with
  | bad => exact hz.elim
  | fresh => exact (if_neg not_false).trans_le (lift_first start x)
  | live v =>
    dsimp only; split_ifs with a
    · simpa only [F, tsum_one (real_weighs κ k), lift] using fall v x hz a
    · exact (if_neg not_false).le
theorem value_view {a : ℝ} {M : ℝ≥0∞} (ha : 1 < a) (one : 1 ≤ b) (start : ∀ A, Φ { team := A } ≤ b)
    (last : ∀ v, v.Ok k ball → (v.real κ k fun _ => 1) ^ a / (v.mid κ k fun _ => 1) ^ (a - 1) ≤ Φ v)
    (fall : ∀ v x, v.Ok k ball → v.Allows x →
      v.after k ball x (fun r w => if r.2.2 then 0 else (if x.Released r.1 then M⁻¹ else 1) * Φ w) ≤ Φ v)
    (u : Prog T.Act Act.Full Unit) :
    value (T.realUnit κ k ball) (T.midUnit κ k ball) (fun _ r => ¬ r.2.2) (fun x r => x.Released r.1) a M u
      (point none) (point none) ≤ b := by
  refine value_le (Stage.Ok k ball) (next k ball) (wts (real κ k)) (wts (mid κ k)) (lift Φ b) ha
    (fun z x r hz _ => keep hz x r) (fun z x r hz _ => (real_next hz x r).le) (fun z x r hz _ => mid_next hz x r)
    (fun z hz => ?_) (fun z x hz => ?_) u (z := .fresh) trivial le_rfl le_rfl
  · cases z with
    | bad => exact hz.elim
    | fresh =>
      have e {σ : Type} : ∑' o : Option σ, point none o = 1 := by simpa using tsum_point (none : Option σ) fun _ => 1
      simpa [wts, e, lift] using one
    | live v => rw [tsum_one (real_weighs κ k), tsum_one (mid_weighs κ k)]; exact last v hz
  let F : x.Full → T.Stage → ℝ≥0∞ := fun r z => if r.2.2 then 0 else (if x.Released r.1 then M⁻¹ else 1) * lift Φ b z
  have no (z) : F x.noFull z = lift Φ b z := by
    have : ¬ x.Released x.noFull.1 := by cases x <;> simp [Act.Released, Act.noFull, Act.noShow, Act.refuse]
    exact (if_neg not_false).trans (by rw [if_neg this, one_mul])
  refine (ENNReal.tsum_le_tsum fun r => (?_ : _ ≤ F r (next k ball z x r))).trans ?_
  · simp only [F]; split_ifs <;> simp_all
  rw [sum_next x F fun _ => by simp [F, lift]]
  cases z with
  | bad => exact hz.elim
  | fresh => exact (no _).trans_le (lift_first start x)
  | live v => dsimp only; split_ifs with a; exacts [fall v x hz a, (no _).le]
end View
end JointTest.Test
