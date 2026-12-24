import MoulinMajority.Adaptive.Proof.WrapTop
import MoulinMajority.Adaptive.Proof.WrapLate
import MoulinMajority.Adaptive.Proof.WrapKitsPay
/-! # A static adversary for each final set of fallen parties -/
noncomputable section
namespace MoulinMajority.Adaptive.Wrap
open Classical Finset Function Shared.Games Moulin.Proof Common Common.Hop
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {τ : Type} {K : Kit G τ} {g : Oracles} {C F : Finset (Party G)}

/-- The game with falls against the static game. -/
theorem real_le (fit : G.Fit) (bears : G.Bears C) (A : Prog (Act G) Act.Reply Win) : letI := Bad.of C
    realOn g C A ≤ worth Task.plan (heldMode g 0) (heldPay g) (wrap g C A ⟨.init, []⟩) Held.init := by
  letI := Bad.of C
  have S : Set (realKit G g) g C := ⟨fit, bears, realKit_fine g C⟩
  let pay (o : Win) (z : Stand G × Unit) : ℝ≥0∞ := if ¬ z.1.Split ∧ z.1.fallen = C then realPay g o z.1 else 0
  have h0 (o z) (e : pay o z ≠ 0) : z.1.fallen = C ∧ z.1.Counts o := by
    have c : ¬ z.1.Split ∧ z.1.fallen = C := by_contra fun c => e (if_neg c)
    exact ⟨c.2, realPay_counts (by rwa [show pay o z = _ from if_pos c] at e)⟩
  refine le_trans (le_of_eq ?_) (((host_eq_lazy S pay (fun o z e => (h0 o z e).1) (fun o z w t e => ?_) A ()).le.trans
    (lazy_le_static S pay (fun o y => heldPay g (wide := fun _ => drawWideMask) o y.1) A trivial h0 fun o z h far lost e cnt => ?_)).trans
      (held_worth g C (heldPay g) _))
  · simp only [realOn, realHost_eq g C, ite_and, pay]
  · simp only [pay, realPay, Stand.wins, counts_congr e]
    rfl
  · simp only [pay]
    split_ifs with c
    · have sp : ¬ h.s.Split := far.unsplit (by have := c.1; unfold Stand.Split at this; rwa [e] at this)
      have := far.wins (g := g) e cnt
      simp only [heldPay, lined, lost, sp, Bool.false_eq_true, or_self, if_false, realPay, Stand.wins, if_pos cnt]
      subst e
      exact this
    · exact zero_le
/-- The same with no clause on shares that disagree. -/
theorem real_le_plain (fit : G.Fit) (bears : G.Bears C) (A : Prog (Act G) Act.Reply Win) : letI := Bad.of C
    val (flagged (realHost g)) (fun o z => if z.2 = false ∧ z.1.1.fallen = C then realPay g o z.1.1 else 0) A ((.init, ()), false) ≤
      worth Task.plan (heldMode g 0) (fun o h => paid g (adversaryWins true) o (h.s, h.lost)) (wrap g C A ⟨.init, []⟩) Held.init := by
  letI := Bad.of C
  have S : Set (realKit G g) g C := ⟨fit, bears, realKit_fine g C⟩
  let pay (o : Win) (z : Stand G × Unit) : ℝ≥0∞ := if z.1.fallen = C then realPay g o z.1 else 0
  have h0 (o z) (e : pay o z ≠ 0) : z.1.fallen = C ∧ z.1.Counts o := by
    have c : z.1.fallen = C := by_contra fun c => e (if_neg c)
    exact ⟨c, realPay_counts (by rwa [show pay o z = _ from if_pos c] at e)⟩
  refine le_trans (le_of_eq ?_) (((host_eq_lazy S pay (fun o z e => (h0 o z e).1) (fun o z w t e => ?_) A ()).le.trans
    (lazy_le_static S pay (fun o y => paid g (adversaryWins true) o (y.1.s, y.1.lost)) A trivial h0 fun o z h far lost e cnt => ?_)).trans
      (held_worth g C (fun o h => paid g (adversaryWins true) o (h.s, h.lost)) _))
  · simp only [realHost_eq g C, ite_and, pay]
  · simp only [pay, realPay, Stand.wins, counts_congr e]
    rfl
  · have := far.wins (g := g) e cnt
    simp only [pay, if_pos e, paid, lost, Bool.false_eq_true, if_false, realPay, Stand.wins, if_pos cnt]
    subst e
    exact this
theorem host_le_late (pay : Win → SimStand G → ℝ≥0∞) (h0 : ∀ o z, pay o z ≠ 0 → z.1.fallen = C) (A : Prog (Act G) Act.Reply Win) : ∀ z,
    val (flagged ((simKit g C).host g C)) (fun o z => if z.2 = false then pay o z.1 else 0) A z ≤
      val (flagged (boxed g (Sim.late C))) (fun o z => if z.2 = false then pay o z.1 else 0) A z := by
  induction A with
  | ret o => intro z; rw [val_ret, val_ret]
  | draw p k ih => intro z; rw [val_draw, val_draw]; exact avg_le_avg fun v _ => ih v z
  | ask x k ih =>
    intro z
    by_cases s : z.1.1.fallen ⊆ C
    · rw [val_ask, val_ask, flagged, flagged, late_eq g C x z.1 s]
      exact avg_le_avg fun r _ => ih r.1 r.2
    · exact (val_out pay h0 (fun x z y hy => (host_grows x y hy).1) _ z s).trans_le zero_le
theorem free_le (fit : G.Fit) (bears : G.Bears C) (A : Prog (Act G) Act.Reply Win) : letI := Bad.of C
    freeWorth g G.maxRuns (wrap g C A ⟨.init, []⟩) ≤ simOn g (boxed g (Sim.late C)) (·.toFinset = C) A := by
  letI := Bad.of C
  have S : Set (simKit g C) g C := ⟨fit, bears, simKit_fine g C (fit.ok bears)⟩
  let pay (o : Win) (z : SimStand G) : ℝ≥0∞ := if z.1.fallen = C then simWin g o z else 0
  have h0 (o z) (e : pay o z ≠ 0) : z.1.fallen = C := by_contra fun c => e (if_neg c)
  refine (free_worth g C (fit.ok bears) fit.fitting _).trans ((static_le_lazy S pay (fun o y => freePay g o y) A (t := (⟨[], []⟩, []))
    (fun _ h => nomatch h) free_junk (fun o y e => if_pos e) fun o z h far lost e cnt => le_of_eq ?_).trans
      ((host_eq_lazy S pay h0 (fun o z w t e => ?_) A _).ge.trans ((host_le_late pay h0 A _).trans (le_of_eq ?_))))
  · have := far.last e cnt
    simp only [pay, if_pos e, freePay, lost, Bool.false_eq_true, if_false, simPay, simWin, if_pos cnt, this]
    subst e
    rfl
  · simp only [pay, simWin, counts_congr e]
    rfl
  · simp only [simOn, ite_and, pay]
    congr!
end MoulinMajority.Adaptive.Wrap
namespace MoulinMajority.Adaptive
theorem wraps : Wraps := fun _ g C A fit bears => ⟨Wrap.wrap g C A ⟨.init, []⟩, Wrap.real_le fit bears A, Wrap.free_le fit bears A⟩
end MoulinMajority.Adaptive
