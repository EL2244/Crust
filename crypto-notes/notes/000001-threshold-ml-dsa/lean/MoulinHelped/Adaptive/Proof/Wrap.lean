import MoulinHelped.Adaptive.Proof.WrapTop
import MoulinHelped.Adaptive.Proof.WrapLinks
import MoulinHelped.Adaptive.Proof.WrapKitsPay
/-! # A static adversary for each final set of fallen parties -/
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.Wrap
open Classical Finset Function Shared.Games Moulin.Proof Common Common.Hop
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {τ : Type} {K : Kit G τ} {g : Oracles} {C F : Finset (Party G)}

theorem counts_congr {z : Stand G} {o : Win} {w : World G}
    (e : w.runs.map (fun a => (a.party, a.transcript.task)) = z.w.runs.map fun a => (a.party, a.transcript.task)) :
    Stand.Counts { z with w := w } o ↔ z.Counts o := and_congr (capped_congr e) Iff.rfl
/-- The game with falls against the static game. -/
theorem real_le (fit : G.Fit) (bears : G.Bears C) (A : Prog (Act G) Act.Reply Win) : letI := Bad.of C
    realOn g C A ≤ worth Task.plan (heldMode g 0) (truePay g) (wrap g C A ⟨.init, []⟩) Held.init := by
  letI := Bad.of C
  have S : Set (realKit G g) g C := ⟨fit, bears, realKit_fine g C⟩
  let pay (o : Win) (z : Stand G × Unit) : ℝ≥0∞ := if ¬ z.1.Split ∧ ¬ z.1.Lied g ∧ z.1.fallen = C then realPay g o z.1 else 0
  have h0 (o z) (e : pay o z ≠ 0) : z.1.fallen = C ∧ z.1.Counts o := by
    have c : ¬ z.1.Split ∧ ¬ z.1.Lied g ∧ z.1.fallen = C := by_contra fun c => e (if_neg c)
    exact ⟨c.2.2, realPay_counts (by rwa [show pay o z = _ from if_pos c] at e)⟩
  refine le_trans (le_of_eq ?_) ((((eager_eq_host pay (fun o z e => (h0 o z e).1) (fun _ _ _ _ => rfl) A ()).trans
    (host_eq_lazy S pay (fun o z e => (h0 o z e).1) (fun o z w t e => ?_) A ())).le.trans
      (lazy_le_static S (final C) junk pay (fun o y => truePay g o y.1) A trivial (fun o z e => ⟨(h0 o z e).1, (h0 o z e).2.1⟩)
        fun o z h _ far lost => ?_)).trans (held_worth g C (truePay g) _).le)
  · simp only [realOn, realHost_eq g C, ite_and, pay]
  · simp only [pay, realPay, Stand.wins, counts_congr e]
    rfl
  · by_cases nil : pay o z = 0
    · exact nil.trans_le zero_le
    obtain ⟨e, cnt⟩ := h0 o z nil
    simp only [pay, final_veil, if_pos (And.intro e cnt)]
    split_ifs with c
    · have un := c.1
      unfold Stand.Split at un
      rw [e, not_or] at un
      have sp : ¬ h.s.Torn := far.unsplit un.1
      have gs : ¬ h.s.Guessed := far.unguessed un.2
      have tr : ¬ h.s.Lied g := mt far.unlied (by have := c.2.1; unfold Stand.Lied at this; rwa [e] at this)
      have := far.wins (g := g) e cnt
      simp only [truePay, if_neg tr, heldPay, if_neg gs, lined, lost, sp, Bool.false_eq_true, or_self, if_false, realPay, Stand.wins, if_pos cnt]
      subst e
      exact this
    · exact zero_le
theorem host_le_late (pay : Win → SimStand G → ℝ≥0∞) (h0 : ∀ o z, pay o z ≠ 0 → z.1.fallen = C) (A : Prog (Act G) Act.Reply Win) : ∀ z,
    val (flagged ((simKit g C).eager g C)) (fun o z => if z.2 = false then pay o z.1 else 0) A z ≤
      val (flagged (boxed g (Sim.late C))) (fun o z => if z.2 = false then pay o z.1 else 0) A z := by
  induction A with
  | ret o => intro z; rw [val_ret, val_ret]
  | draw p k ih => intro z; rw [val_draw, val_draw]; exact avg_le_avg fun v _ => ih v z
  | ask x k ih =>
    intro z
    by_cases s : z.1.1.fallen ⊆ C
    · rw [val_ask, val_ask, flagged, flagged, late_eq g C x z.1 s]
      exact avg_le_avg fun r _ => ih r.1 r.2
    · exact (val_out pay h0 (fun x z y hy => eager_grows x y hy) _ z s).trans_le zero_le
theorem free_le (fit : G.Fit) (bears : G.Bears C) (A : Prog (Act G) Act.Reply Win) : letI := Bad.of C
    freeWorth g G.maxRuns (wrap g C A ⟨.init, []⟩) ≤ simOn g (boxed g (Sim.late C)) (·.toFinset = C) A := by
  letI := Bad.of C
  have S : Set (simKit g C) g C := ⟨fit, bears, simKit_fine g C (fit.ok bears)⟩
  let pay (o : Win) (z : SimStand G) : ℝ≥0∞ := if z.1.fallen = C then simWin g o z else 0
  have h0 (o z) (e : pay o z ≠ 0) : z.1.fallen = C := by_contra fun c => e (if_neg c)
  refine (free_worth g C (fit.ok bears) fit.fitting _).trans ((static_le_lazy S (final C) junk pay (fun o y => freePay g o y) A (t := ({ coins := [], moved := [] }, []))
    (fun _ h => nomatch h) free_junk (fun o y e => if_pos e) fun o z h _ far lost => ?_).trans
      (((eager_eq_host pay h0 (fun _ _ _ _ => rfl) A _).trans (host_eq_lazy S pay h0 (fun o z w t e => ?_) A _)).ge.trans
        ((host_le_late pay h0 A _).trans (le_of_eq ?_))))
  · rw [final_veil]
    by_cases c : z.1.fallen = C ∧ z.1.Counts o
    swap
    · rw [if_neg c]; exact (free_junk _).trans_le zero_le
    obtain ⟨e, cnt⟩ := c
    rw [if_pos ⟨e, cnt⟩]
    refine le_of_eq ?_
    have := far.last e cnt
    simp only [pay, if_pos e, freePay, lost, Bool.false_eq_true, if_false, simPay, simWin, if_pos cnt, this]
    subst e
    rfl
  · simp only [pay, simWin, counts_congr e]
    rfl
  · simp only [simOn, ite_and, pay]
    congr!
end MoulinHelped.Adaptive.Wrap
open MoulinMajority
namespace MoulinHelped.Adaptive
theorem wraps : Wraps := fun _ g C A fit bears => ⟨Wrap.wrap g C A ⟨.init, []⟩, Wrap.real_le fit bears A, Wrap.free_le fit bears A⟩
end MoulinHelped.Adaptive
