import Whiteout.Proof.General.Clock
import Whiteout.Proof.General.Reductions
/-! # The step that opens keeps the invariant of the ledgers -/

open scoped ENNReal BigOperators Classical Matrix
namespace Whiteout.General.StepClock
open Whiteout.General.Clock
variable {τ : Ty} {P : Par τ} {L : Led P}

lemma inv_tp {y : Y4 τ} (I : Inv L y) (t : Tab τ) : Inv L { y with tp := t } :=
  ⟨I.opn, I.opened, I.live, I.cnt, I.entry, I.entryF, I.done, I.ans, I.led, I.flat⟩

theorem inv_open4 (S : L.Sound) {y : Y4 τ} (I : Inv L y) {i : τ.Pa} {ct : τ.Ct}
    (h : y.b.can2 P i ct) (hl : y.b.liveLast P i ct) (J : Option (Fin τ.K2))
    (cts : Fin τ.K2 → τ.CT) (om : τ.G) (hJ : ¬ P.isSel ct ∨ y.pick P i ct cts om = J) :
    Inv L (y.afterOpen P i ct (y.chal P L.fit ct J cts) cts om) := by
  by_cases hs : P.isSel ct
  · rw [← hJ.resolve_left (not_not.2 hs)]
    exact I.open S h hl cts om om
  · obtain ⟨j0, hj0⟩ := P.pick_flat ct hs
    have pk : ∀ cts, y.pick P i ct cts om = some j0 := fun cts => hj0 _ _ _
    have key : ∀ (c : Option τ.Ch) (cts' : Fin τ.K2 → τ.CT), Inv L (y.afterOpen P i ct c cts' om) →
        Inv L (y.afterOpen P i ct c cts om) := fun c cts' I' =>
      inv_tp I' (y.afterOpen P i ct c cts om).tp
    cases J with
    | some j =>
      have := I.open S h hl (fun _ => cts j) om om
      rw [pk] at this
      exact key _ _ this
    | none =>
      have B := I.open S h hl cts om om
      have no := I.not_opened h
      refine ⟨B.opn, fun ct' ho => ⟨(B.opened ct' ho).1, (B.opened ct' ho).2.1, fun hs' k => ?_⟩,
        B.live, B.cnt, fun ct' hc hs' c hr => ?_, B.entryF, B.done, B.ans, B.led, fun k => ?_⟩
      · have e : ct' ≠ ct := fun e => hs (e ▸ hs')
        simpa [Y4.afterOpen, e] using (B.opened ct' ho).2.2 hs' k
      · have e : ct' ≠ ct := fun e => hs (e ▸ hs')
        exact B.entry ct' hc hs' c (by simpa [Y4.afterOpen, e] using hr)
      · refine le_trans ?_ (B.flat k)
        unfold Led.flatA
        refine Finset.sum_le_sum fun x _ => ?_
        by_cases e : x = ct
        · subst e
          simp only [Y4.afterOpen, Function.update_self, Y4.chal, Option.bind_none, hs,
            not_false_eq_true, and_self, if_true]
          exact mul_le_mul_of_nonneg_left (specO_nonneg S _ k) (wgt_nonneg S _)
        · simp [Y4.afterOpen, e]

end Whiteout.General.StepClock
