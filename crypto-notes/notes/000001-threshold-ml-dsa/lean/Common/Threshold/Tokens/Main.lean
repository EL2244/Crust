import Common.Threshold.Tokens.Statement
import Common.Threshold.Proof.Hierarchy
import Common.Threshold.Proof.Simulate
/-! # The step from level 4 to level 3 with tested tokens -/
namespace Common.Threshold
open Classical Finset

theorem tokensTested : TokensTested := by
  intro τ O RO S M E C A hA
  have down : ∀ (w : Log S) d h m, (∀ c r, w.Answered c r → w.Echoed c r) → M.Trivial w d true h m 4 → M.Trivial w d true h m 3 :=
    fun w d h m own ⟨r, hr, e, a, b⟩ =>
      ⟨r, hr, e, fun c hc hh _ => a c hc hh, fun x c hh an => ⟨(b x c hh an).1, fun _ => own c r an⟩⟩
  have key : ∀ P P' : Log S → Forgery τ → Prop, (∀ w f, (∀ c r, w.Answered c r → w.Echoed c r) → P w f → P' w f) →
      M.adv E C (M.forged 3 P) A ≤ M.adv E C (M.forged 4 P') A := fun P P' hP =>
    Prog.Le.pr E (Prog.Le.bind_leaves hA fun x hx => by
      simp only [Model.forged, Model.valid, Prog.bind_eq, Prog.pure_eq, Prog.bind_assoc, Prog.bind_ret_left]
      exact Prog.Le.bind fun v => Prog.Le.ret fun ⟨hv, h⟩ => ⟨hv, hP _ _ hx h⟩)
  exact ⟨key _ _ fun w f own n h l t => n h l (down w _ h _ own t),
    key _ _ fun w f own n y h l t => n y h l (down w _ h _ own t)⟩
end Common.Threshold
