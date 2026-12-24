import Refine.Pingo.Proof.Bound.Frame
/-! # Ready, echo and work ahead in the bound form -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Glaze (Runs)
namespace Bound
variable {Γ : Family} [Keys] {key : key.Key} {K : Signer Γ} {O : Outside} {live} (c : Ctx key K O live) {p s} (h : Stands K O live key p s)
set_option linter.unusedSectionVars false
include c h
theorem ready_step (x : Slice U8) : Runs (session.bound.Pool.ready p x) (plain K.ready (bytes x.val) s) (Gave (Stands K O live key)) := by
  have keep : Yields (K.ready s.1) fun r => s.1 ≠ .ended ∧ r.2 ≠ .ended ∧ Beside K O p.blocks.val s.2 Wait.stage r.2 := by
    have := (stands_iff.1 h).2.2.2
    cases e : s.1 <;> rw [e] at this <;> first | exact .throw | skip
    unfold Signer.ready
    repeat' first | exact .pure ⟨nofun, nofun, this _⟩ | refine .bind fun _ => ?_
  unfold session.bound.Pool.ready plain
  refine Runs.map (@Pingo.ready_step Γ _ loose _ _ _ _ c _ _ h.1 x) fun ⟨out, q⟩ y e g => spec_bind (after_spec h out e g.2 keep) ?_
  rintro ⟨r, p'⟩ ⟨er, st⟩
  rw [show r = out from er]
  obtain ⟨y1, y2⟩ := y
  have g1 := g.1
  rcases out with u | a <;> rcases y1 with a' | b <;> first | exact g1.elim | skip
  · simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, show p'.late = false from st.2.1, Bool.false_eq_true, if_false, spec_ok]
    exact ⟨(show b = [] from g1).symm, st⟩
  · simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err, spec_ok]
    exact ⟨g1, st⟩
theorem echo_step (x : Slice U8) : session.bound.late.Pool.echo p x ⦃ r p' => r = .Err .Refused ∧ Stands K O live key p' (.ended, []) ⦄ := by
  unfold session.bound.late.Pool.echo session.bound.late.Pool.echoed
  simp only [show p.waiting = none from h.2.2.1, core.option.Option.take, bind_tc_ok, uncurry_apply_pair,
    core.option.Option.ok_or, branch_err, residual_err, session.bound.Pool.after, alloc.vec.Vec.clear, spec_ok]
  exact ⟨rfl, ended h rfl rfl rfl rfl⟩
theorem ahead_step (b) : session.bound.Pool.ahead p b ⦃ r p' => Res (fun _ _ => True) r (ahead b.val s.1).1 ∧ Stands K O live key p' ((ahead b.val s.1).2, s.2) ⦄ := by
  unfold session.bound.Pool.ahead
  rw [if_neg (by simp [show p.late = false from h.2.1])]
  refine spec_bind (@Pingo.ahead_step Γ _ loose _ _ _ _ c _ _ h.1 b rfl) ?_
  rintro ⟨r, q⟩ ⟨g1, g2⟩
  refine (spec_ok _).2 ⟨g1, stands_iff.2 ⟨g2, h.2.1, h.2.2.1, ?_⟩⟩
  have := (stands_iff.1 h).2.2.2
  cases e : s.1 <;> rw [e] at this <;> first | exact this | skip
  simp only [ahead]; split <;> exact this

end Bound
end Refine.Pingo
