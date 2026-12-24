import Refine.Aggregate.Proof.Check.Decode
import Refine.Aggregate.Proof.Table.Loop
import Rust.AggregateVerify.Funs.FormsOneMessage
open aggregate_verify.forms.one_message

namespace Refine.Aggregate.Check
open Aeneas Aeneas.Std Result Aeneas.Std.WP Finset Aggregate.Iop Aggregate.Iop.Compile Aggregate.Iop.CompileOuter Aggregate.Iop.Entries Aggregate.Iop.KeyLists aggregate_verify Refine.Aggregate.Math.Check
open aggregate_verify.forms.two_layer (Asked)
open aggregate_verify.signers (Signers)
open aggregate_verify.api.need (Need)

variable {c : header.Header}

theorem sys_val (x y : U8) : x.val = y.val ↔ x = y := ⟨UScalar.eq_of_val_eq, fun h => h ▸ rfl⟩

theorem sys_add (x y : Usize) (h : x.val + y.val ≤ 2 ^ 20) : ∃ z, Usize.checked_add x y = some z ∧ z.val = x.val + y.val := by
  have := Usize.checked_add_bv_spec x y
  cases e : Usize.checked_add x y with
  | none => rw [e] at this; scalar_tac
  | some z => rw [e] at this; exact ⟨z, rfl, this.2.1⟩

theorem sys_mul (x y : Usize) (h : x.val * y.val ≤ 2 ^ 20) : ∃ z, Usize.checked_mul x y = some z ∧ z.val = x.val * y.val := by
  have := Usize.checked_mul_bv_spec x y
  cases e : Usize.checked_mul x y with
  | none => rw [e] at this; scalar_tac
  | some z => rw [e] at this; exact ⟨z, rfl, this.2.1⟩

theorem sys_max (x y : Usize) : (core.cmp.impls.OrdUsize.max x y).val = max x.val y.val := by
  simp [core.cmp.impls.OrdUsize.max]
  split <;> omega

theorem first_named_spec (pins : Slice aggregate_verify.pins.SystemPin) (cls : U8) (N : ℕ → Prop) [DecidablePred N]
    (hN : ∀ i (hi : i < pins.val.length), names pins.val[i] c cls = ok (decide (N i))) :
    first_named pins c cls ⦃ r =>
      match r with
      | some i => i.val < pins.val.length ∧ N i.val
      | none => ∀ i < pins.val.length, ¬ N i ⦄ := by
  unfold first_named first_named_loop
  refine Messages.range_scan _ _ (fun k => ∀ i < k, ¬ N i) _ ?_ ?_ _ (by simp)
  · rintro i it it' hi hk e
    have hi' : i.val < pins.val.length := by simpa using hi
    simp only [first_named_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    step as ⟨p, hp1⟩
    subst hp1
    simp only [hN _ hi', bind_tc_ok, decide_eq_true_eq]
    split
    · exact (WP.spec_ok _).2 (.inr ⟨_, rfl, hi', ‹_›⟩)
    · refine (WP.spec_ok _).2 (.inl ⟨rfl, fun j hj => ?_⟩)
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with a | rfl
      exacts [hk j a, ‹¬ N _›]
  · rintro it it' k hk1 hk e
    simp only [first_named_loop.body, e, bind_tc_ok, uncurry_apply_pair, WP.spec_ok]
    exact ⟨_, rfl, fun i hi => hk i (by simp at hk1; omega)⟩

end Refine.Aggregate.Check
