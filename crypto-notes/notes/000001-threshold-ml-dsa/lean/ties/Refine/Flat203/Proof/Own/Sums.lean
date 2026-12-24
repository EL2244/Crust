import Refine.Flat203.Proof.Same.HeldAbs
import Rust.FlatVerify203.Funs.PrimesHeld
/-! # The arrays of unreduced sums, and the public sums of the whole form -/
noncomputable section
namespace Refine.Flat203.Code
open Aeneas Aeneas.Std Result Refine.Flat aggregate_flat_verify_203

abbrev SumQ : Type := Array U64 9#usize
abbrev SumP : Type := Array U128 5#usize
theorem SumQ_length (a : SumQ) : a.val.length = dq := by simp
theorem SumP_length (a : SumP) : a.val.length = dp := by simp

variable [X : Ext]
/-- With no w1 in the statement, the public sums are returned. -/
theorem clear_none_spec {R : Type} (rn : run.Runner R) (st : statement.held.Statement) (slots xu : Slice fq.F) (r : R)
    (h : st.w1.length = 0) {p : ℕ → Fq} (hx : Pt IsF xu.val 8 p) :
    primes.held.clear_sums rn st slots xu r ⦃ o => ∃ c, o = .Ok c ∧ IsF c.val[0]! 0 ∧ IsF c.val[1]! 0 ⦄ := by
  unfold primes.held.clear_sums sides.plain.public_side sides.plain.public_side_loop
  have e : st.w1.len = 0#usize := UScalar.eq_of_val_eq (by simpa using h)
  rw [e]
  refine WP.spec_bind (Pₘ := fun o => o = some (Array.make 2#usize [fq.F.ZERO, fq.F.ZERO])) ?_ ?_
  · refine WP.spec_bind (fq_eq_table_spec xu hx (by omega)) fun eq _ => ?_
    refine WP.spec_bind (Rust.index_loop _ (fun _ v => v.val = []) (fun v => v.val = []) _ _ _ le_rfl rfl
      (fun i _ _ _ hi => absurd hi (by simp)) fun it it' v e hv => ?_) fun v hv => ?_
    · simp only [sides.plain.public_side_loop.body, e, bind_tc_ok]
      exact (WP.spec_ok _).2 ⟨_, rfl, hv⟩
    · unfold sides.plain.with_weights sides.plain.with_weights_loop
      have e : v.deref.len = 0#usize := UScalar.eq_of_val_eq (by simp [hv])
      dsimp only
      rw [e]
      refine Rust.index_loop _ (fun _ s => s = (fq.F.ZERO, fq.F.ZERO)) _ _ _ _ le_rfl rfl
        (fun i _ _ _ hi => absurd hi (by simp)) ?_
      rintro it it' _ e rfl
      simp only [sides.plain.with_weights_loop.body, e, bind_tc_ok]
      exact (WP.spec_ok _).2 ⟨_, rfl, rfl⟩
  · rintro _ rfl
    exact (WP.spec_ok _).2 ⟨_, rfl, IsF.zero, IsF.zero⟩

end Refine.Flat203.Code
