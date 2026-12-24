import Refine.Flat.Proof.Same.HeldAbs
import Rust.FlatVerify.Funs.PrimesHeld
/-! # The arrays of unreduced sums, and the public sums of the whole form -/
noncomputable section
namespace Refine.Flat.Code
open Aeneas Aeneas.Std Result Refine.Flat aggregate_flat_verify

abbrev SumQ : Type := Array U64 6#usize
abbrev SumP : Type := Array U128 4#usize
theorem SumQ_length (a : SumQ) : a.val.length = dq := by simp
theorem SumP_length (a : SumP) : a.val.length = dp := by simp

variable [X : Ext]
/-- With no w1 in the statement, the public sums are returned. -/
theorem clear_none_spec {R : Type} (rn : run.Runner R) (st : statement.held.Statement) (slots xu : Slice fq.F) (r : R)
    (_ : st.w1.length = 0) {p : ℕ → Fq} (_ : Pt IsF xu.val 8 p) :
    primes.held.clear_sums rn st slots xu r ⦃ o => ∃ c, o = .Ok c ∧ IsF c.val[0]! 0 ∧ IsF c.val[1]! 0 ⦄ := by
  unfold primes.held.clear_sums
  exact (WP.spec_ok _).2 ⟨_, rfl, IsF.zero, IsF.zero⟩

end Refine.Flat.Code
