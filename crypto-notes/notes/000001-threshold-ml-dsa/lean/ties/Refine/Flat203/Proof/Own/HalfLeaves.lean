import Refine.Flat203.Proof.Same.Leaves
import Refine.Flat203.Proof.Three
/-! # The tests on rows and on leaves in the half form -/
noncomputable section
namespace Refine.Flat203.Code
open Aeneas Aeneas.Std Result Aggregate.Iop Refine.Flat Refine.Flat.Tape aggregate_flat_verify_203
open Aggregate.Flat (eqR)
variable (H : Aggregate.Half.Data) (x : Points Fq Fp) (l : Linked L) (w : ℕ → Fq)

theorem half_ring : (fun i => raised l 0 A.d (H.power A B (sums x l w) i)) = ringLeaves .Half H.toDigested x l w := by
  funext i
  unfold ringLeaves leafTable
  rw [show ringPart .Half = halfPart from rfl, halfPart]
  split
  · rename_i hx
    split
    · rename_i hπ
      refine raised_mul A l 0 _ _ fun t ht => ?_
      rw [Nat.zero_add]
      exact (if_pos hx).trans ((if_pos ht).trans (if_pos hπ))
    · rename_i hπ
      refine raised_zero l 0 _ fun t ht => ?_
      rw [Nat.zero_add]
      exact (if_pos hx).trans ((if_pos ht).trans (if_neg hπ))
  · rename_i hx
    exact raised_zero l 0 _ fun t _ => if_neg hx
theorem half_digest : (fun i => raised l A.d B.d (H.power A B (sums x l w) i)) = digestLeaves .Half H.toDigested x l := by
  funext i
  unfold digestLeaves leafTable places
  rw [digitPart_half]
  split
  · rename_i hx
    split
    · rename_i hπ
      refine raised_mul B l _ _ _ fun t _ => ?_
      refine (if_pos hx).trans ((if_neg (Nat.le_add_right A.d t).not_gt).trans ((if_pos hπ).trans ?_))
      rw [Nat.add_sub_cancel_left]; rfl
    · rename_i hπ
      exact raised_zero l _ _ fun t _ => (if_pos hx).trans ((if_neg (Nat.le_add_right A.d t).not_gt).trans (if_neg hπ))
  · rename_i hx
    exact raised_zero l _ _ fun t _ => if_neg hx

variable [X : Ext] {H x l}
theorem half_leaves_spec {R : Type} (rn : run.Runner R) (r : R) {st : statement.held.Statement} {pts : primes.Rounds}
    {lk : link.held.Link} {sd : primes.held.Sides} {start : Fp → Fp} (hpin : PinIs st.pin true H.toDigested)
    (hf : st.pin.form = .Half) (hslots : st.slots ⦃ i => i.val = H.slots ⦄) (hp : RoundsIs pts H.n 4 true start x)
    (hl : LinkIs lk true H.toDigested x l) (hsd : SidesIs sd true H.toDigested x 11 (halfWeight H x) (halfRing H x)) :
    held.leaves rn st pts lk sd r ⦃ out => (out = .Ok () ∧ HalfTests H x l) ∨ ∃ k, out = .Err k ∧ ¬ HalfTests H x l ⦄ :=
  leaves_spec rn r hpin hslots hp hl (by rw [hf]; exact hsd) (by rw [hf]; exact half_ring H x l _)
    (by rw [hf]; exact half_digest H x l _)

end Refine.Flat203.Code
