import Refine.MoulinMajorityFull.Proof.CheckSizes
import Refine.MoulinMajorityFull.Proof.CircuitHot
import Refine.MoulinMajorityFull.Proof.FieldRootsCode
import Refine.MoulinMajorityFull.Proof.FieldWide
import Refine.MoulinMajorityFull.Proof.FipsBitsMath
import Refine.MoulinMajorityFull.Proof.Mixer
import Refine.MoulinMajorityFull.Proof.PackedCheckFirst
import Refine.MoulinMajorityFull.Proof.PackedCheckTailFold
import Refine.MoulinMajorityFull.Proof.PackedCheckTailMath
import Refine.MoulinMajorityFull.Proof.ProgramNodeAt
import Refine.MoulinMajorityFull.Proof.ProgramRoundWeighLeft
import Refine.MoulinMajorityFull.Proof.Slots
open Moulin MoulinMajority MoulinMajority.Check MoulinMajority.Packed
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_majority_full Moulin.Proof Finset
open MoulinMajority.Check (weightAt)

theorem tailAdd_eq (k1 k2 a m : ℕ) (W T : ℕ → Kp) {n : ℕ} (hn : n < k2) (hat : a + m ≤ k1 * k2) :
    ∑ j ∈ range k1, W j * tailAt a m T (j * k2 + n) = tailAdd k2 a W T m n := by
  unfold tailAdd tailAt
  have hk : 0 < k2 := by omega
  rw [show (∑ j ∈ range k1, W j * (if a ≤ j * k2 + n ∧ j * k2 + n < a + m then T (j * k2 + n - a) else 0)) =
      ∑ j ∈ range k1, ∑ e ∈ range m, if a + e = j * k2 + n then W j * T e else 0 by
    refine sum_congr rfl fun j _ => ?_
    split_ifs with h
    · rw [sum_eq_single (j * k2 + n - a)]
      · rw [if_pos (by omega)]
      · intro e _ he; rw [if_neg (by omega)]
      · intro he; exact absurd (mem_range.2 (by omega)) he
    · rw [mul_zero]; symm
      apply sum_eq_zero; intro e he
      rw [if_neg (by have := mem_range.1 he; omega)]]
  rw [sum_comm]
  refine sum_congr rfl fun e he => ?_
  have he := mem_range.1 he
  split_ifs with h
  · rw [sum_eq_single ((a + e) / k2)]
    · rw [if_pos (by rw [← h]; exact (Nat.div_add_mod' (a + e) k2).symm)]
    · intro j _ hj; rw [if_neg (fun h' => hj (by rw [h']; symm; rw [Nat.mul_comm j k2, Nat.mul_add_div hk, Nat.div_eq_of_lt hn, add_zero]))]
    · intro hj; exact absurd (mem_range.2 ((Nat.div_lt_iff_lt_mul hk).2 (by omega))) hj
  · refine sum_eq_zero fun j _ => ?_
    rw [if_neg (fun h' => h (by rw [h', Nat.mul_comm j k2, Nat.mul_add_mod, Nat.mod_eq_of_lt hn]))]
def firstClaim {G : Setup} (t : MoulinMajority.Task G) (q : Run) (ρ σ : Kp) (pt : ℕ) : InnerProduct :=
  ⟨q.x' (polysPerUnit t), fun p => algebraMap Fp Kp (q.y' p) + tailAt (q.y.length + 1) (polysPerUnit t) (fun i => mixWeight t ρ σ i pt) p, 0⟩
def secondClaim (q : Run) (ρ : Kp) (W : (ℕ → Kp) × (ℕ → Fp) × Kp) : InnerProduct :=
  ⟨fun n => ρ ^ q.claims * W.1 n, fun p => algebraMap Fp Kp (W.2.1 p), q.z + ρ ^ q.claims * W.2.2⟩

end Refine.MoulinMajorityFull.Packed
