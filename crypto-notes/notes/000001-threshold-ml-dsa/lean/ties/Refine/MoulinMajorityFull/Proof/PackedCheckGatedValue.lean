import Refine.MoulinMajorityFull.Proof.PackedCheckWeightsCode
import Rust.MoulinMajorityFull.Funs.PackedCheck
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_majority_full Finset

theorem value_at_spec (cs : Slice field.Fp) (x : field.Fp) (hc : ∀ y ∈ cs.val, FpOk y) (hx : FpOk x) :
    packed.check.value_at cs x ⦃ r => FpOk r ∧
      fpOf r = ∑ i ∈ range cs.val.length, fpOf (cs.val.getD i 0#u64) * fpOf x ^ i ⦄ := by
  unfold packed.check.value_at packed.check.value_at_loop
  have z := fp_zero
  refine loop.spec_decr_nat (fun (st : field.Fp × Usize) => st.2.val)
    (fun st => st.2.val ≤ cs.val.length ∧ FpOk st.1 ∧
      fpOf st.1 = ∑ i ∈ range (cs.val.length - st.2.val), fpOf (cs.val.getD (st.2.val + i) 0#u64) * fpOf x ^ i) _ _ _ ?_
    ⟨by simp [Slice.len], z.1, by simp [Slice.len, z.2]⟩
  rintro ⟨v, c⟩ ⟨hcl, hv, hval⟩
  dsimp only at hcl hv hval ⊢
  simp only [packed.check.value_at_loop.body]
  split
  · rename_i hpos
    have hpos' : 0 < c.val := by scalar_tac
    step as ⟨c1, hc1⟩
    step as ⟨f, hf1, hf2⟩
    step as ⟨f1, hf1'⟩
    step as ⟨v1, hv1, hv2⟩
    · rw [hf1']; exact hc _ (List.getElem_mem _)
    refine ⟨by omega, hv1, ?_, by omega⟩
    rw [hv2, hf2, hval, hf1']
    have e : cs.val.length - c1.val = (cs.val.length - c.val) + 1 := by omega
    rw [e, Finset.sum_range_succ', Finset.sum_mul]
    have hidx : c1.val < cs.val.length := by omega
    simp only [Nat.add_zero, pow_zero, mul_one, List.getD_eq_getElem _ _ hidx]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show c1.val + (i + 1) = c.val + i by omega, pow_succ]; ring
  · rename_i hz
    have hc0 : c.val = 0 := by scalar_tac
    refine ⟨hv, ?_⟩
    rw [hval, hc0]; simp
end Refine.MoulinMajorityFull.Packed
