-- Copied by test/flat-copies.py. Do not edit.
import Refine.FlatRegistered.Proof.Same.Fq
import Refine.FlatRegistered.Proof.Same.Fp
/-! # Sums and tests of equality in the fields over the primes -/
noncomputable section
namespace Refine.FlatRegistered.Code
open Aeneas Aeneas.Std Result Finset Aggregate.Iop Refine.Aggregate Refine.Flat Rust aggregate_flat_verify_registered

section
variable {a b : fq.F} {x y : Fq}
theorem addq_spec (u v : U32) (hu : u.val < 8380417) (hv : v.val < 8380417) :
    fq.addq u v ⦃ r => r.val < 8380417 ∧ (r.val : Fq) = u.val + v.val ⦄ := by
  unfold fq.addq
  have := Q_val
  step as ⟨s, hs⟩
  split
  · step as ⟨r, h1, h2⟩
    refine ⟨by omega, ?_⟩
    rw [h1, Nat.cast_sub h2, hs, Q_val, Nat.cast_add, cast_self (m := 8380417), sub_zero]
  · simp only [WP.spec_ok]
    exact ⟨by scalar_tac, by rw [hs, Nat.cast_add]⟩
theorem fq_add_spec (ha : IsF a x) (hb : IsF b y) :
    fq.F.Insts.CoreOpsArithAddFF.add a b ⦃ r => IsF r (x + y) ⦄ := by
  unfold fq.F.Insts.CoreOpsArithAddFF.add fq.F.Insts.CoreOpsArithAddFF.add_loop
  refine WP.spec_bind (fill_packed (fun o => (a, b, o)) _
    (fun t v => v.val < 8380417 ∧ (v.val : Fq) = a.val[t]!.val + b.val[t]!.val) _ _ (fq_DEGREE.trans_le le_rfl) ?_ ?_) fun r h => ?_
  · intro i it it' o hi e
    rw [fq_DEGREE] at hi
    simp only [fq.F.Insts.CoreOpsArithAddFF.add_loop.body, e, bind_tc_ok]
    step with F_index a i hi as ⟨u, hs⟩
    subst hs
    step with F_index b i hi as ⟨v, hs⟩
    subst hs
    step with addq_spec _ _ (ha.2 _ hi) (hb.2 _ hi) as ⟨w, h1, h2⟩
    step with F_update o i w hi as ⟨z, hs⟩
    subst hs
    exact ⟨w, h1, h2, rfl⟩
  · intro it it' o e
    simp [fq.F.Insts.CoreOpsArithAddFF.add_loop.body, e]
  · rw [fq_DEGREE] at h
    exact (WP.spec_ok _).2 ⟨ha.1 ▸ hb.1 ▸ of_add fun t ht => (h t ht).2, fun t ht => (h t ht).1⟩
theorem fq_eq_spec (ha : IsF a x) (hb : IsF b y) :
    fq.F.Insts.CoreCmpPartialEqF.eq a b ⦃ r => r = true ↔ x = y ⦄ := by
  obtain ⟨r, hr, h⟩ := WP.spec_imp_exists (core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqU32
    (Array.to_slice a) (Array.to_slice b) fun x y => by simp)
  have : fq.F.Insts.CoreCmpPartialEqF.eq a b = ok r := by
    rw [← hr]
    simp [fq.F.Insts.CoreCmpPartialEqF.eq, core.array.equality.PartialEqArray.eq, core.slice.cmp.PartialEqSlice.eq]
  rw [this, WP.spec_ok, h, Slice.eq_iff, ← ha.inj hb]
  exact ⟨fun h => Aeneas.Std.Array.ext _ _ (by simpa using h), fun h => by rw [h]⟩
theorem fq_copy (a : fq.F) : fq.F.Insts.CoreMarkerCopy.cloneInst.clone a = ok a := rfl
end

section
variable {a b : fp.Fp} {x y : Fp}
theorem addp_spec (u v : U64) (hu : u.val < Aggregate.Flat.p) (hv : v.val < Aggregate.Flat.p) :
    fp.addp u v ⦃ r => r.val < Aggregate.Flat.p ∧ (r.val : Fp) = u.val + v.val ⦄ := by
  unfold fp.addp
  have := p_val
  step as ⟨s, hs⟩
  step with P_spec as ⟨q, hq⟩
  split
  · step with P_spec as ⟨q', hq'⟩
    step as ⟨r, h1, h2⟩
    refine ⟨by omega, ?_⟩
    rw [h1, Nat.cast_sub h2, hs, hq', Nat.cast_add, cast_self (m := Aggregate.Flat.p), sub_zero]
  · simp only [WP.spec_ok]
    exact ⟨by scalar_tac, by rw [hs, Nat.cast_add]⟩
theorem fp_add_spec (ha : IsG a x) (hb : IsG b y) :
    fp.Fp.Insts.CoreOpsArithAddFpFp.add a b ⦃ r => IsG r (x + y) ⦄ := by
  unfold fp.Fp.Insts.CoreOpsArithAddFpFp.add fp.Fp.Insts.CoreOpsArithAddFpFp.add_loop
  refine WP.spec_bind (fill_packed (fun o => (a, b, o)) _
    (fun t v => v.val < Aggregate.Flat.p ∧ (v.val : Fp) = a.val[t]!.val + b.val[t]!.val) _ _ (fp_DEGREE.trans_le le_rfl) ?_ ?_) fun r h => ?_
  · intro i it it' o hi e
    rw [fp_DEGREE] at hi
    simp only [fp.Fp.Insts.CoreOpsArithAddFpFp.add_loop.body, e, bind_tc_ok]
    step with Fp_index a i hi as ⟨u, hs⟩
    subst hs
    step with Fp_index b i hi as ⟨v, hs⟩
    subst hs
    step with addp_spec _ _ (ha.2 _ hi) (hb.2 _ hi) as ⟨w, h1, h2⟩
    step with Fp_update o i w hi as ⟨z, hs⟩
    subst hs
    exact ⟨w, h1, h2, rfl⟩
  · intro it it' o e
    simp [fp.Fp.Insts.CoreOpsArithAddFpFp.add_loop.body, e]
  · rw [fp_DEGREE] at h
    exact (WP.spec_ok _).2 ⟨ha.1 ▸ hb.1 ▸ of_add fun t ht => (h t ht).2, fun t ht => (h t ht).1⟩
theorem fp_eq_spec (ha : IsG a x) (hb : IsG b y) :
    fp.Fp.Insts.CoreCmpPartialEqFp.eq a b ⦃ r => r = true ↔ x = y ⦄ := by
  obtain ⟨r, hr, h⟩ := WP.spec_imp_exists (core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqU64
    (Array.to_slice a) (Array.to_slice b) fun x y => by simp)
  have : fp.Fp.Insts.CoreCmpPartialEqFp.eq a b = ok r := by
    rw [← hr]
    simp [fp.Fp.Insts.CoreCmpPartialEqFp.eq, core.array.equality.PartialEqArray.eq, core.slice.cmp.PartialEqSlice.eq]
  rw [this, WP.spec_ok, h, Slice.eq_iff, ← ha.inj hb]
  exact ⟨fun h => Aeneas.Std.Array.ext _ _ (by simpa using h), fun h => by rw [h]⟩
theorem fp_copy (a : fp.Fp) : fp.Fp.Insts.CoreMarkerCopy.cloneInst.clone a = ok a := rfl
end

end Refine.FlatRegistered.Code
