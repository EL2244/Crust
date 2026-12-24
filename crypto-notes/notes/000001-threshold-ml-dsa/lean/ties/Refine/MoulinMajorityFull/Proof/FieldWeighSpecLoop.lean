import Refine.MoulinMajorityFull.Proof.FieldWeighSpecBlocks
namespace Refine.MoulinMajorityFull
open Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_majority_full Finset

section
variable {F W : Type} {I : field.Scalar F} {m : ℕ} {L : Laws I m} {E : field.Element W F}
  {K : Type} [_root_.Field K] [Algebra (ZMod m) K] {d : ℕ}

theorem weigh_blocks_loop_spec (A : ElemLaws L E K d) (x : K) (powers : Slice W) (hp : WeighPowers A x powers.val 256)
    (rows : Slice F) (hr : WeighRows A x rows.val (256 * d)) (hd' : d ≤ 32) (vector : Slice F)
    (hv : ∀ y ∈ vector.val, L.good y) (S B : K) (sum before : W) (start : Usize)
    (hst : start.val ≤ vector.val.length) (hs : A.good sum) (hb : A.good before)
    (hsv : A.val sum = S + B * weighed x ((vector.val.map L.val).take start.val))
    (hbv : A.val before = B * x ^ start.val) :
    field.weigh_blocks_loop I E powers rows vector sum before start ⦃ p => A.good p.1 ∧ A.good p.2 ∧
      A.val p.1 = S + B * weighed x (vector.val.map L.val) ∧ A.val p.2 = B * x ^ vector.val.length ⦄ := by
  unfold field.weigh_blocks_loop
  apply loop.spec_decr_nat (measure := fun p : W × W × Usize => vector.val.length - p.2.2.val)
    (inv := fun p : W × W × Usize => p.2.2.val ≤ vector.val.length ∧ A.good p.1 ∧ A.good p.2.1 ∧
      A.val p.1 = S + B * weighed x ((vector.val.map L.val).take p.2.2.val) ∧ A.val p.2.1 = B * x ^ p.2.2.val)
  · rintro ⟨s0, b0, j⟩ ⟨hj, hs0, hb0, hsv0, hbv0⟩
    simp only at hj hs0 hb0 hsv0 hbv0 ⊢
    unfold field.weigh_blocks_loop.body
    dsimp only
    split
    · step*
      have hvl : vector.len.val = vector.val.length := by simp [Slice.len]
      have hjl : j.val < vector.val.length := by have : j.val < vector.len.val := ‹j < vector.len›; omega
      have hend : (if i2 > field.BLOCK then j + field.BLOCK else ok vector.len) ⦃ e =>
          e.val = j.val + min 256 (vector.val.length - j.val) ⦄ := by
        split
        · have h1 : i2.val > 256 := by have : i2.val > field.BLOCK.val := ‹i2 > field.BLOCK›; rwa [weigh_block_val] at this
          step*
          rw [e_post, weigh_block_val]; omega
        · have h1 : ¬ i2.val > 256 := by have : ¬ i2.val > field.BLOCK.val := ‹¬ i2 > field.BLOCK›; rwa [weigh_block_val] at this
          simp only [spec_ok]; omega
      step with hend as ⟨e, he⟩
      step*
      have hel : e.val ≤ vector.val.length := by rw [he]; omega
      have hej : j.val < e.val := by rw [he]; omega
      have hsl : s.val.length = e.val - j.val := by have := s_post1; simpa [Slice.length] using this
      have hsg : ∀ y ∈ s.val, L.good y := by
        intro y hy; rw [s_post] at hy; simp only [List.slice] at hy
        exact hv y (List.mem_of_mem_drop (List.mem_of_mem_take hy))
      have hdeg := A.degree
      step with hdeg as ⟨i3, hi3⟩
      step with weigh_dots_spec A x rows s hr hsg (by rw [hsl, he]; omega) hd' i3 hi3 as ⟨dots, hdots⟩
      simp only [secret.Secret.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
      step with weigh_read_dots A x s.val dots.deref (by simpa [alloc.vec.Vec.deref] using hdots) as ⟨t, ht, htv⟩
      step with A.mul b0 t hb0 ht as ⟨t1, ht1, ht1v⟩
      step with A.add s0 t1 hs0 ht1 as ⟨sum1, hs1, hs1v⟩
      step*
      have ht2 : A.good t2 ∧ A.val t2 = x ^ (i5.val + 1) := by
        rw [t2_post]; exact hp.2 i5.val (by rw [i5_post, i4_post]; omega)
      step with A.mul b0 t2 hb0 ht2.1 as ⟨b1, hb1, hb1v⟩
      have htake : (vector.val.map L.val).take e.val = (vector.val.map L.val).take j.val ++ s.val.map L.val := by
        have h : (vector.val.map L.val).take (j.val + (e.val - j.val)) = (vector.val.map L.val).take j.val ++
            ((vector.val.map L.val).drop j.val).take (e.val - j.val) := List.take_add ..
        rw [Nat.add_sub_cancel' hej.le] at h
        rw [h, s_post]; simp only [List.slice, List.map_take, List.map_drop]
      have hlen : ((vector.val.map L.val).take j.val).length = j.val := by simp; omega
      refine ⟨hel, hs1, hb1, ?_, ?_, by omega⟩
      · rw [hs1v, hsv0, ht1v, hbv0, htv, htake, weighed_append, hlen]; ring
      · rw [hb1v, hbv0, ht2.2, i5_post, i4_post, mul_assoc, ← pow_add]; congr 2; omega
    · have hjl : j.val = vector.val.length := by
        have : ¬ j.val < vector.len.val := ‹¬ j < vector.len›; simp [Slice.len] at this; omega
      simp only [spec_ok]
      refine ⟨hs0, hb0, ?_, ?_⟩
      · rw [hsv0, hjl, ← List.length_map (f := L.val), List.take_length]
      · rw [hbv0, hjl]
  · exact ⟨hst, hs, hb, hsv, hbv⟩
theorem weigh_blocks_spec (A : ElemLaws L E K d) (x : K) (powers : Slice W) (hp : WeighPowers A x powers.val 256)
    (rows : Slice F) (hr : WeighRows A x rows.val (256 * d)) (hd' : d ≤ 32) (vector : Slice F)
    (hv : ∀ y ∈ vector.val, L.good y) (sum before : W) (hs : A.good sum) (hb : A.good before) :
    field.weigh_blocks I E powers rows vector sum before ⦃ p => A.good p.1 ∧ A.good p.2 ∧
      A.val p.1 = A.val sum + A.val before * weighed x (vector.val.map L.val) ∧
      A.val p.2 = A.val before * x ^ vector.val.length ⦄ := by
  unfold field.weigh_blocks
  exact weigh_blocks_loop_spec A x powers hp rows hr hd' vector hv _ _ sum before 0#usize (by simp) hs hb
    (by simp) (by simp)
end
end Refine.MoulinMajorityFull
