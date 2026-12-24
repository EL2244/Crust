-- Copied by test/flat-copies.py. Do not edit.
import Refine.FlatRegistered.Proof.Same.RegTree
import Refine.FlatRegistered.Proof.Same.Link
import Refine.Flat203.Proof.Math.Powers
/-! # The bases of the tree of powers, and its leaves -/
noncomputable section
namespace Refine.FlatRegistered.Code
open Aeneas Aeneas.Std Result Finset Rust Aggregate.Iop Refine.Aggregate Refine.Flat aggregate_flat_verify_registered
open Aggregate.Registered (Pub Mid base bits bitAt generator)
open Aggregate.Flat (cat eqR)
variable {n : ℕ} {p q : ℕ → L}

theorem pt_deref {α β : Type} [Inhabited α] {R : α → β → Prop} {v : alloc.vec.Vec α} {n : ℕ} {f : ℕ → β}
    (h : Pt R v.val n f) : Pt R (alloc.vec.Vec.deref v).val n f := by rwa [deref_val]
theorem power_ring_bits : registered.RING_BITS.val = 23 := by simp [registered.RING_BITS]
theorem power_digest_bits : registered.DIGEST_BITS = ok 41#usize := by
  simp only [registered.DIGEST_BITS, fp.BITS]
  exact congrArg ok (UScalar.eq_of_val_eq (by simp))
theorem power_count : registered.powers.POWERS.val = 23 := by simp [registered.powers.POWERS, registered.RING_BITS]
theorem power_blocks : registered.powers.BLOCKS.val = 4 := by simp [registered.powers.BLOCKS]
theorem power_digit_bits : registered.powers.DIGIT_BITS.val = 14 := by simp [registered.powers.DIGIT_BITS]
theorem power_digits_spec : registered.powers.DIGITS ⦃ r => r.val = 3 ⦄ := by
  have := power_digit_bits
  simp only [registered.powers.DIGITS, power_digest_bits, bind_tc_ok]
  step as ⟨r, hr⟩
  rw [hr, this]
theorem power_digest_at : registered.powers.DIGEST_AT ⦃ r => r.val = 207 ⦄ := by
  have := power_ring_bits
  have : fq.DEGREE.val = 9 := fq_DEGREE
  simp only [registered.powers.DIGEST_AT]
  step*
theorem power_bases : registered.powers.BASES ⦃ r => r.val = 24 ⦄ := by
  have : fq.DEGREE.val = 9 := fq_DEGREE
  have : fp.DEGREE.val = 5 := fp_DEGREE
  simp only [registered.powers.BASES]
  step with power_digits_spec as ⟨i, hi⟩
  step*
theorem power_block_bits : registered.powers.LOG_BLOCK_BITS ⦃ r => r.val = 8 ⦄ := by
  have : registered.powers.LOG_BLOCK_WORDS.val = 2 := by simp [registered.powers.LOG_BLOCK_WORDS]
  simp only [registered.powers.LOG_BLOCK_BITS]
  step*

theorem power_base_spec (g : Usize) (hg : g.val < 24) : registered.powers.base g ⦃ b =>
    (b.block.val, b.field.val, b.first.val, b.degree.val, b.width.val) = base g.val ∧ b.at.val = bitAt g.val 0 ∧
      b.bits.val = bits g.val ⦄ := by
  have := power_ring_bits
  have := power_digit_bits
  have : fq.DEGREE.val = 9 := fq_DEGREE
  have : fp.DEGREE.val = 5 := fp_DEGREE
  unfold registered.powers.base
  simp only [power_digest_bits, bind_tc_ok]
  split
  · have h : g.val < 9 := by scalar_tac
    step as ⟨i, hi⟩
    simp [base, bitAt, bits, *]
  · have h : ¬ g.val < 9 := by scalar_tac
    step as ⟨i, hi⟩
    step with power_digits_spec as ⟨d, hd⟩
    step as ⟨f, hf⟩
    step as ⟨i2, hi2⟩
    step with power_digits_spec as ⟨d', hd'⟩
    step as ⟨t, ht⟩
    have ht' : t.val = (g.val - 9) % 3 := by simp [*]
    have hf' : f.val = (g.val - 9) / 3 := by simp [*]
    step as ⟨i4, hi4⟩
    step as ⟨w, hw⟩
    step as ⟨i6, hi6⟩
    step as ⟨i8, hi8⟩
    step with power_digest_at as ⟨i9, hi9⟩
    step as ⟨i10, hi10⟩
    step as ⟨i11, hi11⟩
    step as ⟨i12, hi12⟩
    split <;> simp only [WP.spec_ok, base, bitAt, bits, if_neg h, Prod.mk.injEq] <;>
      refine ⟨⟨by scalar_tac, hf', by assumption, by assumption, rfl⟩, by scalar_tac, ?_⟩ <;> split <;> scalar_tac
theorem power_base_facts (g : ℕ) (hg : g < 24) : (base g).2.1 < (base g).2.2.2.1 ∧ (base g).2.2.1 + (base g).2.2.2.1 ≤ 14 ∧
    (base g).2.2.2.2 ≤ 41 ∧ (base g).2.2.2.2 * (base g).2.2.2.1 ≤ 256 ∧ bitAt g 0 + bits g ≤ 412 := by
  unfold base bitAt bits; split <;> simp <;> (try split) <;> omega
theorem power_bit_spec (g a : Usize) (hg : g.val < 24) : registered.powers.bit g a ⦃ r =>
    r.map (·.val) = if a.val < bits g.val then some (bitAt g.val a.val) else none ⦄ := by
  have := power_base_facts g hg
  unfold registered.powers.bit
  step with power_base_spec g hg as ⟨b, _, h2, h3⟩
  split
  · have h : a.val < bits g.val := by scalar_tac
    step as ⟨i, hi⟩
    rw [if_pos h, Option.map_some, hi, h2]
    unfold bitAt; split <;> rfl
  · have h : ¬ a.val < bits g.val := by scalar_tac
    simp [h]
theorem power_generator_spec (g u : Usize) (hg : g.val < 24) (hu : u.val < (base g.val).2.2.2.1) :
    registered.powers.generator g u ⦃ s twice => s.val = (generator g.val u.val).1 ∧ s.val < 14 ∧
      twice.toNat = (generator g.val u.val).2 - 1 ⦄ := by
  have := power_base_facts g hg
  unfold registered.powers.generator
  step with power_base_spec g hg as ⟨b, h1, _, _⟩
  simp only [generator, ← h1] at *
  step as ⟨i, hi⟩
  split
  · have h : u.val + b.field.val < b.degree.val := by scalar_tac
    step*
    simp [h]; omega
  · have h : ¬ u.val + b.field.val < b.degree.val := by scalar_tac
    step*
    simp [h]; omega

theorem at_power_spec (bs ws : Slice e.E) (a : Usize) (hb : Pt IsL bs.val 32 p) (hw : Pt IsL ws.val n q) (hn : 412 ≤ n) :
    registered.powers.at_power bs ws a ⦃ r => toL r = Flat203.Reg.atPower p q a.val ⦄ := by
  unfold registered.powers.at_power registered.powers.at_power_loop
  step with power_bases as ⟨b, hb'⟩
  refine range_loop _ 24 (fun k x => toL x = ∑ g ∈ range k, if a.val < bits g then p g * q (bitAt g a.val) else 0) _ _ _ hb'
    (by simp) (by simp [toL_ZERO]) ?_ ?_
  · intro i it it' x hi h hx
    simp only [registered.powers.at_power_loop.body, h, bind_tc_ok]
    step with power_bit_spec i a hi as ⟨o, ho⟩
    rw [sum_range_succ]
    by_cases c : a.val < bits i.val
    · have := power_base_facts i hi
      have : bitAt i.val a.val = bitAt i.val 0 + a.val := by unfold bitAt; split <;> rfl
      rw [if_pos c] at ho ⊢
      obtain ⟨k, rfl, hk⟩ := Option.map_eq_some_iff.1 ho
      step with slice_get hb i (by omega) as ⟨u, hu⟩
      step with slice_get hw k (by omega) as ⟨v, hv⟩
      step as ⟨y, hy⟩
      step as ⟨z, hz⟩
      exact ⟨z, rfl, by rw [hz, hy, hu, hv, hx, hk]⟩
    · rw [if_neg c] at ho ⊢
      obtain rfl := Option.map_eq_none_iff.1 ho
      exact (WP.spec_ok _).2 ⟨x, rfl, by rw [hx, add_zero]⟩
  · intro it x h hx
    simp only [registered.powers.at_power_loop.body, h, bind_tc_ok]
    exact ⟨x, rfl, hx⟩

theorem frobenius_sum_spec (ya : Array e.E 23#usize) (h : Pt IsL ya.val 23 p) :
    registered.powers.frobenius_sum ya ⦃ r => toL r = ∑ i ∈ range 23, p i ^ 2 ^ i ⦄ := by
  have c := power_count
  unfold registered.powers.frobenius_sum registered.powers.frobenius_sum_loop
  refine range_loop _ 23 (fun k x => toL x = ∑ i ∈ range k, p (23 - k + i) ^ 2 ^ i) _ _ _ c (by simp) (by simp [toL_ZERO]) ?_ ?_
  · intro i it it' x hi e hx
    simp only [registered.powers.frobenius_sum_loop.body, e, bind_tc_ok]
    step as ⟨y, hy⟩
    step as ⟨j, hj⟩
    step as ⟨k, hk⟩
    step as ⟨u, hu⟩
    step as ⟨z, hz⟩
    have := h.get (i := k.val) (by simp; omega)
    refine ⟨z, rfl, ?_⟩
    rw [hz, hy, hx, hu, this, ← Flat203.Reg.frobenius_step p 23 i hi, hk, hj, c]
  · intro it x e hx
    simp only [registered.powers.frobenius_sum_loop.body, e, bind_tc_ok]
    exact ⟨x, rfl, by simpa using hx⟩

theorem raised_base_spec (x : e.E) : registered.powers.raised x ⦃ r => Pt IsL r.val 42 fun i => 1 + toL x ^ 2 ^ i ⦄ := by
  unfold registered.powers.raised registered.powers.raised_loop
  simp only [power_digest_bits, bind_tc_ok]
  step as ⟨m, hm⟩
  refine range_loop _ 42 (fun k s => Pt IsL s.1.val k (fun i => 1 + toL x ^ 2 ^ i) ∧ toL s.2 = toL x ^ 2 ^ k) _ _ _ (by simpa using hm)
    (by simp) ⟨Pt.nil, by simp⟩ ?_ ?_
  · rintro i it it' ⟨out, y⟩ hi e ⟨ho, hy⟩
    simp only [registered.powers.raised_loop.body, e, bind_tc_ok]
    have := ho.1
    step as ⟨u, hu⟩
    step as ⟨out', ho'⟩
    step as ⟨z, hz⟩
    refine ⟨(out', z), rfl, ?_, by rw [hz, hy, ← pow_mul, ← pow_succ]⟩
    rw [ho']
    exact (ho.push (y := 1 + toL x ^ 2 ^ i.val) (hu.trans (by rw [hy]))).congr fun j _ => by
      rw [Function.update_apply]; split <;> simp [*]
  · rintro it ⟨out, y⟩ e ⟨ho, -⟩
    simp only [registered.powers.raised_loop.body, e, bind_tc_ok]
    exact ⟨out, rfl, ho⟩
/-- The lists hold the squares of each base, plus one. -/
abbrev AreRaised (v : alloc.vec.Vec e.E) (y : L) : Prop := Pt IsL v.val 42 fun i => 1 + y ^ 2 ^ i
theorem raised_each_spec (eta : Array e.E 14#usize) (h : Pt IsL eta.val 14 p) :
    registered.powers.raised_each eta ⦃ r => Pt AreRaised r.val 14 p ⦄ := by
  unfold registered.powers.raised_each registered.powers.raised_each_loop
  step with ROW_WORDS_spec as ⟨m, hm⟩
  refine range_loop _ 14 (fun k s => Pt AreRaised s.val k p) _ _ _ hm (by simp) Pt.nil ?_ ?_
  · intro i it it' out hi e ho
    simp only [registered.powers.raised_each_loop.body, e, bind_tc_ok]
    have := ho.1
    step as ⟨u, hu⟩
    step with raised_base_spec u as ⟨v, hv⟩
    step as ⟨out', ho'⟩
    have hp := h.get (i := i.val) (by simp; omega)
    refine ⟨out', rfl, ?_⟩
    rw [ho']
    exact (ho.push (y := p i.val) (by rw [← hp, ← hu]; exact hv)).congr fun j _ => by rw [Function.update_eq_self]
  · intro it out e ho
    simp only [registered.powers.raised_each_loop.body, e, bind_tc_ok]
    exact ⟨out, rfl, ho⟩
theorem base_leaves_spec (g : Usize) (hg : g.val < 24) (low : Slice e.E) (rs : Slice (alloc.vec.Vec e.E))
    (hl : Pt IsL low.val 256 q) (hr : Pt AreRaised rs.val 14 p) : registered.powers.base_leaves g low rs ⦃ r =>
      toL r = Flat203.Reg.baseLeaves p q g.val (base g.val).2.2.2.1 ⦄ := by
  obtain ⟨-, -, f3, f4, -⟩ := power_base_facts g hg
  unfold registered.powers.base_leaves registered.powers.base_leaves_loop
  step with power_base_spec g hg as ⟨b, h1, _, _⟩
  have hd : b.degree.val = (base g.val).2.2.2.1 := by rw [← h1]
  have hw : b.width.val = (base g.val).2.2.2.2 := by rw [← h1]
  refine range_loop _ _ (fun k x => toL x = Flat203.Reg.baseLeaves p q g.val k) _ _ _ hd (by simp)
    (by simp [toL_ZERO, Flat203.Reg.baseLeaves]) ?_ ?_
  · intro u it it' x hu e hx
    simp only [registered.powers.base_leaves_loop.body, e, bind_tc_ok]
    step with power_generator_spec g u hg hu as ⟨s, twice, hs, hs', ht⟩
    have : b.width.val * (u.val + 1) ≤ 256 := by rw [hw]; exact (Nat.mul_le_mul_left _ hu).trans f4
    rw [Nat.mul_succ] at this
    step as ⟨a, ha⟩
    step as ⟨fr, hfr⟩
    have hfr' : fr.val = twice.toNat := by rw [hfr]
    have : twice.toNat ≤ 1 := Bool.toNat_le _
    step as ⟨i1, hi1⟩
    refine WP.spec_bind (hl.between a i1 (by omega) (by omega)) fun s1 hs1 => ?_
    have := hr.1
    step as ⟨v, hv⟩
    step as ⟨i2, hi2⟩
    have hv' : AreRaised v (p s.val) := hv ▸ hr.get _
    refine WP.spec_bind (Pt.between (s := v.slice) hv' fr i2 (by omega) (by omega)) fun s2 hs2 => ?_
    step with dot_spec s1 s2 hs1 hs2 as ⟨y, hy⟩
    step as ⟨z, hz⟩
    refine ⟨z, rfl, ?_⟩
    rw [hz, hy, hx, Flat203.Reg.baseLeaves, Flat203.Reg.baseLeaves, sum_range_succ, hi1, hi2, Nat.add_sub_cancel_left,
      Nat.add_sub_cancel_left, min_self, ha, hfr', ht, hs, hw]
  · intro it x e hx
    simp only [registered.powers.base_leaves_loop.body, e, bind_tc_ok]
    exact ⟨x, rfl, hx⟩
theorem leaf_table_spec [Fintype L] (eta : Array e.E 14#usize) (point : Slice e.E) (h : Pt IsL eta.val 14 p)
    (hp : Pt IsL point.val 13 q) : registered.powers.leaf_table eta point ⦃ r =>
      toL r = Flat.ext 13 (Aggregate.Registered.Rows.square p) q ⦄ := by
  unfold registered.powers.leaf_table registered.powers.leaf_table_loop
  step with power_block_bits as ⟨i, hi⟩
  refine WP.spec_bind (hp.upto i (by omega)) fun s hs => ?_
  rw [hi] at hs
  step with eq_table_spec s hs (by omega) as ⟨low, hlow⟩
  step with power_block_bits as ⟨i1, hi1⟩
  refine WP.spec_bind (hp.past i1 (by omega)) fun s1 hs1 => ?_
  rw [hi1] at hs1
  step with eq_table_spec s1 hs1 (by omega) as ⟨high, hhigh⟩
  step with raised_each_spec eta h as ⟨rs, hrs⟩
  step as ⟨one, h1⟩
  step with power_bases as ⟨b, hb⟩
  rw [Flat203.Reg.leaves_eq]
  refine range_loop _ 24 (fun k x => toL x = 1 + ∑ g ∈ range k, eqv 5 (drop 8 q) g *
    Flat203.Reg.baseLeaves p (eqv 8 q) g (base g).2.2.2.1) _ _ _ hb (by simp) (by simp [h1]) ?_ ?_
  · intro g it it' x hg e hx
    simp only [registered.powers.leaf_table_loop.body, e, bind_tc_ok, alloc.vec.Vec.index_slice_index]
    step with hhigh.vec_at g (by omega) as ⟨u, hu⟩
    step with base_leaves_spec g hg _ _ (pt_deref hlow) (pt_deref hrs) as ⟨v, hv⟩
    step as ⟨y, hy⟩
    step as ⟨z, hz⟩
    exact ⟨z, rfl, by rw [hz, hy, hu, hv, hx, sum_range_succ, add_assoc]; rfl⟩
  · intro it x e hx
    simp only [registered.powers.leaf_table_loop.body, e, bind_tc_ok]
    exact ⟨x, rfl, hx⟩

end Refine.FlatRegistered.Code
