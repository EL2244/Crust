import Refine.Aggregate.Proof.Decode.Rows
open aggregate_verify.table.decode

namespace Refine.Aggregate.Load.Dec
open Aeneas Aeneas.Std Result Aeneas.Std.WP Refine.Aggregate.Packed.Dec aggregate_verify

theorem spread_spec (items : alloc.vec.Vec (U64 × field.E 4#usize)) (c : U64) (k : field.E 4#usize)
    (hc : c.val ≤ 60) (hl : items.val.length ≤ 4032) :
    sections.spread items c k ⦃ r => patR r = spread (patR items) c.val (lim k) ∧ r.val.length = items.val.length + 4 ⦄ := by
  unfold sections.spread sections.spread_loop
  refine iter_loop (fun s : alloc.vec.Vec (U64 × field.E 4#usize) => patR s) (fun l t => t.push (c.val + l, mulL (lim k) (atLimb l 1)))
    (fun i s => s.val.length = items.val.length + i) (by simp) rfl ?_ ?_
  · rintro l it it' s - hj e hs
    unfold sections.spread_loop.body
    simp only [e, bind_tc_ok] at *
    step as ⟨i, hi⟩
    have hi : i.val = l.val := by simp [hi]
    step as ⟨i1, h1⟩
    step with basis_lim as ⟨b, hb⟩
    step with mul_lim as ⟨m, hm⟩
    step as ⟨s', hs'⟩
    simp [patR, hs', arr_push, hs, h1, hi, hm, hb, Nat.add_assoc]
  · rintro it s e hs h
    unfold sections.spread_loop.body
    simp only [e, bind_tc_ok, spec_ok]
    refine ⟨_, rfl, ?_, by simpa using hs⟩
    rw [h]; rfl

theorem generated_spec (items : alloc.vec.Vec (U64 × field.E 4#usize)) (c l a z n : U64)
    (hl : l.val < 4) (ha : a.val < 64) (hz : z.val + n.val ≤ 64) (hc : c.val + n.val ≤ 64)
    (hi : items.val.length ≤ 4032) :
    sections.generated items c (l, a, z) n ⦃ r => patR r = generated (patR items) c.val l.val a.val z.val n.val ∧
      r.val.length = items.val.length + n.val ⦄ := by
  unfold sections.generated sections.generated_loop
  step as ⟨m, hm⟩
  have hm : m.val = n.val := by rw [hm]; exact cast_usize _ (by omega)
  refine iter_loop (fun s : alloc.vec.Vec (U64 × field.E 4#usize) => patR s)
    (fun j t => t.push (c.val + j, mulK (atLimb l.val 1) (frobInv (2 ^ (z.val + j)) a.val)))
    (fun i s => s.val.length = items.val.length + i) (by simp) rfl ?_ ?_
  · rintro j it it' s - hj e hs
    unfold sections.generated_loop.body
    simp only [e, bind_tc_ok] at *
    step as ⟨j1, h1⟩
    have h1 : j1.val = j.val := by simp [h1]
    step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    have hi1 : i1.val = l.val := by rw [hi1]; exact cast_usize _ (by omega)
    step with basis_lim as ⟨b, hb⟩
    step as ⟨i2, h2⟩
    step as ⟨i3, h3⟩
    rw [bit_word _ (by omega)] at h3
    step as ⟨i4, h4⟩
    have h4 : i4.val = a.val := by rw [h4]; exact UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
    step as ⟨i5, h5⟩
    step with mul_k_lim as ⟨e1, he⟩
    step as ⟨s', hs'⟩
    simp [patR, hs', arr_push, hs, hi, h1, he, hb, hi1, h5, h3, h2, h4, Nat.add_assoc]
  · rintro it s e hs h
    unfold sections.generated_loop.body
    simp only [e, bind_tc_ok, spec_ok]
    refine ⟨_, rfl, ?_, by rw [hs, hm]⟩
    rw [h, hm]; rfl

theorem read_item_spec (rd : Rd) (coefs : Slice (field.E 4#usize)) (items : alloc.vec.Vec (U64 × field.E 4#usize))
    (h : Good rd.s) (hl : items.val.length ≤ 4032) :
    sections.read_item CS rd coefs items ⦃ r rd' items' => IfOk r fun _ => Good rd'.s ∧
      items'.val.length ≤ items.val.length + 64 ∧
      readItem (arr lim coefs.val) 0 (patR items, cd rd.s) = (patR items', cd rd'.s) ⦄ := by
  unfold sections.read_item
  step as ⟨r, rd1, hr⟩
  refine tried hr fun x ⟨g1, e1⟩ => ?_
  dsimp only
  step as ⟨c, hc⟩
  step as ⟨i, hi⟩
  step as ⟨kind, hk⟩
  step as ⟨pay, hp⟩
  have hk : kind.val = x.val / 64 % 4 := by rw [hk, hi]
  simp only [readItem, e1]
  split
  · have : x.val / 64 % 4 = 0 := by scalar_tac
    step as ⟨r1, hr1⟩
    refine tried hr1 fun y e2 => ?_
    dsimp only
    step as ⟨s, hs⟩
    simp [this, g1, hs, patR, arr_push, hc, hp, e2]
  split
  · have : x.val / 64 % 4 = 1 := by scalar_tac
    have : ¬ x.val / 64 % 4 = 0 := by omega
    step as ⟨r1, hr1⟩
    refine tried hr1 fun y e2 => ?_
    dsimp only
    step as ⟨i1, h1⟩
    step as ⟨i2, h2⟩
    split
    · simp
    step with spread_spec as ⟨s, hs1, hs2⟩
    simp [*]
  split
  · have : x.val / 64 % 4 = 2 := by scalar_tac
    have : ¬ x.val / 64 % 4 = 0 := by omega
    have : ¬ x.val / 64 % 4 = 1 := by omega
    step as ⟨l, hl'⟩
    step as ⟨i1, h1⟩
    step as ⟨a, ha⟩
    step as ⟨z, hz⟩
    step as ⟨r, rd2, hr⟩
    refine tried hr fun n ⟨g2, e2⟩ => ?_
    dsimp only
    step as ⟨d, hd⟩
    have hd : d.val = 4 := by simp [hd]
    iterate 4 (split; · simp)
    step as ⟨i3, h3⟩
    split
    · simp
    step as ⟨i4, h4⟩
    split
    · simp
    step with generated_spec as ⟨s, hs1, hs2⟩
    have hn : n.val ≤ 64 := by scalar_tac
    refine ⟨g2, by omega, ?_⟩
    simp [*]
  · simp

@[step] theorem read_pattern_spec (rd : Rd) (coefs : Slice (field.E 4#usize)) (h : Good rd.s) :
    sections.read_pattern CS rd coefs ⦃ r rd' => IfOk r fun x =>
      Good rd'.s ∧ readPattern (arr lim coefs.val) (cd rd.s) = (patR x, cd rd'.s) ⦄ := by
  unfold sections.read_pattern sections.read_pattern_loop
  step as ⟨r, rd0, hr⟩
  refine tried hr fun n ⟨g0, e0⟩ => ?_
  dsimp only
  split
  · simp
  split
  · simp
  have hn : n.val ≤ 64 := by scalar_tac
  refine iter_loop (fun s : Rd × alloc.vec.Vec (U64 × field.E 4#usize) => (patR s.2, cd s.1.s))
    (readItem (arr lim coefs.val)) (fun i s => Good s.1.s ∧ s.2.val.length ≤ 64 * i) (by simp) ⟨g0, by simp⟩ ?_ ?_
  · rintro j it it' ⟨rd, a⟩ - hj e ⟨g, l⟩
    unfold sections.read_pattern_loop.body
    simp only [e, bind_tc_ok] at *
    step with read_item_spec as ⟨r, rd1, a1, hr⟩
    refine tried hr fun x ⟨g1, l1, e1⟩ => ?_
    simp only [spec_ok]
    exact ⟨trivial, g1, by omega, e1.symm⟩
  · rintro it ⟨rd1, a⟩ e ⟨g, l⟩ h
    unfold sections.read_pattern_loop.body
    simp only [e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, g, by rw [readPattern, e0]; exact h.symm⟩

@[step] theorem read_paid_pattern_spec (rd : Rd) (coefs : Slice (field.E 4#usize)) (budget : U64) (h : Good rd.s) :
    sections.read_paid_pattern CS rd coefs budget ⦃ r rd' _ => IfOk r fun x =>
      Good rd'.s ∧ readPattern (arr lim coefs.val) (cd rd.s) = (patR x, cd rd'.s) ⦄ := by
  unfold sections.read_paid_pattern
  step as ⟨r, rd1, hr⟩
  refine tried hr fun x ⟨g1, e1⟩ => ?_
  dsimp only
  step as ⟨r, bu1, hr⟩
  refine tried hr fun _ _ => ?_
  simp [g1, e1]

@[step] theorem read_patterns_spec (rd : Rd) (coefs : Slice (field.E 4#usize)) (budget : U64) (h : Good rd.s) :
    sections.read_patterns CS rd coefs budget ⦃ r rd' _ => IfOk r fun x =>
      Good rd'.s ∧ counted 3 (readPattern (arr lim coefs.val)) (cd rd.s) = (arr patR x.val, cd rd'.s) ⦄ := by
  unfold sections.read_patterns sections.read_patterns_loop
  step as ⟨r, rd0, hr⟩
  refine tried hr fun n ⟨g0, e0⟩ => ?_
  dsimp only
  refine iter_loop (fun s : Rd × U64 × alloc.vec.Vec (alloc.vec.Vec (U64 × field.E 4#usize)) =>
      (arr patR s.2.2.val, cd s.1.s))
    (more (readPattern (arr lim coefs.val))) (fun i s => Good s.1.s ∧ s.2.2.val.length = i) (by simp) ⟨g0, rfl⟩ ?_ ?_
  · rintro j it it' ⟨rd, bu, a⟩ - hj e ⟨g, l⟩
    unfold sections.read_patterns_loop.body
    simp only [e, bind_tc_ok] at *
    step as ⟨r, rd1, bu1, hr⟩
    refine tried hr fun x ⟨g1, e1⟩ => ?_
    dsimp only
    step as ⟨b, hb⟩
    simp [hb, g1, l, arr_push, more, e1]
  · rintro it ⟨rd1, bu, a⟩ e ⟨g, l⟩ h
    unfold sections.read_patterns_loop.body
    simp only [e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, g, by rw [counted, e0]; exact h.symm⟩

end Refine.Aggregate.Load.Dec
