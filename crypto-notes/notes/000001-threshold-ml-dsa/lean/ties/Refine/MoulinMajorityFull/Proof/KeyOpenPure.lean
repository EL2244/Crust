import Refine.MoulinMajorityFull.Proof.CodeLoop
import Refine.MoulinMajorityFull.Proof.MovedBase
import Rust.MoulinMajorityFull.Funs.Key
open Common
open moulin_majority_full.key
noncomputable section
namespace Refine.MoulinMajorityFull
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full

@[step] theorem listed_spec (tz : core.result.Result (alloc.vec.Vec field.Fp) End) (fits : Bool) :
    key.listed tz fits ⦃ r => r = match tz with
      | .Ok _ => if fits then .Ok () else .Err (.Failed .OpenedDegree)
      | .Err e => .Err e ⦄ := by
  cases tz <;> cases fits <;> simp [key.listed, check, holds]

@[step] theorem reduced_spec (tz : Slice field.Fp) (h : ∀ a ∈ tz.val, FpOk a) :
    key.reduced tz ⦃ t => t.val.length = tz.val.length ∧ (∀ a ∈ t.val, FqOk a) ∧
      ∀ i < tz.val.length, valAt fqOf t.val i = ((valAt fpOf tz.val i).val : Fq) ⦄ := by
  unfold key.reduced
  refine Turns.span_loop _ (fun k (s : alloc.vec.Vec field.Fq) => s.val.length = k ∧ (∀ a ∈ s.val, FqOk a) ∧
    ∀ i < k, valAt fqOf s.val i = ((valAt fpOf tz.val i).val : Fq)) _ _ _ _ (by simp)
    ⟨by simp [alloc.vec.Vec.with_capacity], fun a ha => by simp [alloc.vec.Vec.with_capacity] at ha, by simp⟩ ?_ ?_
  · intro i it it' s hi e ⟨h1, h2, h3⟩
    unfold key.reduced_loop.body
    simp only [e, bind_tc_ok]
    step as ⟨x, hx⟩
    step as ⟨y, hy⟩
    step as ⟨f, f1, f2⟩
    step as ⟨s', hs'⟩
    have hi' : i.val < tz.val.length := by simpa using hi
    refine ⟨s', rfl, by simp [hs', h1], fun a ha => ?_, fun j hj => ?_⟩
    · rw [hs'] at ha
      rcases List.mem_append.1 ha with g | g
      · exact h2 a g
      · rw [List.mem_singleton.1 g]; exact f1
    · rw [hs']
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
      · rw [valAt_append_lt _ _ (by omega)]; exact h3 j hj
      · have hok : FpOk tz.val[i.val] := h _ (List.getElem_mem _)
        rw [valAt_concat _ _ h1, f2, hy, hx, valAt_getElem _ _ hi']
        unfold fpOf
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt hok]
  · intro it it' s e h
    unfold key.reduced_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using h⟩

theorem t27_loop_spec (tz : Slice field.Fp) (h0 : Bool) :
    check_key_size_loop ⟨0#usize, Slice.len tz⟩ tz h0 ⦃ r => (r = true ↔ h0 = true ∧ ∀ a ∈ tz.val, a.val < 8380417 * 2 ^ 20) ⦄ := by
  refine Turns.span_loop _ (fun k (s : Bool) => (s = true ↔ h0 = true ∧ ∀ a ∈ tz.val.take k, a.val < 8380417 * 2 ^ 20))
    _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' s hi e hs
    have hi' : i.val < tz.val.length := by simpa using hi
    have ht : tz.val.take (i.val + 1) = tz.val.take i.val ++ [tz.val[i.val]] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hi']; rfl
    unfold check_key_size_loop.body
    simp only [e, bind_tc_ok]
    cases s with
    | false =>
      simp only [Bool.false_eq_true, if_false]
      refine (spec_ok _).2 ⟨false, rfl, ?_⟩
      simp only [Bool.false_eq_true, false_iff, not_and] at hs ⊢
      intro h0' hall
      exact hs h0' fun a ha => hall a (by rw [ht]; exact List.mem_append_left _ ha)
    | true =>
      simp only [if_true]
      step as ⟨x, hx⟩
      step as ⟨y, hy⟩
      simp only [field.Q, lift, bind_tc_ok]
      step as ⟨z, hz1, hz2⟩
      · simp [key.QM_BITS]
      refine ⟨_, rfl, ?_⟩
      have hzv : z.val = 8380417 * 2 ^ 20 := by
        rw [hz1]; simp [key.QM_BITS, Nat.shiftLeft_eq, UScalar.cast_val_eq, U64.size, U64.numBits]
      rw [ht]
      simp only [decide_eq_true_eq, List.mem_append, List.mem_singleton]
      rw [show (y < z) ↔ y.val < z.val from Iff.rfl, hzv, hy, hx]
      constructor
      · intro hlt
        exact ⟨(hs.1 rfl).1, fun a ha => ha.elim ((hs.1 rfl).2 a) fun e => e ▸ hlt⟩
      · intro h
        exact h.2 _ (Or.inr rfl)
  · intro it it' s e h
    unfold check_key_size_loop.body
    simp only [e, bind_tc_ok]
    refine (spec_ok _).2 ⟨s, rfl, ?_⟩
    rwa [show (Slice.len tz).val = tz.val.length by simp, List.take_length] at h

@[step] theorem t27_spec (bits tz : Slice field.Fp) (hb : ∀ a ∈ bits.val, FpOk a) :
    check_key_size bits tz ⦃ r => r = if bits.val.length = 2 ∧ (∀ a ∈ bits.val, fpOf a = 1) ∧
      ∀ a ∈ tz.val, a.val < 8380417 * 2 ^ 20 then .Ok () else .Err (.Failed .KeySize) ⦄ := by
  have one_iff (a : field.Fp) (ha : FpOk a) : a = field.Fp.ONE ↔ fpOf a = 1 :=
    ⟨fun h => h ▸ fp_one_val, fun h => fpLaws.inj ha fp_one_ok (by rw [fpLaws_val, h, fp_one_val])⟩
  obtain ⟨h0, e0, hh0⟩ : ∃ h0 : Bool, (if Slice.len bits = 2#usize then (do
      let f ← Slice.index_usize bits 0#usize
      let b ← field.Fp.Insts.CoreCmpPartialEqFp.eq f field.Fp.ONE
      if b then do
        let f1 ← Slice.index_usize bits 1#usize
        field.Fp.Insts.CoreCmpPartialEqFp.eq f1 field.Fp.ONE
      else ok false) else ok false) = ok h0 ∧
      (h0 = true ↔ bits.val.length = 2 ∧ ∀ a ∈ bits.val, fpOf a = 1) := by
    by_cases hl : bits.val.length = 2
    · have e2 : Slice.len bits = 2#usize := UScalar.eq_of_val_eq (by simpa using hl)
      obtain ⟨a0, a1, hab⟩ : ∃ a0 a1, bits.val = [a0, a1] := by
        match h : bits.val, hl with
        | [a0, a1], _ => exact ⟨a0, a1, rfl⟩
      have g0 : FpOk a0 := hb _ (by simp [hab])
      have g1 : FpOk a1 := hb _ (by simp [hab])
      have i0 : Slice.index_usize bits 0#usize = ok a0 := by
        simp [Slice.index_usize, hab]
      have i1 : Slice.index_usize bits 1#usize = ok a1 := by
        simp [Slice.index_usize, hab]
      simp only [e2, if_true, i0, i1, bind_tc_ok, field.Fp.Insts.CoreCmpPartialEqFp.eq]
      by_cases c0 : a0 = field.Fp.ONE
      · rw [decide_eq_true c0]
        simp only [if_true]
        refine ⟨_, rfl, ?_⟩
        simp only [decide_eq_true_eq, hab, List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq,
          List.length_cons, List.length_nil, true_and]
        rw [one_iff a1 g1, (one_iff a0 g0).1 c0]
        simp
      · rw [decide_eq_false c0]
        simp only [Bool.false_eq_true, if_false]
        refine ⟨false, rfl, ?_⟩
        simp only [Bool.false_eq_true, false_iff, not_and, hab, List.mem_cons, List.mem_nil_iff, or_false,
          forall_eq_or_imp, forall_eq]
        intro _ h
        exact absurd ((one_iff a0 g0).2 h) c0
    · have e2 : Slice.len bits ≠ 2#usize := fun h => hl (by simpa using congrArg UScalar.val h)
      simp only [e2, if_false]
      exact ⟨false, rfl, by simp [hl]⟩
  unfold check_key_size
  dsimp only
  rw [e0]
  simp only [bind_tc_ok]
  step with t27_loop_spec tz h0 as ⟨h2, hh2⟩
  simp only [check, holds, bind_tc_ok]
  by_cases c : bits.val.length = 2 ∧ (∀ a ∈ bits.val, fpOf a = 1) ∧ ∀ a ∈ tz.val, a.val < 8380417 * 2 ^ 20
  · rw [if_pos (hh2.2 ⟨hh0.2 ⟨c.1, c.2.1⟩, c.2.2⟩)]
    exact (spec_ok _).2 (by rw [if_pos c])
  · have : h2 = false := by
      cases h2
      · rfl
      · have g := hh2.1 rfl
        exact absurd ⟨(hh0.1 g.1).1, (hh0.1 g.1).2, g.2⟩ c
    rw [this]
    exact (spec_ok _).2 (by rw [if_neg c])

theorem hcast_u32_i64 (x : U32) : (UScalar.hcast .I64 x).val = x.val := by
  have hx' : x.val < 2 ^ 32 := by scalar_tac
  simp only [UScalar.hcast_val_eq]
  rw [Int.bmod_def, Int.emod_eq_of_lt (by positivity) (by norm_num; omega), if_pos (by norm_num; omega)]

@[step] theorem centred_spec (x : field.Fq) (hx : FqOk x) : key.centred x ⦃ r => r.val = (fqOf x).valMinAbs ⦄ := by
  have hv : (fqOf x).val = x.val := by unfold fqOf; rw [ZMod.val_natCast, Nat.mod_eq_of_lt hx]
  unfold FqOk at hx
  have e1 := hcast_u32_i64 x
  have e2 := hcast_u32_i64 field.Q
  have eq : field.Q.val = 8380417 := by simp [field.Q]
  unfold key.centred
  simp only [field.Fq.value, lift, bind_tc_ok]
  step as ⟨i3, hi3⟩
  have q3 : i3.val = 4190208 := by rw [hi3, eq]
  rw [ZMod.valMinAbs_def_pos, hv]
  by_cases c : x > i3
  · have c' : x.val > 4190208 := by rw [← q3]; exact c
    simp only [c, if_true, bind_tc_ok]
    step as ⟨r, hr⟩
    have hc : ¬ x.val ≤ q / 2 := by simp [q]; omega
    rw [if_neg hc, hr, e1, e2, eq]
  · have c' : ¬ x.val > 4190208 := by rw [← q3]; exact c
    simp only [c, if_false, bind_tc_ok]
    step as ⟨r, hr⟩
    have hc : x.val ≤ q / 2 := by simp [q]; omega
    rw [if_pos hc, hr, e1]; simp

end Refine.MoulinMajorityFull
