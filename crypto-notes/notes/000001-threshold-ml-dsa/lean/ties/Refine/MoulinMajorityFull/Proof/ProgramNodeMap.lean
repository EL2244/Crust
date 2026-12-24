import Refine.MoulinMajorityFull.Proof.ProgramNodeEval
open moulin_majority_full
noncomputable section
namespace Refine.MoulinMajorityFull.Prog.Node
open Aeneas Aeneas.Std Aeneas.Std.WP Result
open Classical Finset Shared.Games Moulin.Proof MoulinMajority Refine.MoulinMajorityFull
open moulin_majority_full.program (Program Wire)

theorem evaluate_loop2_spec (s : secret.Secret (alloc.vec.Vec field.Fp)) (lists : alloc.vec.Vec Wire)
    (out len : Usize) (input : program.Wires) (hol : out.val + len.val ≤ (s : alloc.vec.Vec field.Fp).val.length)
    (hl : len.val ≤ input.len.val) (hou : out.val < 2 ^ 32)
    (hw : ∀ i < len.val, (wv input).get (lists.val.map (·.val)) i < out.val)
    (hlist : input.listed.val ≠ 0 → 0 < len.val → input.at.val + len.val ≤ lists.val.length) :
    Program.evaluate_loop2 ⟨0#usize, len⟩ s lists out input ⦃ s' =>
      (s' : alloc.vec.Vec field.Fp).val.length = (s : alloc.vec.Vec field.Fp).val.length ∧
      (∀ w, (w < out.val ∨ out.val + len.val ≤ w) →
        (s' : alloc.vec.Vec field.Fp).val[w]? = (s : alloc.vec.Vec field.Fp).val[w]?) ∧
      ∀ i < len.val, (s' : alloc.vec.Vec field.Fp).val[out.val + i]? =
        (s : alloc.vec.Vec field.Fp).val[(wv input).get (lists.val.map (·.val)) i]? ⦄ := by
  unfold Program.evaluate_loop2
  refine Loop.range_loop _ len.val (fun k (t : secret.Secret (alloc.vec.Vec field.Fp)) =>
      (t : alloc.vec.Vec field.Fp).val.length = (s : alloc.vec.Vec field.Fp).val.length ∧
      (∀ w, (w < out.val ∨ out.val + k ≤ w) →
        (t : alloc.vec.Vec field.Fp).val[w]? = (s : alloc.vec.Vec field.Fp).val[w]?) ∧
      ∀ i < k, (t : alloc.vec.Vec field.Fp).val[out.val + i]? =
        (s : alloc.vec.Vec field.Fp).val[(wv input).get (lists.val.map (·.val)) i]?) _ _ _ rfl (by simp)
    ⟨rfl, fun _ _ => rfl, fun i hi => absurd hi (Nat.not_lt_zero _)⟩ ?_ ?_
  · intro i it it' t hi e ⟨h1, h2, h3⟩
    unfold Program.evaluate_loop2.body
    simp only [e, bind_tc_ok]
    have hrun : input.listed.val = 0 → input.at.val + input.step.val * i.val < 2 ^ 32 := fun e0 => by
      have := hw i.val hi
      simp only [wv, Wv.get, e0, if_true] at this
      omega
    have hlist' : input.listed.val ≠ 0 → input.at.val + i.val < (alloc.vec.Vec.deref lists).val.length := fun e0 => by
      have := hlist e0 (by omega); rw [deref_val]; omega
    step with wire_spec input _ i (by omega) hrun hlist' as ⟨wire, ew⟩
    rw [deref_val] at ew
    have hwo : wire.val < out.val := by rw [ew]; exact hw i.val hi
    step as ⟨hlt⟩
    simp only [secret.Secret.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
    have hwl : wire.val < (t : alloc.vec.Vec field.Fp).val.length := by rw [h1]; omega
    step as ⟨f, ef⟩
    simp only [secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut, bind_tc_ok]
    step as ⟨i1, ei1⟩
    have hil : i1.val < (t : alloc.vec.Vec field.Fp).val.length := by rw [h1]; omega
    step as ⟨x, back, ex, eback⟩
    have hv : (back f : alloc.vec.Vec field.Fp).val = (t : alloc.vec.Vec field.Fp).val.set i1.val f := by
      rw [eback, alloc.vec.Vec.set_val_eq]
    refine ⟨back f, rfl, by rw [hv, List.length_set, h1], fun w hw' => ?_, fun j hj => ?_⟩
    · rw [hv, List.getElem?_set_ne (by omega)]
      exact h2 w (by omega)
    · by_cases hji : j = i.val
      · subst hji
        have hs : (t : alloc.vec.Vec field.Fp).val[wire.val]? = some f := by
          rw [ef]; exact List.getElem?_eq_getElem hwl
        rw [hv, ← ei1, List.getElem?_set_self hil, ← hs, h2 wire.val (.inl hwo), ew]
      · rw [hv, List.getElem?_set_ne (by omega)]
        exact h3 j (by omega)
  · intro it t e ⟨h1, h2, h3⟩
    unfold Program.evaluate_loop2.body
    simp only [e, bind_tc_ok]
    exact ⟨t, rfl, h1, h2, h3⟩

theorem evaluate_map_spec (c : program.Program) (n : program.Node) (val : ℕ → Moulin.Fp) (z : program.Wires × program.By)
    (p : program.Mapping) (v : Wv) (hf : c.follows.val = 0) (hk : n.kind.val = 2) (hz : c.inputs.val[n.first.val]? = some z)
    (hm : c.maps.val[n.map.val]? = some p) (hv : IsW c z.1 v) (hl : n.len.val ≤ v.len) (ho : n.out.val + n.len.val ≤ (pts c).length)
    (hr : ∀ i < n.len.val, v.get (c.lists.val.map (·.val)) i < n.out.val ∧
      PointIs c (v.get (c.lists.val.map (·.val)) i) (val (v.get (c.lists.val.map (·.val)) i))) :
    c.evaluate n ⦃ c' => Fills c c' n.out.val n.len.val fun i =>
      (mapOf p).apply n.len.val (fun j => val (v.get (c.lists.val.map (·.val)) j)) i ⦄ := by
  unfold program.Program.evaluate
  have hf1 : ¬ c.follows = 1#usize := fun e => by rw [e] at hf; simp at hf
  rw [if_neg hf1]
  step as ⟨out, eo⟩
  have eo : out.val = n.out.val := by rw [eo, UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by scalar_tac)
  step as ⟨len, el⟩
  have el : len.val = n.len.val := by rw [el, UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by scalar_tac)
  have hk0 : ¬ n.kind = program.TERMS := fun e => by
    have := congrArg UScalar.val e; unfold program.TERMS at this; simp [hk] at this
  have hk1 : ¬ n.kind = program.LANES := fun e => by
    have := congrArg UScalar.val e; unfold program.LANES at this; simp [hk] at this
  rw [if_neg hk0, if_neg hk1]
  have hfl : n.first.val < c.inputs.val.length := (List.getElem?_eq_some_iff.1 hz).1
  step as ⟨zw, zb, ezz⟩
  have ezz : (zw, zb) = z := by rw [ezz]; exact (List.getElem?_eq_some_iff.1 hz).2
  subst ezz
  obtain ⟨hv1, hv2⟩ := hv
  dsimp only at hv1 hv2
  subst hv1
  have hou : out.val < 2 ^ 32 := by rw [eo]; scalar_tac
  have hol : out.val + len.val ≤ (c.points : alloc.vec.Vec field.Fp).val.length := by rw [eo, el]; exact ho
  step with evaluate_loop2_spec c.points c.lists out len zw hol (by rw [el]; exact hl) hou
    (fun i hi => by rw [eo]; exact (hr i (by omega)).1)
    (fun e0 hlen => by have := (hv2 e0 (by simp [wv] at hl ⊢; omega)).2.1; simp [wv] at hl; omega) as ⟨s, hs1, hs2, hs3⟩
  have hml : n.map.val < c.maps.val.length := (List.getElem?_eq_some_iff.1 hm).1
  step as ⟨mm, emm⟩
  have emm : mm = p := by rw [emm]; exact (List.getElem?_eq_some_iff.1 hm).2
  subst emm
  simp only [secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut, bind_tc_ok]
  step as ⟨e2, ee2⟩
  step as ⟨s1, back, hs1v, hs1l, hback⟩
  have hs1g : ∀ i < n.len.val, s1.val[i]? = (s : alloc.vec.Vec U64).val[out.val + i]? := fun i hi => by
    rw [hs1v, List.slice, List.getElem?_take_of_lt (by omega), List.getElem?_drop]
  have hpl : n.out.val + n.len.val ≤ (s : alloc.vec.Vec U64).val.length := by rw [hs1]; exact ho
  have hfps : Fps s1.val n.len.val (fun j => val ((wv zw).get (c.lists.val.map (·.val)) j)) := by
    refine ⟨by rw [hs1v]; simp [List.slice]; omega, fun i hi => ?_⟩
    obtain ⟨-, x, hx, hx1, hx2⟩ := hr i hi
    have e1 : s1.val[i]? = some x := by rw [hs1g i hi, hs3 i (by omega)]; exact hx
    obtain ⟨hlt, hget⟩ := List.getElem?_eq_some_iff.1 e1
    have e2 : s1.val[i]! = x := by rw [getElem!_pos s1.val i hlt, hget]
    rw [e2]; exact ⟨hx1, hx2⟩
  step with apply_spec mm s1 n.len.val _ hfps as ⟨s2, hs2f⟩
  have hbv : (back s2 : alloc.vec.Vec U64).val = (s : alloc.vec.Vec U64).val.setSlice! out.val s2.val := by
    rw [hback]; simp [alloc.vec.Vec.setSlice!, alloc.vec.Vec.val]
  have hs2l : s2.val.length = n.len.val := hs2f.1
  refine ⟨back s2, rfl, by rw [hbv, List.length_setSlice!, hs1]; rfl, fun w hw => ?_, fun i hi => ?_⟩
  · rw [hbv, List.setSlice!_getElem?_same _ _ _ _ (by rw [hs2l]; omega), hs2 w (by omega)]; rfl
  · obtain ⟨h1, h2⟩ := hs2f.2 i hi
    have hi2 : i < s2.val.length := by omega
    refine ⟨s2.val[i], ?_, ?_, ?_⟩
    · show (back s2 : alloc.vec.Vec U64).val[n.out.val + i]? = some s2.val[i]
      rw [hbv, List.setSlice!_getElem?_middle _ _ _ _ ⟨by omega, by omega, by omega⟩, show n.out.val + i - out.val = i by omega]
      exact List.getElem?_eq_getElem hi2
    · rw [← getElem!_pos s2.val i hi2]; exact h1
    · rw [← getElem!_pos s2.val i hi2]; exact h2
end Refine.MoulinMajorityFull.Prog.Node
