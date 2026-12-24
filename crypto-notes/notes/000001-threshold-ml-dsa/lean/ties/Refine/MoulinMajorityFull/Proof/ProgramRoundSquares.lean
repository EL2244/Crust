import Refine.MoulinMajorityFull.Proof.FieldRootsCode
import Refine.MoulinMajorityFull.Proof.ProgramBase
import Refine.MoulinMajorityFull.Proof.ProgramVecGrow
open Moulin
open moulin_majority_full
noncomputable section
namespace Refine.MoulinMajorityFull.Prog.Round
open Aeneas Aeneas.Std Aeneas.Std.WP Result
open Classical Finset Shared.Games Moulin.Proof MoulinMajority
open moulin_majority_full.program (Program Wire)
variable {c : program.Program} {m : Prog}

theorem index_to_spec {T : Type} (v : alloc.vec.Vec T) (e : Usize) (h : e.val ≤ v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice T) v { «end» := e } ⦃ s => s.val = v.val.take e.val ⦄ := by
  unfold alloc.vec.Vec.index
  simp only [core.slice.index.SliceIndexRangeToUsizeSlice.index]
  rw [if_pos (by simpa [alloc.vec.Vec.val] using h)]
  simp [alloc.vec.Vec.val]

@[simp] theorem fp_eq_zero (f : field.Fp) :
    field.Fp.Insts.CoreCmpPartialEqFp.eq f field.Fp.ZERO = ok (decide (f.val = 0)) := by
  unfold field.Fp.Insts.CoreCmpPartialEqFp.eq field.Fp.ZERO
  congr 2
  exact propext ⟨fun h => by rw [h]; rfl, fun h => UScalar.eq_of_val_eq (by rw [h]; rfl)⟩

theorem none_spec (roots : alloc.vec.Vec field.Fp) :
    Program.test_squares_loop { start := 0#usize, «end» := roots.len } roots false ⦃ b =>
      b = decide (∃ u ∈ roots.val, u.val = 0) ⦄ := by
  unfold program.Program.test_squares_loop
  refine Loop.range_loop _ roots.val.length (fun j b => b = decide (∃ u ∈ roots.val.take j, u.val = 0)) _ _ _
    (by simp) (by simp) (by simp) ?_ ?_
  · intro i it it' b hi e hb
    unfold program.Program.test_squares_loop.body
    dsimp only
    simp only [Loop.next] at e
    rw [e]
    try simp only [bind_tc_ok]
    have ht : roots.val.take (i.val + 1) = roots.val.take i.val ++ [roots.val[i.val]] := List.take_succ_eq_append_getElem hi
    split
    · next hb1 =>
      refine (WP.spec_ok _).2 ⟨true, rfl, ?_⟩
      rw [hb1] at hb
      obtain ⟨u, hu, hu0⟩ := of_decide_eq_true hb.symm
      refine (decide_eq_true ?_).symm
      exact ⟨u, by rw [ht]; exact List.mem_append_left _ hu, hu0⟩
    · next hb1 =>
      show (do
        let f ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice field.Fp) roots i
        let none2 ← field.Fp.Insts.CoreCmpPartialEqFp.eq f field.Fp.ZERO
        ok (ControlFlow.cont (it', none2))) ⦃ _ ⦄
      simp only [alloc.vec.Vec.index_slice_index]
      step with alloc.vec.Vec.index_usize_spec as ⟨f, hf⟩
      simp only [fp_eq_zero, bind_tc_ok, WP.spec_ok]
      have hb0 : b = false := by simpa using hb1
      rw [hb0] at hb
      have hn : ¬ ∃ u ∈ roots.val.take i.val, u.val = 0 := of_decide_eq_false hb.symm
      rw [ht]
      have key : (f.val = 0) ↔ ∃ u ∈ roots.val.take i.val ++ [roots.val[i.val]], u.val = 0 := by
        constructor
        · intro hz
          exact ⟨f, List.mem_append_right _ (by rw [hf]; simp), hz⟩
        · rintro ⟨u, hu, hu0⟩
          rcases List.mem_append.1 hu with hu | hu
          · exact absurd ⟨u, hu, hu0⟩ hn
          · simp at hu; rw [hu, ← hf] at hu0; exact hu0
      simp only [key]
  · intro it b e hb
    unfold program.Program.test_squares_loop.body
    dsimp only
    simp only [Loop.next] at e
    rw [e]
    try simp only [bind_tc_ok]
    refine (WP.spec_ok _).2 ⟨b, rfl, ?_⟩
    rw [hb, List.take_length]

theorem inv_root_ne_zero {x : Fp} (h0 : x ≠ 0) (hs : IsSquare x) : (sqrtLow x)⁻¹ ≠ 0 := by
  obtain ⟨y, rfl⟩ := hs
  have hy0 : y ≠ 0 := by rintro rfl; simp at h0
  have ex : ∃ s : Fp, 2 * s.val < P ∧ s * s = y * y := by
    by_cases hy : 2 * y.val < P
    · exact ⟨y, hy, rfl⟩
    · refine ⟨-y, ?_, by ring⟩
      rw [ZMod.neg_val, if_neg hy0]; have := ZMod.val_lt y; simp only [P] at *; omega
  have hr := Classical.epsilon_spec ex
  change 2 * (sqrtLow (y * y)).val < P ∧ sqrtLow (y * y) * sqrtLow (y * y) = y * y at hr
  refine inv_ne_zero fun e => h0 ?_
  rw [← hr.2, e, mul_zero]
theorem fpOf_eq_zero {u : field.Fp} (h : FpOk u) : fpOf u = 0 ↔ u.val = 0 := by
  unfold fpOf
  rw [ZMod.natCast_eq_zero_iff]
  exact ⟨fun d => Nat.eq_zero_of_dvd_of_lt d h, fun e => by rw [e]; exact dvd_zero _⟩
theorem zero_iff (roots s : List field.Fp) (hr : roots.map fpOf = s.map fun x => (invRootOf (fpOf x)).getD 0)
    (hok : ∀ u ∈ roots, FpOk u) : (∃ u ∈ roots, u.val = 0) ↔ ∃ x ∈ s, ¬ (fpOf x ≠ 0 ∧ IsSquare (fpOf x)) := by
  have g0 (x : field.Fp) : (invRootOf (fpOf x)).getD 0 = 0 ↔ ¬ (fpOf x ≠ 0 ∧ IsSquare (fpOf x)) := by
    unfold invRootOf
    split_ifs with hc
    · simpa [hc] using inv_root_ne_zero hc.1 hc.2
    · simpa using hc
  constructor
  · rintro ⟨u, hu, hu0⟩
    have : fpOf u ∈ s.map fun x => (invRootOf (fpOf x)).getD 0 := hr ▸ List.mem_map_of_mem hu
    obtain ⟨x, hx, ex⟩ := List.mem_map.1 this
    exact ⟨x, hx, (g0 x).1 (ex.trans ((fpOf_eq_zero (hok u hu)).2 hu0))⟩
  · rintro ⟨x, hx, hn⟩
    have : (invRootOf (fpOf x)).getD 0 ∈ roots.map fpOf := hr.symm ▸ List.mem_map_of_mem (f := fun x => (invRootOf (fpOf x)).getD 0) hx
    obtain ⟨u, hu, eu⟩ := List.mem_map.1 this
    exact ⟨u, hu, (fpOf_eq_zero (hok u hu)).1 (eu.trans ((g0 x).2 hn))⟩
theorem squaresOk_iff (m : Prog) (vs : List field.Fp) (hv : vs.map fpOf = m.values) (hs : m.signs ≤ m.values.length) :
    m.SquaresOk ↔ ¬ ∃ x ∈ vs.take m.signs, ¬ (fpOf x ≠ 0 ∧ IsSquare (fpOf x)) := by
  have hl : vs.length = m.values.length := by rw [← hv, List.length_map]
  unfold Prog.SquaresOk
  push Not
  constructor
  · intro h x hx
    obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hx
    have hn' : n < m.signs := by simp at hn; omega
    have := h n hn'
    rw [← hv, List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map] at this
    simpa using this
  · intro h n hn
    have hlt : n < vs.length := by omega
    have hmem : vs[n] ∈ vs.take m.signs := by
      rw [List.mem_iff_getElem]; exact ⟨n, by simp; omega, by simp⟩
    have := h _ hmem
    rw [← hv, List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map]
    simpa using this

theorem test_squares_spec (h : Is c m) (hk : m.kept = []) (hs : m.signs ≤ m.values.length) (hs' : m.signs < 2 ^ 31) :
    c.test_squares ⦃ r => (m.SquaresOk ∧ r.1 = .Ok () ∧ Is r.2 m.testSquares ∧ Ext c r.2) ∨
      (¬ m.SquaresOk ∧ r.1 = .Err (.Failed .SquareOrBit) ∧ r.2 = c) ⦄ := by
  have hkept : c.kept.val = [] := by have := h.kept.1; rw [hk] at this; exact List.map_eq_nil_iff.1 this
  have hv := h.values
  have hvl : c.values.val.length = m.values.length := by rw [← hv.1, List.length_map]
  have hsg : c.signs.val = m.signs := h.signs.1
  unfold program.Program.test_squares
  simp only [alloc.vec.Vec.is_empty, hkept, List.isEmpty_nil, massert, if_true, bind_tc_ok]
  step with index_to_spec as ⟨s, hs1⟩
  have hsok : ∀ x ∈ s.val, FpOk x := fun x hx => hv.2 x (List.mem_of_mem_take (hs1 ▸ hx))
  step with inverse_roots_spec as ⟨roots, hr1, hr2⟩
  step with none_spec as ⟨none1, hn1⟩
  have hz := zero_iff roots.val s.val hr1 hr2
  have hsq := squaresOk_iff m c.values.val hv.1 hs
  rw [hs1, hsg] at hz
  unfold moulin_majority_full.check holds
  by_cases hq : m.SquaresOk
  · have hnz : ∀ u ∈ roots.val, u.val ≠ 0 := fun u hu h0 => (hsq.1 hq) (hz.1 ⟨u, hu, h0⟩)
    have hn0 : none1 = false := by
      rw [hn1]; exact decide_eq_false fun ⟨u, hu, h0⟩ => hnz u hu h0
    subst hn0
    simp only [bind_tc_ok, Bool.false_eq_true, not_false_eq_true, decide_true, if_true,
      core.result.Result.Insts.CoreOpsTry.branch]
    have hf := h.follows
    by_cases hd : m.follows = false
    · have e0 : c.follows = 0#usize := UScalar.eq_of_val_eq (by rw [hf, hd]; rfl)
      rw [if_pos e0]
      refine (WP.spec_ok _).2 (Or.inl ⟨hq, rfl, ?_, ⟨List.prefix_rfl, List.prefix_rfl, List.prefix_rfl, id⟩⟩)
      have hsok' : ∀ x ∈ s.val, fpOf x ≠ 0 ∧ IsSquare (fpOf x) := by
        intro x hx; by_contra hc; exact (hsq.1 hq) ⟨x, by rw [← hsg, ← hs1]; exact hx, hc⟩
      have hK : roots.val.map fpOf = m.kept ++ (List.range m.signs).map fun n => (sqrtLow (m.values.getD n 0))⁻¹ := by
        rw [hk, List.nil_append, hr1, hs1, hsg]
        have hl : m.signs ≤ c.values.val.length := by omega
        apply List.ext_getElem (by simp; omega)
        intro n h1 h2
        simp only [List.getElem_map, List.getElem_take, List.getElem_range]
        have hn : n < c.values.val.length := by simp at h1; omega
        have hx : c.values.val[n] ∈ s.val := by
          rw [hs1, hsg, List.mem_iff_getElem]; exact ⟨n, by simp at h1; simpa using h1, by simp⟩
        obtain ⟨a1, a2⟩ := hsok' _ hx
        rw [invRootOf, if_pos ⟨a1, a2⟩, Option.getD_some, ← hv.1, List.getD_eq_getElem _ _ (by simp; simp at h2; omega),
          List.getElem_map]
      have hroom := h.room
      have g := Prog.Vec.is_grow h c.lists c.bounds roots [] _ List.prefix_rfl (by rw [h.lists, List.append_nil])
        List.prefix_rfl hK hr2 (fun e => absurd e (by simp [hd]))
        ⟨⟨hroom.1.1, by simpa using hroom.1.2.1, by simp [hk]; omega⟩, hroom.2⟩
      simp only [List.append_nil, hk, List.nil_append] at g
      have hmt : m.testSquares = { m with kept := (List.range m.signs).map fun n => (sqrtLow (m.values.getD n 0))⁻¹ } := by
        simp only [Prog.testSquares, hd, Bool.false_eq_true, if_false]
      rw [hmt]; exact g
    · have e0 : ¬ c.follows = 0#usize := fun x => by
        have := congrArg UScalar.val x; rw [hf] at this; simp at hd; simp [hd] at this
      rw [if_neg e0]
      have hmt : m.testSquares = m := by simp [Prog.testSquares, show m.follows = true by simpa using hd]
      refine (WP.spec_ok _).2 (Or.inl ⟨hq, rfl, ?_, Ext.refl c⟩)
      rw [hmt]; exact h
  · have hex : ∃ u ∈ roots.val, u.val = 0 := hz.2 (by by_contra hc; exact hq (hsq.2 hc))
    have hn0 : none1 = true := by rw [hn1]; exact decide_eq_true hex
    subst hn0
    simp only [bind_tc_ok, not_true_eq_false, decide_false, Bool.false_eq_true, if_false,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
    exact (WP.spec_ok _).2 (Or.inr ⟨hq, rfl, rfl⟩)
end Refine.MoulinMajorityFull.Prog.Round
