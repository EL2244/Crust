import Refine.NunatakCores.Proof.Circuit.Runs.Tools
/-! # first and the sum of a column run their scripts -/
noncomputable section
namespace Refine.NunatakCores.Proof.Sim
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust nunatak_cores Refine.SeedEngine Classical
variable {C B P : Type} (G : circuit.Gates C B P) {c c' : C}

theorem vec_at {α : Type} {s : alloc.vec.Vec α} {i : Usize} {k x} (e : i.val = k) (h : s.val[k]? = some x) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) s i = ok x := by
  subst e
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 h
  obtain ⟨y, e, rfl⟩ := spec_imp_exists (alloc.vec.Vec.index_usize_spec s i hi)
  rw [alloc.vec.Vec.index_slice_index, e]
theorem vec_mut {α : Type} {s : alloc.vec.Vec α} {i : Usize} {k x} (e : i.val = k) (h : s.val[k]? = some x) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice α) s i = ok (x, s.set i) := by
  subst e
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 h
  obtain ⟨⟨y, z⟩, e, rfl, rfl⟩ := spec_imp_exists (alloc.vec.Vec.index_mut_usize_spec s i hi)
  rw [alloc.vec.Vec.index_mut_slice_index, e]
theorem push_is {α : Type} (v : alloc.vec.Vec α) (x : α) (h : v.val.length < Usize.max) : ∃ w, v.push x = ok w ∧ w.val = v.val ++ [x] :=
  spec_imp_exists (alloc.vec.Vec.push_spec v x h)

theorem readies {l : List B} {out} (h : l.mapM (Gate.ready G) c = ok (out, c')) :
    c' = c ∧ List.Forall₂ (fun a r => ∃ u, G.ready c a = ok u ∧ u.val = r) l out := by
  induction l generalizing out with
  | nil => obtain ⟨rfl, rfl⟩ := pure_ok h; exact ⟨rfl, .nil⟩
  | cons a l ih =>
    rw [List.mapM_cons] at h
    obtain ⟨b, d, h1, h2⟩ := run_bind_ok h
    obtain ⟨u, h3, h4⟩ := bind_ok (show G.ready c a >>= _ = _ from h1)
    obtain ⟨rfl, rfl⟩ : u.val = b ∧ c = d := by simpa using h4
    obtain ⟨r, e, h5, h6⟩ := run_bind_ok h2
    obtain ⟨rfl, rfl⟩ := pure_ok h6
    exact ⟨(ih h5).1, .cons ⟨u, h3, rfl⟩ (ih h5).2⟩

theorem first_runs (v : alloc.vec.Vec B) {x rest} (e : Gate.first G v.val c = ok ((x, rest), c')) :
    c' = c ∧ rest.length + 1 = v.val.length ∧ ∃ w, circuit.first G c v = ok (x, w) ∧ w.val = rest := by
  unfold Gate.first at e
  obtain ⟨rounds, d, e1, e2⟩ := run_bind_ok e
  obtain ⟨hd, hr⟩ := readies G e1
  rw [hd] at e2
  obtain ⟨y, e3, e4⟩ := item_bind e2
  obtain ⟨e5, hc⟩ := pure_ok e4
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e5
  have hi := (List.getElem?_eq_some_iff.1 e3).1
  have hl := hr.length_eq
  have at' : ∀ j (h : j < v.val.length), ∃ u, G.ready c v.val[j] = ok u ∧ u.val = rounds[j]! := fun j h => by
    have := (List.forall₂_iff_get.1 hr).2 j h (hl ▸ h)
    simpa [hl ▸ h] using this
  refine ⟨hc, by rw [List.length_eraseIdx_of_lt hi]; omega, ?_⟩
  have loop : circuit.first_loop G ⟨1#usize, v.len⟩ c v 0#usize ⦃ a => a.val = rounds.idxOf (rounds.min?.getD 0) ⦄ := by
    unfold circuit.first_loop
    refine index_loop _ (fun k a => a.val < k ∧ (∀ j < k, rounds[a.val]! ≤ rounds[j]!) ∧ ∀ j < a.val, rounds[a.val]! < rounds[j]!) _ _ _ _
      (by simp; omega) ⟨by simp, by simp, by simp⟩ ?_ ?_
    · rintro i it it' a hi en ⟨h1, h2, h3⟩
      simp only [alloc.vec.Vec.len_val, alloc.vec.Vec.length] at hi
      obtain ⟨u, a1, b1⟩ := at' i.val hi
      obtain ⟨w, a2, b2⟩ := at' a.val (by omega)
      simp only [circuit.first_loop.body, en, bind_tc_ok, uncurry_apply_pair, vec_at rfl (List.getElem?_eq_getElem hi),
        vec_at rfl (List.getElem?_eq_getElem (show a.val < v.val.length by omega)), a1, a2]
      split
      · rename_i lt
        have lt : rounds[i.val]! < rounds[a.val]! := by rw [← b1, ← b2]; exact lt
        refine .ret ⟨_, rfl, by omega, fun j hj => ?_, fun j hj => lt.trans_le (h2 j hj)⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h | rfl
        exacts [(lt.trans_le (h2 j h)).le, le_rfl]
      · rename_i lt
        have lt : rounds[a.val]! ≤ rounds[i.val]! := by rw [← b1, ← b2]; exact Nat.le_of_not_lt lt
        refine .ret ⟨_, rfl, by omega, fun j hj => ?_, h3⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h | rfl
        exacts [h2 j h, lt]
    · rintro it it' a en ⟨h1, h2, h3⟩
      simp only [alloc.vec.Vec.len_val, alloc.vec.Vec.length] at h1 h2
      simp only [circuit.first_loop.body, en, bind_tc_ok, uncurry_apply_pair]
      refine .ret ⟨_, rfl, ?_⟩
      have ha : a.val < rounds.length := hl ▸ h1
      have hm : rounds.min? = some rounds[a.val] := List.min?_eq_some_iff.2 ⟨List.getElem_mem _, fun b hb => by
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
        simpa [ha, hj] using h2 j (hl ▸ hj)⟩
      rw [hm, Option.getD_some, List.idxOf, eq_comm, List.findIdx_eq ha]
      refine ⟨by simp, fun j hj => ?_⟩
      have := h3 j hj
      rw [getElem!_pos rounds a.val ha, getElem!_pos rounds j (hj.trans ha)] at this
      simp; omega
  obtain ⟨a, e6, ha⟩ := spec_imp_exists loop
  refine ⟨_, ?_, alloc.vec.Vec.from_val (v.val.eraseIdx a.val) ((List.length_eraseIdx_le ..).trans v.property) |>.trans (by rw [ha])⟩
  simp only [circuit.first, e6, bind_tc_ok, alloc.vec.Vec.remove, ha, e3]

theorem total_runs (columns : alloc.vec.Vec (alloc.vec.Vec B)) (i : Usize) {v : alloc.vec.Vec B} (hv : columns.val[i.val]? = some v) {s ps}
    (e : Gate.total G v.val c = ok ((s, ps), c')) : ∃ x w, v.val[0]? = some x ∧ w.val = ps ∧ ps.length + 1 = v.val.length ∧
      circuit.add_loop1_loop0 G ⟨1#usize, v.len⟩ c columns i x (alloc.vec.Vec.new _) = ok (c', s, w) := by
  unfold Gate.total at e
  obtain ⟨x, e1, e2⟩ := item_bind e
  have h0 := (List.getElem?_eq_some_iff.1 e1).1
  have : circuit.add_loop1_loop0 G ⟨1#usize, v.len⟩ c columns i x (alloc.vec.Vec.new _)
      ⦃ r => r.1 = c' ∧ r.2.1 = s ∧ r.2.2.val = ps ∧ ps.length + 1 = v.val.length ⦄ := by
    unfold circuit.add_loop1_loop0
    refine loop_foldlM _ _ _ (fun k r t d => r.1 = d ∧ r.2.1 = t.1 ∧ r.2.2.val = t.2 ∧ t.2.length = k) _ 1#usize v.len _
      (by simp; omega) e2 ⟨rfl, rfl, rfl, rfl⟩ ?_ ?_
    · rintro j k it it' ⟨d, t, w⟩ ⟨_, _⟩ _ y t₁ c₁ e3 e4 en ⟨rfl, rfl, rfl, hk⟩ u
      obtain ⟨z, d', u1, u2⟩ := run_bind_ok u
      obtain ⟨rfl, rfl⟩ := pure_ok u2
      rw [List.getElem?_tail] at e4
      have := (List.getElem?_eq_some_iff.1 e4).1
      have := v.property
      obtain ⟨w', p1, p2⟩ := push_is w (y, t) (by simp at hk; omega)
      simp only [Gate.xor] at u1
      simp only [circuit.add_loop1_loop0.body, en, bind_tc_ok, uncurry_apply_pair, vec_at rfl hv,
        vec_at (show j.val = k + 1 by simp at e3; omega) e4, p1, u1]
      exact .ret ⟨_, rfl, rfl, rfl, p2, by simpa using hk⟩
    · rintro it it' ⟨_, _, w⟩ en ⟨rfl, rfl, h1, h2⟩
      simp only [circuit.add_loop1_loop0.body, en, bind_tc_ok, uncurry_apply_pair]
      exact .ret ⟨_, rfl, rfl, rfl, h1, by simp at h2; omega⟩
  obtain ⟨⟨_, _, w⟩, e3, rfl, rfl, h1, h2⟩ := spec_imp_exists this
  exact ⟨x, w, e1, h1, h2, e3⟩

end Refine.NunatakCores.Proof.Sim
