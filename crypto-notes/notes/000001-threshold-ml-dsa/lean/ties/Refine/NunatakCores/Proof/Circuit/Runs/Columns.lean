import Refine.NunatakCores.Proof.Circuit.Runs.Carry
import Refine.NunatakCores.Proof.Circuit.Runs.First
/-! # columns and the further bits of a line run their scripts -/
noncomputable section
namespace Refine.NunatakCores.Proof.Sim
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust nunatak_cores Refine.SeedEngine Classical
open ControlFlow
variable {C B P : Type} (G : circuit.Gates C B P) {c c' : C}

theorem lists_at {α : Type} {l : List (alloc.vec.Vec α)} {k : ℕ} {x} (h : (lists l)[k]? = some x) : ∃ v : alloc.vec.Vec α, l[k]? = some v ∧ v.val = x := by
  simpa only [lists, List.getElem?_map, Option.map_eq_some_iff] using h

theorem column_runs (words : Slice (alloc.vec.Vec B)) (ts : Slice (Usize × I32)) {a : List ℤ} (i n : Usize) {out}
    (ha : ts.val.map (fun t => (t.1.val, t.2.val)) = a.map term) (hn : n.val = a.length)
    (e : a.mapM (fun t => (do
      let digit ← item (← item (lists words.val) t.natAbs) i.val
      if t < 0 then Gate.not G digit else pure digit : Script C B)) c = ok (out, c')) :
    circuit.columns_loop0_loop0 G ⟨0#usize, n⟩ c words ts i (alloc.vec.Vec.new B) ⦃ d r => r.val = out ∧ d = c' ⦄ := by
  unfold circuit.columns_loop0_loop0
  refine loop_mapM _ _ _ (fun k s t c => s.1 = c ∧ s.2.val = t ∧ t.length = k) _ 0#usize n _ (by simp [hn]) e ⟨rfl, rfl, rfl⟩ ?_ ?_
  · rintro j k it it' ⟨_, v⟩ _ c x y c₁ e1 e2 en ⟨rfl, rfl, hk⟩ u
    dsimp only at hk u
    obtain ⟨w0, ew0, u0⟩ := item_bind u
    obtain ⟨w, ew, rfl⟩ := lists_at ew0
    obtain ⟨z, ez, u1⟩ := item_bind u0
    have et := congrArg (·[k]?) ha
    simp only [List.getElem?_map, e2, Option.map_some, Option.map_eq_some_iff] at et
    obtain ⟨⟨t1, t2⟩, et, ex⟩ := et
    obtain ⟨ex1, ex2⟩ := Prod.mk.inj ex
    have hk' := (List.getElem?_eq_some_iff.1 e2).1
    have hp : v.val.length < Usize.max := by have := n.hBounds; scalar_tac
    simp only [circuit.columns_loop0_loop0.body, en, bind_tc_ok, uncurry_apply_pair, slice_at (show j.val = k by simpa using e1) et,
      slice_at ex1 ew, vec_at rfl ez]
    split at u1
    · rename_i neg
      rw [if_pos (by simp only [neg, if_true] at ex2; scalar_tac), show G.not _ z = ok (y, c₁) from u1]
      simp only [bind_tc_ok, uncurry_apply_pair]
      step as ⟨v1, h1⟩
      exact ⟨_, rfl, rfl, h1, by simp [hk]⟩
    · rename_i neg
      obtain ⟨rfl, rfl⟩ := pure_ok u1
      rw [if_neg (by simp only [neg, if_false] at ex2; scalar_tac)]
      step as ⟨v1, h1⟩
      exact ⟨_, rfl, rfl, h1, by simp [hk]⟩
  · rintro it it' ⟨_, v⟩ en ⟨rfl, rfl, -⟩
    simp [circuit.columns_loop0_loop0.body, en]

theorem columns_runs (words : Slice (alloc.vec.Vec B)) (ts : Slice (Usize × I32)) {a : List ℤ} {out}
    (ha : ts.val.map (fun t => (t.1.val, t.2.val)) = a.map term) (e : Gate.columns G (lists words.val) a c = ok (out, c')) :
    circuit.columns G c words ts ⦃ r d => lists r.val = out ∧ d = c' ⦄ := by
  unfold Gate.columns at e
  obtain ⟨w0, ew0, e0⟩ := item_bind e
  obtain ⟨w, ew, rfl⟩ := lists_at ew0
  unfold circuit.columns
  simp only [slice_at (i := 0#usize) rfl ew, bind_tc_ok]
  unfold circuit.columns_loop0
  refine loop_mapM _ _ _ (fun k s t c => s.1 = c ∧ lists s.2.val = t ∧ t.length = k) _ 0#usize _ _ (by simp) e0 ⟨rfl, rfl, rfl⟩ ?_ ?_
  · rintro j k it it' ⟨_, v⟩ _ c x y c₁ e1 e2 en ⟨rfl, rfl, hk⟩ u
    dsimp only at hk u
    obtain ⟨hk', rfl⟩ := List.getElem?_eq_some_iff.1 e2
    simp only [List.length_range, List.getElem_range] at hk' u
    obtain rfl : k = j.val := by simpa using e1.symm
    have hp : v.val.length < Usize.max := by have := w.property; simp [lists] at hk; scalar_tac
    simp only [circuit.columns_loop0.body, en, bind_tc_ok, uncurry_apply_pair]
    refine spec_bind (column_runs G words ts j _ ha (by have := congrArg List.length ha; simpa using this) u) ?_
    rintro ⟨_, col⟩ ⟨rfl, rfl⟩
    simp only [uncurry_apply_pair]
    step as ⟨v1, h1⟩
    exact ⟨_, rfl, rfl, by simp [lists, h1], by simp [hk]⟩
  · rintro it it' ⟨_, v⟩ en ⟨rfl, rfl, -⟩
    simp [circuit.columns_loop0.body, en]

theorem columns_shape {words : List (List B)} {a : List ℤ} {out} (e : Gate.columns G words a c = ok (out, c')) :
    (∃ w, words[0]? = some w ∧ out.length = w.length) ∧ ∀ l ∈ out, l.length = a.length := by
  unfold Gate.columns at e
  obtain ⟨w, ew, e⟩ := item_bind e
  refine ⟨⟨w, ew, by simpa using mapM_length e⟩, fun l hl => ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hl
  obtain ⟨_, _, u⟩ := (List.forall₂_iff_get.1 (mapM_ok e)).2 i (by rw [← mapM_length e]; exact hi) hi
  exact mapM_length u

theorem join_runs (more : Slice (alloc.vec.Vec (alloc.vec.Vec B))) (r low e n : Usize) (all : alloc.vec.Vec (alloc.vec.Vec B)) {m y x}
    (hm : more.val[r.val]? = some m) (hy : m.val[e.val]? = some y) (hn : n.val = y.val.length)
    (hx : (lists all.val)[low.val + e.val]? = some x) (hl : x.length + y.val.length < 2 ^ 32) :
    circuit.lines_loop1_loop0_loop0 ⟨0#usize, n⟩ more r all low e ⦃ s => lists s.val = (lists all.val).set (low.val + e.val) (x ++ y.val) ⦄ := by
  unfold circuit.lines_loop1_loop0_loop0
  have hp := (List.getElem?_eq_some_iff.1 hx).1
  refine index_loop _ (fun j s => lists s.val = (lists all.val).set (low.val + e.val) (x ++ y.val.take j)) _ _ _ _ (by simp)
    (by simp [List.set_getElem_self, ← (List.getElem?_eq_some_iff.1 hx).2]) ?_ ?_
  · intro j it it' s hj en h
    have hs : s.val.length = all.val.length := by simpa [lists] using congrArg List.length h
    have hp' : low.val + e.val < s.val.length := by simpa [lists, hs] using hp
    have ex : s.val[low.val + e.val].val = x ++ y.val.take j.val := by
      have := congrArg (·[low.val + e.val]?) h
      simpa [lists, List.getElem?_set_self hp, hp', hs ▸ hp'] using this
    have hj' : j.val < y.val.length := hn ▸ hj
    simp only [circuit.lines_loop1_loop0_loop0.body, en, bind_tc_ok, uncurry_apply_pair, slice_at rfl hm, vec_at rfl hy,
      vec_at rfl (List.getElem?_eq_getElem hj')]
    have := s.property
    step as ⟨i, hi⟩
    step as ⟨v, back, hv, hb⟩
    have ev : v.val = x ++ y.val.take j.val := by rw [hv, ← ex]; simp [hi]
    step as ⟨v1, h1⟩
    · rw [ev]; simp; scalar_tac
    refine ⟨_, rfl, ?_⟩
    rw [hb, List.take_succ_eq_append_getElem hj', ← List.append_assoc, ← ev, ← h1]
    simp only [lists, alloc.vec.Vec.set_val_eq, List.map_set, hi] at h ⊢
    rw [h, List.set_set]
  · intro it it' s en h
    simp only [circuit.lines_loop1_loop0_loop0.body, en, bind_tc_ok, uncurry_apply_pair]
    exact .ret ⟨_, rfl, by simpa [hn] using h⟩

theorem further_runs (more : Slice (alloc.vec.Vec (alloc.vec.Vec B))) (r low n : Usize) (all : alloc.vec.Vec (alloc.vec.Vec B)) {m}
    (hm : more.val[r.val]? = some m) (hn : n.val = m.val.length) (hl : low.val + n.val = all.val.length)
    (h1 : ∀ x ∈ lists all.val, x.length < 2 ^ 16) (h2 : ∀ y ∈ m.val, y.val.length < 2 ^ 16) :
    circuit.lines_loop1_loop0 ⟨0#usize, n⟩ more r all low ⦃ s =>
      lists s.val = (lists all.val).take low.val ++ List.zipWith (· ++ ·) ((lists all.val).drop low.val) (lists m.val) ⦄ := by
  unfold circuit.lines_loop1_loop0
  refine index_loop _ (fun k s => lists s.val = (lists all.val).mapIdx fun i x =>
    if low.val ≤ i ∧ i < low.val + k then x ++ (lists m.val)[i - low.val]! else x) _ _ _ _ (by simp) ?_ ?_ ?_
  · refine List.ext_getElem (by simp) fun i _ _ => ?_
    rw [List.getElem_mapIdx, if_neg (by simp)]
  · intro e it it' s he en h
    have he' : e.val < m.val.length := hn ▸ he
    have hp : low.val + e.val < (lists all.val).length := by simp [lists]; omega
    have hx : (lists s.val)[low.val + e.val]? = some (lists all.val)[low.val + e.val] := by
      rw [h, List.getElem?_mapIdx, List.getElem?_eq_getElem hp]; simp
    simp only [circuit.lines_loop1_loop0.body, en, bind_tc_ok, uncurry_apply_pair, slice_at rfl hm, vec_at rfl (List.getElem?_eq_getElem he')]
    refine spec_bind (join_runs more r low e _ s hm (List.getElem?_eq_getElem he') (by simp) hx ?_) fun s' h' => .ret ⟨_, rfl, ?_⟩
    · have := h1 _ (List.getElem_mem hp); have := h2 _ (List.getElem_mem he'); omega
    · rw [h', h]
      refine List.ext_getElem (by simp) fun i _ _ => ?_
      rw [List.getElem_set, List.getElem_mapIdx, List.getElem_mapIdx]
      split
      · rename_i ei; subst ei
        rw [if_pos (by omega)]; simp [lists, he']
      · congr 1; apply propext; omega
  · intro it it' s en h
    simp only [circuit.lines_loop1_loop0.body, en, bind_tc_ok, uncurry_apply_pair]
    refine .ret ⟨_, rfl, ?_⟩
    have l1 : (lists all.val).length = all.val.length := by simp [lists]
    have l2 : (lists m.val).length = m.val.length := by simp [lists]
    rw [h]
    refine List.ext_getElem (by simp; omega) fun i hi _ => ?_
    rw [List.length_mapIdx] at hi
    rw [List.getElem_mapIdx, List.getElem_append]
    split
    · rw [dif_neg (by simp; omega)]
      have : min low.val (lists all.val).length = low.val := by omega
      simp only [List.getElem_zipWith, List.getElem_drop, List.length_take, this]
      rw [getElem!_pos _ _ (by omega)]
      congr 2; omega
    · rw [dif_pos (by simp; omega)]; simp

end Refine.NunatakCores.Proof.Sim
