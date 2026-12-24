import Refine.GlazeJoined.Proof.Relation.KeySum
/-! # All combinations, and the offsets -/
noncomputable section
namespace Refine.GlazeJoined.Rel
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_joined Classical Finset
open Common (Bytes)
open Mldsa (Gives read)
open Glaze (F Four Flow Runs Words64 Holds Canon cshake fp fourOf ip text strs stream digest two eight)
open Glaze.Argument (Rows After At InterpIs Fps used eval)
open glaze_proof.field (Fp)
open ControlFlow Glaze.Argument
attribute [local irreducible] Glaze.Runs

theorem sums_loop (body : Span × alloc.vec.Vec argument.Sum → Result (ControlFlow (Span × alloc.vec.Vec argument.Sum) (alloc.vec.Vec argument.Sum)))
    (P : argument.Sum → List F → Prop) (Γ : List (List F)) (n : Usize) (hn : n.val = Γ.length) (v : alloc.vec.Vec argument.Sum) (hv : v.val = [])
    (hs : ∀ (k : Usize) it it' (w : alloc.vec.Vec argument.Sum) (hk : k.val < Γ.length), nextOf it = ok (some k, it') → w.val.length = k.val →
      body (it, w) ⦃ r => ∃ x, ∃ w' : alloc.vec.Vec argument.Sum, P x Γ[k.val] ∧ w'.val = w.val ++ [x] ∧ r = cont (it', w') ⦄)
    (hd : ∀ it it' w, nextOf it = ok (none, it') → body (it, w) ⦃ r => r = done w ⦄) : loop body (⟨0#usize, n⟩, v) ⦃ r => List.Forall₂ P r.val Γ ⦄ := by
  refine index_loop body (fun k w => List.Forall₂ P w.val (Γ.take k)) _ _ _ _ (by simp) (by simp [hv]) ?_ ?_
  · intro k it it' w hk e q
    refine spec_mono (hs k it it' w (hn ▸ hk) e (by rw [q.length_eq, List.length_take]; omega)) ?_
    rintro _ ⟨x, w', p, ew, rfl⟩
    refine ⟨w', rfl, ?_⟩
    rw [ew, List.take_succ_eq_append_getElem (hn ▸ hk)]
    exact List.rel_append q (.cons p .nil)
  · intro it it' w e q
    exact spec_mono (hd it it' w e) fun r hr => ⟨w, hr, by rwa [hn, List.take_length] at q⟩
theorem sums_are {S pairs} {r : List argument.Sum} {Γ : List (List F)} {laws} (l : Γ.length = S.mixes)
    (h : List.Forall₂ (fun x γ => SumIs x (mixed laws γ) S.rows pairs) r Γ) : SumsAre r (Γ.map (mixed laws)) S pairs :=
  ⟨by rw [List.length_map, l], List.forall₂_map_right_iff.2 h⟩
theorem mixes_le {S} (f : Fine S) : S.mixes ≤ 6 := by rcases f with rfl | rfl | rfl | rfl <;> decide
theorem sums_runs' {s L su} (hs : InputOk s L) (hf : (input s).Formed) (hu : SetupIs su L.block L.pairs) (g : Slice I16)
    (hg : g.length = L.rows * 257) {m ctx M} (hm : SentIs m L ctx M) {l T} (t : glaze_proof.hash.Transcript) (ht : After t.x l T) :
    Runs (relation.sums su s g m t) (combinations cshake L.block (laws L (input s) (ints g.val) M) l T) fun r y => SumsAre r.val y L.block L.pairs := by
  unfold relation.sums relation.constraints relation.sums_loop combinations
  have rows : s.numbers.layout.test.rows.val = L.rows := hs.1.test.1
  have rb : s.numbers.layout.test.rows.val ≤ 82 := by have := (rows_of hs.1).1; omega
  simp only [constants.2.2.2.2, bind_tc_ok]
  refine Glaze.Runs.step ?_
  step as ⟨n, hn⟩
  rw [laws_length, show 364 + L.rows = n.val by omega]
  refine Glaze.Runs.map (combinations_runs hu t ht n) fun γ Γ eΓ hγ => ?_
  obtain ⟨l1, l2⟩ := matrix_sized eΓ
  have := mixes_le hu.fine
  have big := @usize_big
  step as ⟨c0, e0⟩
  step with residues_spec c0 (fun x q => lt_of_le_of_lt (hf.2.2.2.2.2.2.2.2.2.2.2.2.2.2 x.val (by
    rw [← Vector.mem_toList_iff]; show _ ∈ (ip s.c).toList; rw [ip_toList]; exact List.mem_map_of_mem (by simpa [e0] using q))) (by norm_num)) as ⟨v, hv⟩
  step with at_roots_spec v _ hv (by simp [residues, e0]) as ⟨c, hc⟩
  rw [e0, to_slice_val, ← ip_toList] at hc
  refine spec_mono (sums_loop _ _ Γ _ (by simpa using hγ.length_eq) _ rfl ?_ ?_) fun r hr => sums_are l1 hr
  · intro k it it' w hk e lw
    have lg := hγ.length_eq
    simp only [relation.sums_loop.body, e, bind_tc_ok]
    step as ⟨x, hx⟩
    step with sum_spec hs x.deref hm hf hu c.deref (by rw [deref_val]; exact hc) g hg Γ[k.val]
      ⟨by rw [deref_val, hx]; exact List.Forall₂.get hγ _ _, by rw [l2 _ (List.getElem_mem _)]; omega⟩ as ⟨o, ho⟩
    step as ⟨w', hw⟩
    exact ⟨o, w', ho, hw, rfl⟩
  · intro it it' w e
    simp [relation.sums_loop.body, e]
theorem key_sums_runs' {su S} (hu : SetupIs su S keyPairs) (hS : S.rows = 76) (U : Upsilon) (hU : RowWords U) (t : Fours) (ht : Words t.val)
    {l T} (tr : glaze_proof.hash.Transcript) (h : After tr.x l T) :
    Runs (keyblock.sums su U t tr) (combinations cshake S (keyLaws (rowsOf U) (fourOf t)) l T) fun r y => SumsAre r.val y S keyPairs := by
  unfold keyblock.sums keyblock.sums_loop combinations
  simp only [key_bits, bind_tc_ok]
  refine Glaze.Runs.step ?_
  step as ⟨n, hn⟩
  rw [key_laws_length, show 1290 = n.val by omega]
  refine Glaze.Runs.map (combinations_runs hu tr h n) fun γ Γ eΓ hγ => ?_
  obtain ⟨l1, l2⟩ := matrix_sized eΓ
  have := mixes_le hu.fine
  have big := @usize_big
  refine spec_mono (sums_loop _ _ Γ _ (by simpa using hγ.length_eq) _ rfl ?_ ?_) fun r hr => sums_are l1 hr
  · intro k it it' w hk e lw
    have lg := hγ.length_eq
    simp only [keyblock.sums_loop.body, e, bind_tc_ok]
    step as ⟨x, hx⟩
    step with key_sum_spec hu hS U hU t ht x.deref Γ[k.val]
      ⟨by rw [deref_val, hx]; exact List.Forall₂.get hγ _ _, by rw [l2 _ (List.getElem_mem _)]; omega⟩ as ⟨o, ho⟩
    step as ⟨w', hw⟩
    exact ⟨o, w', ho, hw, rfl⟩
  · intro it it' w e
    simp [keyblock.sums_loop.body, e]

/-- A loop that writes the values x at the places p. -/
theorem place_loop {β : Type} (out : zeroize.Zeroizing Fps → β) (body : Span × zeroize.Zeroizing Fps → Result (ControlFlow (Span × zeroize.Zeroizing Fps) β))
    (N : ℕ) (a : List (ℕ × F)) (p : List ℕ) (x : List F) (n : Usize) (hn : p.length = n.val ∧ x.length = n.val) (v) (h : Has v.val.val N (placed a))
    (hs : ∀ (i : Usize) it it' w g, i.val < n.val → nextOf it = ok (some i, it') → Has w.val.val N g →
      body (it, w) ⦃ r => ∃ w', r = cont (it', w') ∧ Has w'.val.val N (Function.update g p[i.val]! (x.getD i.val 0)) ⦄)
    (hd : ∀ it it' w, nextOf it = ok (none, it') → body (it, w) ⦃ r => r = done (out w) ⦄) :
    loop body (⟨0#usize, n⟩, v) ⦃ r => ∃ w, r = out w ∧ Has w.val.val N (placed (a ++ p.zip x)) ⦄ := by
  have lz : (p.zip x).length = n.val := by simp [hn]
  refine index_loop body (fun k w => Has w.val.val N (placed (a ++ (p.zip x).take k))) _ _ _ _ (by simp) (by simpa using h) ?_ ?_
  · intro i it it' w hi e q
    refine spec_mono (hs i it it' w _ hi e q) ?_
    rintro _ ⟨w', rfl, q'⟩
    refine ⟨w', rfl, q'.of_eq ?_⟩
    rw [List.take_succ_eq_append_getElem (by omega), ← List.append_assoc, List.getElem_zip, getElem!_pos p _ (by omega), List.getD_eq_getElem _ _ (by omega)]
    simp only [placed, List.foldl_append, List.foldl_cons, List.foldl_nil]
  · intro it it' w e q
    exact spec_mono (hd it it' w e) fun r hr => ⟨_, hr, w, rfl, by rwa [← lz, List.take_length] at q⟩
theorem offsets_spec' {l L} (h : LayoutIs l L) {m ctx M} (hm : SentIs m L ctx M) :
    relation.offsets l m ⦃ d => Holds d.val.val ((List.range (17 * L.block.rows)).map M.offsets) ⦄ := by
  unfold relation.offsets relation.offsets_loop0 relation.offsets_loop1 relation.offsets_loop2
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, py, -, -, pl, pt, -⟩ := places_val
  obtain ⟨r, rb, -⟩ := rows_of h
  have a1 := Has.of_holds' hm.leaf.1 hm.leaf.2; have a2 := Has.of_holds' hm.masked.1 hm.masked.2; have a3 := Has.of_holds' hm.later.1 hm.later.2
  have lm := a2.length
  step with end_spec' h as ⟨n, hn⟩
  step with zeros_spec n as ⟨v, hv⟩
  step as ⟨d, hd⟩
  rw [hn, ← hd] at hv
  refine spec_bind (place_loop (fun d => (m, d)) _ 833 [] leafPlaces M.leaf _ ⟨by rw [pl]; decide +kernel, by rw [pl, hm.leaf.2]⟩ d hv ?_ ?_) ?_
  · intro i it it' w g hi e q
    simp only [relation.offsets_loop0.body, e, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut]
    step with vec_get m.leaf i a1 (by omega) as ⟨f, c, v⟩
    step with leaf_place_spec' i (by omega) as ⟨p, hp, bp⟩
    step with vec_at w.val p q (by omega) as ⟨_, back, o⟩
    exact ⟨_, rfl, by rw [← hp, ← v]; exact o.put f c⟩
  · intro it it' w e
    simp [relation.offsets_loop0.body, e]
  rintro _ ⟨d1, rfl, q1⟩
  refine spec_bind (place_loop id _ 833 _ (List.range' 533 M.masked.length) M.masked _ ⟨by simp [lm, hm.masked.2], by simp [lm, hm.masked.2]⟩ d1 q1 ?_ ?_) ?_
  · intro i it it' w g hi e q
    have hi : i.val < L.rows := by simpa [lm] using hi
    have : i.val < 82 := by omega
    simp only [relation.offsets_loop1.body, e, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut]
    step with vec_get m.masked i a2 hi as ⟨f, c, v⟩
    step as ⟨p, hp⟩
    step with vec_at w.val p q (by omega) as ⟨_, back, o⟩
    refine ⟨_, rfl, ?_⟩
    rw [getElem!_pos (List.range' _ _) _ (by rw [List.length_range', hm.masked.2]; exact hi), List.getElem_range', one_mul, ← py, ← hp, ← v]
    exact o.put f c
  · intro it it' w e
    simp [relation.offsets_loop1.body, e]
  rintro d' ⟨d2, e2, q2⟩
  obtain rfl : d2 = d' := e2.symm
  refine spec_mono (place_loop id _ 833 _ laterPlaces M.later _ ⟨by rw [pt]; decide +kernel, by rw [pt, hm.later.2]⟩ d2 q2 ?_ ?_) ?_
  · intro i it it' w g hi e q
    simp only [relation.offsets_loop2.body, e, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut]
    step with vec_get m.later i a3 (by omega) as ⟨f, c, v⟩
    step with later_place_spec' i (by omega) as ⟨p, hp, bp⟩
    step with vec_at w.val p q (by omega) as ⟨_, back, o⟩
    exact ⟨_, rfl, by rw [← hp, ← v]; exact o.put f c⟩
  · intro it it' w e
    simp [relation.offsets_loop2.body, e]
  · rintro d' ⟨d3, e3, q3⟩
    obtain rfl : d3 = d' := e3.symm
    rw [rb]; exact q3

end Refine.GlazeJoined.Rel
