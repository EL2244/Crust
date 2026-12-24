import Refine.Mqom.Proof.Tagged
import Refine.Mqom.Proof.Line
import Refine.Mqom.Proof.Equations
import Refine.Mqom.Proof.Pack
import Refine.Mqom.Proof.TreeCipher
import Refine.Mqom.Proof.AnswersGrid
import Refine.Mqom.Spec.Planes
/-! The maps on planes -/
namespace Refine.Mqom
open Faest hiding Params PK byte
open Aeneas Aeneas.Std Aeneas.Std.WP Result Selection Selection.Mqom Selection.Eval TfCore mqom mqom_threshold
open tf_core.bits (BitMatrix)
variable {P : Params} {p : params.Params} {D : K → K → K}

theorem gives_others {α : Type} {q : Prog (O P) α} (hq : Deterministic q) {a : α} :
    Gives D ((scheme P).others q) a ↔ ev (fns P D) q = a := by rw [gives_iff (det_others hq), ev_others]

theorem elements_back (l : Slice K) : BitMatrix.from_elements l ⦃ N => ∃ l', N.to_elements = ok l' ∧ l'.val = l.val ⦄ := by
  have e : (tab l.length fun row => (⟨bvOfFn 128 ((BitMatrix.ofFn l.length 128 fun row =>
      (l.val.getD row 0).val.getLsbD).entry row)⟩ : K)) = l.val := by
    refine List.ext_getElem (by simp [tab]) fun i _ hi => ?_
    simp only [tab, List.getElem_map, List.getElem_range]
    refine congrArg GF.mk (bv_ext fun j hj => ?_)
    simp [BitMatrix.entry, BitMatrix.ofFn, hi, hj]
  simp only [BitMatrix.from_elements, spec_ok, BitMatrix.to_elements]
  rw [dite_eq_left ⟨rfl, by simp [tab, BitMatrix.ofFn]⟩]
  exact ⟨_, rfl, (alloc.vec.Vec.from_val ..).trans e⟩

theorem forest_psi_spec {M l} (h : BitMatrix.to_elements M = ok l) :
    forest.psi M ⦃ N => ∃ l', N.to_elements = ok l' ∧ l'.val = l.val.map psi ⦄ := by
  simp only [forest.psi, h, bind_tc_ok]
  have : forest.psi_loop ⟨0#usize, l.len⟩ l ⦃ r => r.val = l.val.map psi ⦄ := by
    refine index_loop _ (fun k (r : alloc.vec.Vec K) => r.val = (l.val.take k).map psi ++ l.val.drop k) _ _ _ _ (by simp)
      (by simp) ?_ ?_
    · intro i it it' r hi e hr
      have hi' : i.val < l.val.length := by simpa using hi
      have hl : r.val.length = l.val.length := by simp [hr]; omega
      simp only [forest.psi_loop.body, e, bind_tc_ok, List.take_succ_eq_append_getElem hi', List.map_append]
      step*
      rw [List.drop_eq_getElem_cons hi'] at hr
      simp [*, hi'.le, -List.map_take, -List.getElem_cons_drop]
    · intro it it' r e hr
      simp [forest.psi_loop.body, e, hr]
  step with this as ⟨r, hr⟩
  exact hr ▸ deref_val r ▸ elements_back r.deref

theorem siblings_spec (left parents : Slice K) (h : left.length = parents.length) (h' : left.length ≤ 2 ^ 30) :
    forest.children left parents ⦃ l => l.val = (left.val.zip parents.val).flatMap fun (c, u) => [c, c + u] ⦄ := by
  have := usize_big
  unfold forest.children forest.children_loop
  step
  refine index_loop _ (fun k (r : alloc.vec.Vec K) => r.val.length = 2 * k ∧
    r.val = ((left.val.zip parents.val).take k).flatMap fun (c, u) => [c, c + u]) _ _ _ _ (by simp)
    (by simp [alloc.vec.Vec.with_capacity]) ?_ ?_
  · rintro i it it' r hi e ⟨hl, hr⟩
    have hi' : i.val < (left.val.zip parents.val).length := by simp; scalar_tac
    simp only [forest.children_loop.body, e, bind_tc_ok, Std.lift, List.take_succ_eq_append_getElem hi', List.flatMap_append, ← hr]
    step as ⟨a, ha⟩; step as ⟨b, hb⟩; step as ⟨c, hc⟩
    step with extend_spec as ⟨r', hr'⟩
    · exact fun _ _ => rfl
    exact ⟨_, rfl, by simp [hr', Array.make]; omega, by simp [hr', ha, hb, hc, Array.make]⟩
  · rintro it it' r e ⟨-, hr⟩
    simpa [forest.children_loop.body, e, List.take_of_length_le, h] using hr

theorem slice_flatMap {α β : Type} {f : α → List β} {k : Nat} (l : List α) (h : ∀ x ∈ l, (f x).length = k) {i : Nat}
    (hi : i < l.length) : ((l.flatMap f).drop (i * k)).take k = f l[i] := by
  induction l generalizing i with
  | nil => simp at hi
  | cons x l ih =>
    have := h x (by simp)
    cases i with
    | zero => simp [← this]
    | succ i =>
      rw [List.flatMap_cons, Nat.succ_mul, Nat.add_comm, ← List.drop_drop, List.drop_left' this]
      exact ih (fun y hy => h y (by simp [hy])) (by simpa using hi)

theorem tab_mul {α : Type} (a b : Nat) (f : Nat → α) :
    tab (a * b) f = (List.range a).flatMap fun i => tab b fun j => f (i * b + j) := by
  induction a with
  | zero => simp [tab]
  | succ a ih => rw [List.range_succ, List.flatMap_append, ← ih]; simp [tab, Nat.succ_mul, List.range_add]

theorem firsts (l : List (K × K)) (i : Nat) : (l.flatMap fun (c, d) => [c, d])[2 * i]? = l[i]?.map (·.1) := by
  induction l generalizing i with
  | nil => simp
  | cons x l ih => cases i <;> simp [Nat.mul_succ, ih]

theorem left_sums_spec {M l} (h : BitMatrix.to_elements M = ok l) (trees : Usize) (levels : List (List (K × K))) (pairs)
    (h0 : 0 < trees.val) (ht : levels.length = trees.val) (hp : ∀ x ∈ levels, x.length = pairs)
    (hl : l.val = levels.flatten.flatMap fun (c, d) => [c, d]) : forest.left_sums M trees ⦃ N =>
      ∃ l', N.to_elements = ok l' ∧ l'.val = levels.map fun x => (x.map (·.1)).sum ⦄ := by
  have lf : levels.flatten.length = trees.val * pairs := by
    rw [List.length_flatten, List.map_congr_left hp]; simp [ht]
  have ll : l.val.length = 2 * (trees.val * pairs) := by rw [hl, length_flatMap' (k := 2) _ _ fun _ _ => rfl, lf]
  have := l.property
  simp only [forest.left_sums, h, bind_tc_ok]
  step as ⟨z, hz⟩; step as ⟨v, hv, _⟩; · rfl
  step as ⟨a, ha⟩; step as ⟨b, hb⟩
  have hb : b.val = pairs := by
    rw [hb, ha, alloc.vec.Vec.len_val, alloc.vec.Vec.length, ll, Nat.mul_left_comm, Nat.mul_div_cancel_left _ h0]; omega
  step as ⟨c, hc⟩
  have : forest.left_sums_loop ⟨0#usize, c⟩ l v b ⦃ r => r.val = levels.map fun x => (x.map (·.1)).sum ⦄ := by
    refine index_loop _ (fun k (r : alloc.vec.Vec K) => r.val = tab trees.val fun e =>
      (((levels[e]!).take (k - e * pairs)).map (·.1)).sum) _ _ _ _ (by simp) (by simp [hv, hz, tab]) ?_ ?_
    · intro i it it' r hi e hr
      rw [hc, hb] at hi
      have p0 : 0 < pairs := Nat.pos_of_ne_zero fun e => by simp [e] at hi
      have hd : i.val / pairs < trees.val := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
      have hl' : r.val.length = trees.val := by simp [hr, tab]
      simp only [forest.left_sums_loop.body, e, bind_tc_ok]
      step as ⟨q, hq⟩; rw [hb] at hq
      step as ⟨g, back, hg, hback⟩; step as ⟨j, hj⟩; step as ⟨x, hx⟩; step as ⟨y, hy⟩
      refine ⟨_, rfl, ?_⟩
      have hm := Nat.mod_lt i.val p0
      have hdm := Nat.div_add_mod i.val pairs
      have le (e : Nat) (he : e < trees.val) : (levels[e]!).length = pairs := by simpa [ht ▸ he] using hp _ (List.getElem_mem (ht ▸ he))
      have hx' : (levels[q.val]!)[i.val % pairs]?.map (·.1) = some x := by
        have := firsts levels.flatten i.val
        rw [← hl, ← hj, List.getElem?_eq_getElem (by omega), ← hx] at this
        have e := slice_flatMap (f := id) levels hp (i := q.val) (by omega)
        rw [this, getElem!_pos levels q.val (by omega), show levels[q.val]'(by omega) = _ from e.symm, List.getElem?_take_of_lt hm,
          List.getElem?_drop, hq, Nat.mul_comm, hdm, List.flatMap_id]
      simp only [hback, alloc.vec.Vec.set_val_eq, hy, hg]
      refine List.ext_getElem (by simp [hl', tab]) fun e h1 _ => ?_
      have he : e < trees.val := by simpa [hl'] using h1
      simp only [hr, tab, List.getElem_set, List.getElem_map, List.getElem_range]
      split
      · subst e
        rw [show i.val + 1 - q.val * pairs = i.val % pairs + 1 by rw [hq, Nat.mul_comm]; omega,
          show i.val - q.val * pairs = i.val % pairs by rw [hq, Nat.mul_comm]; omega, List.take_succ, List.map_append,
          Option.toList_map.symm.trans (congrArg Option.toList hx')]
        simp [GF.add_zero]
      · rcases Nat.lt_or_gt_of_ne ‹_› with h | h
        · have := Nat.mul_le_mul_right pairs (show i.val / pairs + 1 ≤ e by omega)
          rw [Nat.add_mul, Nat.mul_comm _ pairs] at this
          rw [show i.val + 1 - e * pairs = 0 by omega, show i.val - e * pairs = 0 by omega]
        · have := Nat.mul_le_mul_right pairs (show e + 1 ≤ i.val / pairs by omega)
          rw [Nat.add_mul, Nat.mul_comm (_ / _) pairs] at this
          rw [List.take_of_length_le (by rw [le e he]; omega), List.take_of_length_le (by rw [le e he]; omega)]
    · intro it it' r e hr
      simp only [forest.left_sums_loop.body, e, bind_tc_ok, spec_ok]
      refine ⟨_, rfl, hr.trans (List.ext_getElem (by simp [tab, ht]) fun e h1 h2 => ?_)⟩
      have he : e < levels.length := by simpa using h2
      have := Nat.mul_le_mul_right pairs (show e + 1 ≤ trees.val by omega)
      simp only [tab, List.getElem_map, List.getElem_range, getElem!_pos levels e he]
      rw [List.take_of_length_le (by rw [hp _ (List.getElem_mem he), hc, hb]; rw [Nat.add_mul] at this; omega)]
  step with this as ⟨r, hr⟩
  exact hr ▸ deref_val r ▸ elements_back r.deref

theorem grows' : Grows := by
  refine ⟨fun P salt e d h _ _ _ _ => ?_, fun salt e j b _ _ _ => ⟨?_, ?_⟩, fun M l h => ?_,
    fun _ _ h h' => spec_imp_exists (siblings_spec _ _ h h'), fun M l _ _ _ h h0 ht hp hl => ?_⟩
  · obtain ⟨_, e', rfl⟩ := spec_imp_exists (key_spec salt e (.Derive d) (by simp [useCode]; omega))
    rw [e', nodeKey, show P.ell - h = d.val by omega]; rfl
  · obtain ⟨_, e', rfl⟩ := spec_imp_exists (key_spec salt e (.Commit j) (by simp [useCode]; omega))
    exact e'
  · obtain ⟨_, e', rfl⟩ := spec_imp_exists (key_spec salt e (.Expand b) (by simp [useCode]; omega))
    exact e'
  · obtain ⟨N, e, l', h⟩ := spec_imp_exists (forest_psi_spec h)
    exact ⟨N, l', e, h⟩
  · obtain ⟨N, e, l', h⟩ := spec_imp_exists (left_sums_spec h _ _ _ h0 ht hp hl)
    exact ⟨N, l', e, h⟩

theorem multiplies' : Multiplies := by
  intro P p D seed h
  obtain ⟨eqs, e, hl, hq⟩ := spec_imp_exists (expand_spec (D := D) h seed)
  refine ⟨eqs, _, e, (gives_others (det_equations _)).2 rfl, hl, fun x => ?_, fun count v l h0 h1 hv => ?_⟩
  · obtain ⟨l, e, hl⟩ := spec_imp_exists (embed_all_spec h x.to_slice (by simp))
    exact ⟨l, e, by simpa [Lanes, keyOf] using hl⟩
  obtain ⟨s, e, hs⟩ := spec_imp_exists (vectors_new_spec h h0 h1 hv)
  refine ⟨s, e, fun i q hi => ?_⟩
  obtain ⟨hi', rfl⟩ := List.getElem?_eq_some_iff.1 hi
  have hq := hq i hi' i.isLt
  obtain ⟨a, ea, ha⟩ := spec_imp_exists (times_spec h hs hq)
  obtain ⟨b, eb, hb⟩ := spec_imp_exists (times_transpose_spec h hs hq)
  obtain ⟨c, ec, hc⟩ := spec_imp_exists (dot_b_spec h hs hq)
  exact ⟨a, b, c, ea, ha, eb, hb, ec, hc, hq.b⟩

theorem commits' : Commits := by
  intro P p D salt coms aux leaves a h hl ha
  refine ⟨?_, fun c => (spec_imp_exists (batching_matrix_spec h c)).imp fun _ h => h.1⟩
  have (e : Nat) (he : e < P.tau) : (coms.toList.map (·.toList.flatMap pairBits))[e]! = coms[e].toList.flatMap pairBits := by
    simp [he]
  obtain ⟨out, e, ho⟩ := spec_imp_exists (commitments_spec h salt (leaves := leaves) (aux := a)
    (C := ((coms.toList.map (·.toList.flatMap pairBits))[·]!)) (fun e he => by
      simp [this e he, List.length_flatMap, pairBits, length_toList, Nat.mul_comm]) (by
      rw [hl, List.flatMap_def, List.flatMap_def]
      congr 1
      exact List.ext_getElem (by simp) fun i hi _ => by
        have : i < P.tau := by simpa using hi
        simp [this]) (by simp [ha]))
  refine ⟨out, e, by simpa [tab] using congrArg List.length ho, fun i c hc => (gives_others (det_hash _ _)).2 ?_⟩
  have : (out.val.map dig)[i.val]? = some (dig c) := by simp [hc]
  rw [ho] at this
  obtain ⟨-, -, ht, -⟩ := h.sizes
  simp [tab, ha] at this
  rw [← this]
  refine (ev_hash (P := P) (D := D) .hash7 _).trans ?_
  rcases h.cases with rfl | rfl <;> simp [Tag.domain, Mqom.Params.tail] <;> rfl

theorem row_words (h : Set P p) {M : BitMatrix} {e : Usize} {z : Vector (L P) P.m} (he : e.val < M.rows)
    (hz : bits (M.rowBytes e.val) = toBits (pack z 256)) {γ : Type} {k : _ → Result γ} {post}
    (hk : ∀ v : alloc.vec.Vec U16, Words v.val P.m (z.getD · 0) → k v ⦃ post ⦄) :
    (do let s ← M.row_bytes e; let v ← p.field.parse s; k v) ⦃ post ⦄ := by
  have := usize_big
  have l : (M.rowBytes e.val).length = 32 := by have := congrArg List.length hz; simp at this; omega
  rw [BitMatrix.row_bytes, dite_eq_left ⟨.inl he, by omega⟩, bind_tc_ok]
  step with parse_spec h (k := 256) as ⟨v, hv⟩
  have := h.sizes
  refine hk v ?_
  simp only [Slice.from_val, l, hz, Faest.ofBits_toBits] at hv
  rw [show 8 * 32 / P.b = P.m from Nat.div_eq_of_eq_mul_left b_pos (by omega)] at hv
  exact hv.congr fun i hi => (elem_pack' z (by omega) ⟨i, hi⟩).trans (by simp [Vector.getD, hi])

theorem batches' : Batches := by
  intro P p D coms matrices M₀ M₁ z₀ z₁ h hc hm hz
  have := usize_big
  have lm : matrices.val.length = coms.length := hm.length_eq.symm
  suffices presign.batched p p.field matrices M₀ M₁ ⦃ out => _ ⦄ by
    obtain ⟨out, e, ho⟩ := spec_imp_exists this
    exact ⟨out, fun e => ev (fns P D) (gamma (dig coms[e]!)), e,
      fun e he => (gives_others (det_gamma _)).2 (by simp [he]), ho⟩
  unfold presign.batched presign.batched_loop
  step
  refine index_loop _ (fun k (r : alloc.vec.Vec K) => r.val.length = 2 * k ∧ r.val = (List.range k).flatMap fun e =>
    [⟨pack (mulVec (ev (fns P D) (gamma (dig coms[e]!))) (z₀ e)) 128⟩,
      ⟨pack (mulVec (ev (fns P D) (gamma (dig coms[e]!))) (z₁ e)) 128⟩]) _ _ _ _ (by simp)
    (by simp [alloc.vec.Vec.with_capacity]) ?_ ?_
  · rintro i it it' r hi e ⟨hl, hr⟩
    have hi' : i.val < coms.length := by scalar_tac
    obtain ⟨h0, h1, e0, e1⟩ := hz i hi'
    simp only [presign.batched_loop.body, e, bind_tc_ok, List.range_succ, List.flatMap_append, ← hr]
    step as ⟨m, hm'⟩
    have hw := batching_matrix_spec h coms[i.val]
    rw [show hash.batching_matrix p coms[i.val] = ok m from by
      rw [hm']; exact (List.forall₂_iff_get.1 hm).2 i hi' (lm ▸ hi'), spec_ok] at hw
    refine row_words h h0 e0 fun u hu => ?_
    step with batch_spec h hw.deref hu.deref as ⟨a, ha⟩
    step as ⟨r1, h1'⟩
    refine row_words h h1 e1 fun v hv => ?_
    step with batch_spec h hw.deref hv.deref as ⟨b, hb⟩
    step as ⟨r2, h2'⟩
    · simp [h1']; omega
    refine ⟨_, rfl, by simp [h1', h2']; omega, ?_⟩
    simp only [h2', h1', ha, hb, getElem!_pos coms i.val hi', List.flatMap_singleton, List.append_assoc]
    rfl
  · rintro it it' r e ⟨-, hr⟩
    simpa [presign.batched_loop.body, e, lm] using hr

theorem lines' : Lines := by
  intro P p trees streams h ht hs mask
  have := usize_big
  have hn := h.sizes.1
  suffices line.of_trees p streams ⦃ r => r.1.val = _ ∧ bits r.2.1.val = _ ∧ r.2.2.val = _ ⦄ by
    obtain ⟨⟨a, b, c⟩, e, h⟩ := spec_imp_exists this
    exact ⟨a, b, c, e, h⟩
  have hs' : streams.val.map triple = trees.flatMap (·.toList.map fun s => (s.seed, s.w, s.v)) := by
    have := congrArg (List.map fun l : List K => (l[0]!, l[1]!, l[2]!)) hs
    rw [List.map_map, List.map_flatMap] at this
    simp only [List.map_map] at this
    exact this
  have ls : streams.val.length = trees.length * 2 ^ P.ell := by
    rw [← List.length_map triple, hs', length_flatMap' (k := 2 ^ P.ell) _ _ fun _ _ => by simp [length_toList], Nat.mul_comm]
  have := streams.property
  unfold line.of_trees
  step with leaves_spec h as ⟨leaves, hl⟩
  step as ⟨c, hc⟩
  · have := Nat.two_pow_pos P.ell; omega
  have hc : c.val = trees.length := by rw [hc, hl, Slice.len_val, Slice.length, ls, Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
  step as ⟨c2⟩
  have : line.of_trees_loop ⟨0#usize, c⟩ p streams leaves (alloc.vec.Vec.with_capacity K c) (alloc.vec.Vec.with_capacity _ c)
      (alloc.vec.Vec.with_capacity K c2) ⦃ a x u => a.val = trees.map (fun t => (t.map (·.w)).sum) ∧
      List.Forall₂ (fun (x : Std.Array U16 64#usize) t => Words x.val 64 ((x₀ t).getD · 0)) x.val trees ∧
      u.val = trees.flatMap fun t => [⟨pack (u₀ t) 128⟩, ⟨pack (u₁ t) 128⟩] ⦄ := by
    refine index_loop _ (fun k (r : alloc.vec.Vec K × alloc.vec.Vec (Std.Array U16 64#usize) × alloc.vec.Vec K) =>
      r.1.val = (trees.take k).map (fun t => (t.map (·.w)).sum) ∧
      List.Forall₂ (fun (x : Std.Array U16 64#usize) t => Words x.val 64 ((x₀ t).getD · 0)) r.2.1.val (trees.take k) ∧
      r.2.2.val = (trees.take k).flatMap fun t => [⟨pack (u₀ t) 128⟩, ⟨pack (u₁ t) 128⟩]) _ _ _ _ (by simp)
      (by simp [alloc.vec.Vec.with_capacity]) ?_ ?_
    · rintro i it it' ⟨a, x, u⟩ hi e ⟨ha, hx, hu⟩
      have hi' : i.val < trees.length := by omega
      have := Nat.mul_le_mul_right (2 ^ P.ell) (show i.val + 1 ≤ trees.length by omega)
      have := Nat.add_mul i.val 1 (2 ^ P.ell)
      have la : a.val.length = i.val := by simp [show a.val = _ from ha]; omega
      have lx : x.val.length = i.val := by simp [hx.length_eq]; omega
      have lu : u.val.length = 2 * i.val := by
        rw [show u.val = _ from hu, length_flatMap' (k := 2) _ _ fun _ _ => rfl]; simp; omega
      simp only [line.of_trees_loop.body, e, bind_tc_ok, Std.lift, List.take_succ_eq_append_getElem hi']
      step as ⟨j, hj⟩
      step as ⟨k, hk⟩
      step as ⟨m, hm⟩
      rw [hl] at hj hm; rw [hk] at hm
      step as ⟨s, hs, _⟩
      step with fold_spec h (t := trees[i.val]) as ⟨v, hv⟩
      · rw [hs, List.slice, List.map_take, List.map_drop, hj, hm, show (i.val + 1) * 2 ^ P.ell - i.val * 2 ^ P.ell = 2 ^ P.ell by omega]
        exact (congrArg (fun l : List (K × K × K) => (l.drop (i.val * 2 ^ P.ell)).take (2 ^ P.ell)) hs').trans
          (slice_flatMap (k := 2 ^ P.ell) trees (fun _ _ => by simp [length_toList]) hi')
      step with line_new_spec h (deref_val v ▸ hv) as ⟨l, hl⟩
      step as ⟨g, hg⟩; step as ⟨a', ha'⟩; step as ⟨x', hx'⟩
      step with extend_spec as ⟨u', hu'⟩
      · exact fun _ _ => rfl
      obtain ⟨y, z, hyz⟩ := List.length_eq_two.1 l.u.property
      obtain ⟨y', z', hyz'⟩ := List.length_eq_two.1 l.key_sum.property
      have h1 := hl.key_sum; have h2 := hl.u
      simp only [pair, hyz, hyz', List.getElem!_cons_zero, List.getElem!_cons_succ, Prod.mk.injEq] at h1 h2
      exact ⟨_, rfl, by simp [ha', show a.val = _ from ha, hg, hyz', h1, -List.take_append_getElem], hx' ▸ List.rel_append hx (by simpa using hl.x0),
        by simp [hu', show u.val = _ from hu, hyz, h2, -List.take_append_getElem]⟩
    · rintro it it' ⟨a, x, u⟩ e h
      simpa [line.of_trees_loop.body, e, hc] using h
  step with this as ⟨a, x, u, ha, hx, hu⟩
  have lx : x.val.length = trees.length := hx.length_eq
  step with interleave_spec h (v := fun e => (trees[e]?.map x₀).getD (.replicate _ 0)) as ⟨v, hv⟩
  · rw [deref_val]; omega
  · intro e he
    simpa [deref_val, show e < trees.length by simpa [deref_val, lx] using he] using
      (List.forall₂_iff_get.1 hx).2 e (by simpa using he) (by simpa [deref_val, lx] using he)
  rw [deref_val, lx] at hv
  step with serialize_spec h (n := 64 * trees.length) (x := .ofFn fun t =>
    ((trees[t.val % trees.length]?.map x₀).getD (.replicate _ 0)).getD (t.val / trees.length) 0) as ⟨b, hb⟩
  · exact (Words.congr hv fun i hi => by simp [Vector.getD, hi]).deref
  refine ⟨ha, hb.trans ?_, hu⟩
  rw [toBits, ← tab, tab_mul, ← List.map_id (List.range _), ← tab, tab_mul, List.flatMap_assoc, ← hn,
    ← List.map_coe_finRange_eq_range, List.flatMap_map]
  refine List.flatMap_congr fun ⟨c, hc⟩ _ => ?_
  conv => rhs; rw [← List.map_getElem_finRange trees, List.flatMap_map]
  rw [tab, List.flatMap_map, ← List.map_coe_finRange_eq_range, List.flatMap_map]
  refine List.flatMap_congr fun t _ => List.map_congr_left fun j hj => ?_
  have hj := List.mem_range.1 hj
  have l1 : c * trees.length + t.val < P.n * trees.length := by
    have := Nat.mul_le_mul_right trees.length (show c + 1 ≤ P.n from hc); rw [Nat.add_mul] at this; omega
  have l2 : (c * trees.length + t.val) * P.b + j < P.n * trees.length * P.b := by
    have := Nat.mul_le_mul_right P.b (show c * trees.length + t.val + 1 ≤ _ from l1); rw [Nat.add_mul _ 1] at this; omega
  simp [pack, l1, l2, lane hj, lane t.isLt, Vector.getD, x₀, hc]

end Refine.Mqom
