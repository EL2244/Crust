import Refine.GlazeLasting.Proof.Check.Base
/-! # The lanes and the second weights -/
noncomputable section
namespace Refine.GlazeLasting.Check
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting Classical Finset
open Glaze (F Runs cshake label two draws)
open Glaze.Argument (After labelled_after after_absorb after_finish sample)
open Mldsa (Gives)
open MoulinUnaided (Word)
open MoulinUnaided.Wire (Holding)

/-- What the draws modulo P give. -/
def DrawsP : Prop := ∀ {f i} (s : mldsa.keccak.Stream), Gives s f i → Runs (pairs.draw_p s) (sample f i) fun r y => Word r.1 y.1 ∧ Gives r.2 f y.2
def factor (ts : List (ℕ × F)) (s : ℕ) : F := ((ts.filter (·.1 = s)).map (·.2)).sum
theorem range_set {α} (w : ℕ → α) (n i a) : ((List.range n).map w).set i a = (List.range n).map (Function.update w i a) := by
  refine List.ext_getElem (by simp) fun j h1 h2 => ?_
  simp only [List.getElem_set, List.getElem_map, List.getElem_range, Function.update_apply, eq_comm]
theorem range_at {α} [Inhabited α] (w : ℕ → α) {n i} (h : i < n) : ((List.range n).map w)[i]! = w i := by
  rw [getElem!_pos _ i (by simpa using h)]; simp

theorem factors_loop {c x} (h : ClaimIs c x) {n} (fit : ∀ t ∈ x.terms, t.1 < n) (W : alloc.vec.Vec (alloc.vec.Vec U64)) (l : Usize) (hl : l.val < W.val.length)
    {w : ℕ → F} (hw : Holding W.val[l.val].val ((List.range n).map w)) {z a} (hz : Word z a) :
    check.lanes_loop0_loop0_loop0 ⟨0#usize, alloc.vec.Vec.len c.terms⟩ W l z c.terms ⦃ r =>
      ∃ v, r.val = W.val.set l.val v ∧ Holding v.val ((List.range n).map fun s => w s + a * factor x.terms s) ⦄ := by
  have hc := h.1.length_eq
  unfold check.lanes_loop0_loop0_loop0
  refine index_loop _ (fun k r => ∃ v, r.val = W.val.set l.val v ∧ Holding v.val ((List.range n).map fun s => w s + a * factor (x.terms.take k) s))
    _ _ _ _ (by simp) ⟨W.val[l.val], by simp, by simpa [factor] using hw⟩ ?_ ?_
  · rintro i it it' y hi e ⟨v, h1, h2⟩
    have hi' : i.val < c.terms.val.length := by simpa using hi
    have t := rel_get h.1 hi'
    have lt := fit x.terms[i.val]! (by rw [getElem!_pos x.terms _ (by omega)]; exact List.getElem_mem _)
    have hy : l.val < y.val.length := by rw [h1]; simpa using hl
    have ev : y.val[l.val] = v := by simp [h1]
    have lv : v.val.length = n := by simpa using held_length h2
    simp only [check.lanes_loop0_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair, vec_at c.terms i hi', vec_at y l hy, vec_mut y l hy, ev]
    generalize c.terms.val[i.val] = p at t ⊢
    obtain ⟨p, q⟩ := p
    have hp : p.val < v.val.length := by rw [lv]; exact t.1 ▸ lt
    simp only [uncurry_apply_pair, bind_tc_ok, vec_at v p hp, vec_mut v p hp] at t ⊢
    refine spec_bind (MoulinUnaided.fp_mul hz t.2) fun m hm => spec_bind (MoulinUnaided.fp_add (held_get h2 hp) hm) fun u hu => (spec_ok _).2 ?_
    refine ⟨_, rfl, v.set p u, by simp [h1], ?_⟩
    have := held_set h2 p.val hu
    rw [range_set, range_at _ (by omega)] at this
    simp only [alloc.vec.Vec.set_val_eq]
    convert this using 2
    funext s
    rw [take_succ! (by omega), Function.update_apply, t.1]
    generalize x.terms[i.val]! = u
    by_cases c : s = u.1
    · subst c; simp [factor, List.filter_append]; ring
    · simp [factor, List.filter_append, c, Ne.symm c]
  · rintro it it' y e ⟨v, h1, h2⟩
    simp only [check.lanes_loop0_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    simp only [vec_len_val, hc, List.take_length] at h2
    exact ⟨_, rfl, v, h1, h2⟩

theorem sum_snoc (xs : List F) (a : F) (g : ℕ → F) :
    ∑ i ∈ range (xs ++ [a]).length, (xs ++ [a])[i]! * g i = ∑ i ∈ range xs.length, xs[i]! * g i + a * g xs.length := by
  rw [List.length_append, List.length_singleton, sum_range_succ]
  congr 1
  · exact sum_congr rfl fun i hi => by have := mem_range.1 hi; rw [getElem!_pos _ i (by simp; omega), getElem!_pos _ i this, List.getElem_append_left this]
  · simp

theorem lane_loop (dp : DrawsP) (c : Slice check.Claim) {x} (h : ClaimsAre c.val x) {n} (fit : ∀ a ∈ x, ∀ t ∈ a.terms, t.1 < n) {f i} (s) (hs : Gives s f i)
    (W : alloc.vec.Vec (alloc.vec.Vec U64)) (V : alloc.vec.Vec U64) (l : Usize) (hl : l.val < W.val.length) (hl' : l.val < V.val.length)
    (hw : Holding W.val[l.val].val (.replicate n (0 : F))) (hv : Word V.val[l.val] (0 : F)) :
    Runs (check.lanes_loop0_loop0 ⟨0#usize, Slice.len c⟩ c s W V l) (draws (sample f) x.length i) fun r y => Gives r.1 f y.2 ∧
      (∃ v, r.2.1.val = W.val.set l.val v ∧ Holding v.val (weights x y.1 n)) ∧ ∃ u, r.2.2.val = V.val.set l.val u ∧ Word u (target x y.1) := by
  have hc := h.length_eq
  rw [show x.length = (Slice.len c).val by simp [hc]]
  unfold check.lanes_loop0_loop0
  refine Glaze.Runs.draws_loop _ _ (fun xs j r => Gives r.1 f j ∧ (∃ v, r.2.1.val = W.val.set l.val v ∧
      Holding v.val ((List.range n).map fun s => ∑ i ∈ range xs.length, xs[i]! * factor x[i]!.terms s)) ∧
      ∃ u, r.2.2.val = V.val.set l.val u ∧ Word u (∑ i ∈ range xs.length, xs[i]! * x[i]!.value)) _ _ _ _
    ⟨hs, ⟨W.val[l.val], by simp, by simpa using hw⟩, V.val[l.val], by simp, by simpa using hv⟩ ?_ ?_
  · rintro k it it' ⟨s, y, z⟩ xs j hk e ek ⟨g, ⟨v, h1, h2⟩, u, h3, h4⟩
    have hk' : k.val < c.val.length := by simpa using hk
    have t := rel_get h hk'
    dsimp only at g h1 h2 h3 h4
    have hy : l.val < y.val.length := by rw [h1]; simpa using hl
    have hz : l.val < z.val.length := by rw [h3]; simpa using hl'
    have ez : z.val[l.val] = u := by simp [h3]
    simp only [check.lanes_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    rw [← Option.map_id_apply (x := sample f j)]
    refine Glaze.Runs.map (dp s g) ?_
    rintro ⟨a, s1⟩ ⟨b, j1⟩ - ⟨ha, g1⟩
    simp only [uncurry_apply_pair, slice_at c k hk', bind_tc_ok, vec_at z l hz, vec_mut z l hz, ez]
    refine spec_bind (MoulinUnaided.fp_mul ha t.2) fun m hm => spec_bind (MoulinUnaided.fp_add h4 hm) fun o ho => ?_
    refine spec_bind (factors_loop t (fit _ (by rw [getElem!_pos x _ (by omega)]; exact List.getElem_mem _)) y l hy (by simpa [h1] using h2) ha) ?_
    rintro y1 ⟨v1, e1, h5⟩
    refine (spec_ok _).2 ⟨_, rfl, g1, ⟨v1, by simp [e1, h1], ?_⟩, o, by simp [h3], ?_⟩
    · simp only [id, sum_snoc, ek]; simpa only [ek, List.getElem!_eq_getElem?_getD] using h5
    · simp only [id, sum_snoc, ek]; simpa only [ek] using ho
  · rintro it it' ⟨s, y, z⟩ xs j e ek ⟨g, h1, h2⟩
    simp only [check.lanes_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    rw [Slice.len_val, Slice.length, hc] at ek
    rw [ek] at h1 h2
    exact ⟨_, rfl, g, h1, h2⟩

theorem lanes_loop (dp : DrawsP) (c : Slice check.Claim) {x} (h : ClaimsAre c.val x) {n} (fit : ∀ a ∈ x, ∀ t ∈ a.terms, t.1 < n) {f i} (s) (hs : Gives s f i)
    (W : alloc.vec.Vec (alloc.vec.Vec U64)) (V : alloc.vec.Vec U64) (m : Usize) (hW : W.val.length = m.val) (hV : V.val.length = m.val)
    (hw : ∀ v ∈ W.val, Holding v.val (.replicate n (0 : F))) (hv : ∀ v ∈ V.val, Word v (0 : F)) :
    Runs (check.lanes_loop0 ⟨0#usize, m⟩ c s W V) (draws (draws (sample f) x.length) m.val i) fun r y => Gives r.1 f y.2 ∧
      List.Forall₂ (fun v w => Holding v.val w) r.2.1.val ((List.range m.val).map fun l => weights x y.1[l]! n) ∧
      Holding r.2.2.val ((List.range m.val).map fun l => target x y.1[l]!) := by
  unfold check.lanes_loop0
  refine Glaze.Runs.draws_loop _ _ (fun xs j r => Gives r.1 f j ∧ r.2.1.val.length = m.val ∧ r.2.2.val.length = m.val ∧ ∀ l < m.val,
      Holding r.2.1.val[l]!.val (if l < xs.length then weights x xs[l]! n else .replicate n 0) ∧
      Word r.2.2.val[l]! (if l < xs.length then target x xs[l]! else 0)) _ _ _ _ ⟨hs, hW, hV, fun l hl => ?_⟩ ?_ ?_
  · rw [getElem!_pos W.val l (by omega), getElem!_pos V.val l (by omega)]
    exact ⟨hw _ (List.getElem_mem _), hv _ (List.getElem_mem _)⟩
  · rintro k it it' ⟨s, y, z⟩ xs j hk e ek ⟨g, h1, h2, h3⟩
    dsimp only at g h1 h2 h3
    have t := h3 k.val hk
    rw [if_neg (by omega), if_neg (by omega), getElem!_pos y.val _ (by omega), getElem!_pos z.val _ (by omega)] at t
    simp only [check.lanes_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    rw [← Option.map_id_apply (x := draws _ _ j)]
    refine Glaze.Runs.map (lane_loop dp c h fit s g y z k (by omega) (by omega) t.1 t.2) ?_
    rintro ⟨s1, y1, z1⟩ ⟨b, j1⟩ - ⟨g1, ⟨v, e1, h4⟩, u, e2, h5⟩
    dsimp only at e1 e2 h4 h5
    refine (spec_ok _).2 ⟨_, rfl, g1, by simp [e1, h1], by simp [e2, h2], fun l hl => ?_⟩
    have := h3 l hl
    simp only [id, e1, e2, List.length_append, List.length_singleton]
    rcases Nat.lt_trichotomy l k.val with c | rfl | c
    · rw [if_pos (by omega), if_pos (by omega)] at this ⊢
      simpa [List.getElem?_set_ne (Nat.ne_of_gt c), List.getElem?_append_left (show l < xs.length by omega)] using this
    · rw [if_pos (by omega), if_pos (by omega)]
      simpa [h1, h2, ← ek, show xs.length < m.val by omega] using And.intro h4 h5
    · rw [if_neg (by omega), if_neg (by omega)] at this ⊢
      simpa [List.getElem?_set_ne (Nat.ne_of_lt c)] using this
  · rintro it it' ⟨s, y, z⟩ xs j e ek ⟨g, h1, h2, h3⟩
    simp only [check.lanes_loop0.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    dsimp only at h1 h2 h3
    refine ⟨_, rfl, g, List.forall₂_of_length_eq_of_get (by simp [h1]) fun l a b => ?_, held_iff.2 (List.forall₂_of_length_eq_of_get (by simp [h2]) fun l a b => ?_)⟩
    · dsimp only at a
      have := (h3 l (by omega)).1
      rw [if_pos (by omega), getElem!_pos y.val l a] at this; simpa using this
    · dsimp only at a
      have := (h3 l (by omega)).2
      rw [if_pos (by omega), getElem!_pos z.val l a] at this; simpa using this

variable [Arith.Laws]
theorem beta_loop {f i} (s) (hs : Gives s f i) (m : Usize) (v : alloc.vec.Vec zq.Zq) (hv : v.val = []) :
    Runs (check.lanes_loop1 ⟨0#usize, m⟩ s v) (draws (drawQ f) m.val i) fun r y => AreZ r.val y.1 ∧ y.1.length = m.val := by
  unfold check.lanes_loop1
  refine Glaze.Runs.draws_loop _ _ (fun xs j r => Gives r.1 f j ∧ AreZ r.2.val xs) _ _ _ _ ⟨hs, hv ▸ .nil⟩ ?_ ?_
  · rintro k it it' ⟨s, y⟩ xs j hk e ek ⟨g, h⟩
    have := h.length
    simp only [check.lanes_loop1.body, e, bind_tc_ok, uncurry_apply_pair]
    rw [← Option.map_id_apply (x := drawQ f j)]
    refine Glaze.Runs.map (Arith.Laws.draw s g) ?_
    rintro ⟨a, s1⟩ ⟨b, j1⟩ - ⟨ha, g1⟩
    simp only [uncurry_apply_pair]
    step as ⟨y1, e1⟩
    exact ⟨_, rfl, g1, e1 ▸ h.push ha⟩
  · rintro it it' ⟨s, y⟩ xs j e ek ⟨g, h⟩
    simp only [check.lanes_loop1.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, h, ek⟩

theorem lanes_spec (dp : DrawsP) (cx) (c : Slice check.Claim) {x} (h : ClaimsAre c.val x) (m n : Usize) (fit : ∀ a ∈ x, ∀ t ∈ a.terms, t.1 < n.val) :
    Runs (check.lanes cx c m n) (lanes (bytes cx.val) x.length m.val) fun r y =>
      List.Forall₂ (fun v w => Holding v.val w) r.1.val ((List.range m.val).map fun l => weights x y.1[l]! n.val) ∧
      Holding r.2.1.val ((List.range m.val).map fun l => target x y.1[l]!) ∧ AreZ r.2.2.val y.2 ∧ y.2.length = m.val := by
  unfold check.lanes lanes
  simp only [lift, bind_tc_ok, mldsa.keccak.Xof.with]
  refine .step (spec_mono (labelled_after _ "glaze-lasting/lanes" (by decide) (by decide) (by simp)) fun x0 h0 => ?_)
  refine .step (spec_mono (after_absorb _ _ h0) fun x1 h1 => .step (spec_mono (after_finish _ h1) fun s hs => ?_))
  rw [List.nil_append, to_slice_val] at hs
  refine .step (spec_mono (alloc.vec.from_elem_spec _ _ _ rfl) fun v hv => ?_)
  refine .step (spec_mono (alloc.vec.from_elem_spec _ _ _ (clone_vec _ (fun _ => rfl) v)) fun W hW => ?_)
  refine .step (spec_mono (alloc.vec.from_elem_spec _ _ _ rfl) fun V hV => ?_)
  refine .bind (lanes_loop dp c h fit s hs W V m (by simp [hW.1]) (by simp [hV.1]) ?_ ?_) ?_
  · intro a ha; rw [hW.1] at ha; rw [List.eq_of_mem_replicate ha, hv.1]; exact held_replicate _
  · intro a ha; rw [hV.1] at ha; rw [List.eq_of_mem_replicate ha]; exact MoulinUnaided.fp_zero
  rintro ⟨s1, W1, V1⟩ ⟨psi, i⟩ - ⟨g, h1, h2⟩
  simp only [uncurry_apply_pair]
  refine .bind (beta_loop s1 g m _ rfl) ?_
  rintro b ⟨beta, j⟩ - ⟨h3, h4⟩
  exact .ok ⟨h1, h2, h3, h4⟩

theorem second_spec (big : 2 ^ 61 ≤ Usize.max) (cx) (p v : Usize) (sent : Slice zq.Zq) {y} (h : AreZ sent.val y) (few : y.length ≤ 2 ^ 20) (m : Usize) (hm : m.val ≤ 5) :
    Runs (check.second cx p v sent m) (second (bytes cx.val) p.val v.val m.val y) fun r xi => AreZ r.val xi ∧ xi.length = 2 * m.val := by
  have := h.length
  unfold check.second second
  simp only [lift, bind_tc_ok]
  refine .step (spec_mono (labelled_after _ "glaze-lasting/second" (by decide) (by decide) (by simp)) fun x0 h0 => ?_)
  refine .step (spec_mono (Arith.Laws.pack sent _ h (by simp; omega)) fun b hb => ?_)
  have lb : b.val.length = (132 * y.length + 7) / 8 := by simpa using congrArg List.length hb
  refine .step (spec_mono (after_string' _ _ h0 (by simp)) fun x1 h1 => .step (spec_mono (after_string' _ _ h1 (by simp)) fun x2 h2 => ?_))
  refine .step (spec_mono (after_string' _ _ h2 (by simp; omega)) fun x3 h3 => .step (spec_mono (after_finish _ h3) fun s hs => ?_))
  refine .step ?_
  step as ⟨k, hk⟩
  have e : bytes [UScalar.cast .U8 p, UScalar.cast .U8 v] = le 1 p.val ++ le 1 v.val := by rw [← le_cast8, ← le_cast8, ← bytes_append]; rfl
  simp only [deref_val, hb, to_slice_val, Array.make_val, e] at hs
  refine .step ?_
  step as ⟨k', hk'⟩
  rw [← hk']
  refine runs_image ?_
  have hs' : Gives s (Glaze.stream cshake "glaze-lasting/second" [bytes cx.val, le 1 p.val ++ le 1 v.val, packZ y]) 0 := by
    simpa [Glaze.stream, Glaze.strings] using hs
  exact beta_loop s hs' k' (alloc.vec.Vec.with_capacity zq.Zq k) rfl
end Refine.GlazeLasting.Check
