import Refine.MoulinMajorityFull.Proof.StreamSpentLane
open MoulinMajority
open Refine.MoulinMajorityFull.Spent
namespace Refine.MoulinMajorityFull
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full Finset Refine.MoulinMajorityFull.Spent
variable [X : MoulinMajority.Rust.Ext] {F : Type} {I : field.Scalar F} {m : ℕ}

omit X in
theorem Spent.draw_within (N : Usize) {s t} (h : StreamIs s t) (m : U64) (bits : U32) (room : Usize) (hN : N.val ≤ 8)
    (h1 : 1 ≤ bits.val) (h2 : bits.val ≤ 64) (e : ∀ i < room.val, ¬ t.word bits.val N.val i < m.val) :
    hash.Stream.draw_within N s m bits room = div := by
  unfold hash.Stream.draw_within hash.Stream.draw_within_loop
  refine div_of (loop_div (fun x => x.2.val) (fun x => ∃ k, x.2.val + k = room.val ∧ StreamIs x.1 (t.past (N.val * k)))
    _ _ _ ?_ ⟨0, rfl, by simpa using h⟩)
  rintro ⟨s, left⟩ ⟨k, k2, k3⟩
  dsimp only at k2 k3
  unfold hash.Stream.draw_within_loop.body
  dsimp only
  split
  swap
  · exact spend_div ..
  refine spec_dspec _ _ _ ?_
  step as ⟨left', hl⟩
  refine spec_bind (bytes_spec N k3) ?_
  rintro ⟨a, s'⟩ ⟨a1, a2⟩
  refine spec_bind (integer_spec a hN a1) fun i hi => mask_spec bits h1 h2 fun y hy => ?_
  step as ⟨x, hx⟩
  have ex : x.val = t.word bits.val N.val k := by rw [hx, UScalar.val_and, hy, Nat.and_two_pow_sub_one_eq_mod, hi]; rfl
  rw [past_past, ← Nat.mul_add_one] at a2
  rw [if_neg fun lt => e k (by scalar_tac) (by rw [← ex]; exact lt)]
  exact (spec_ok _).2 ⟨⟨k + 1, by dsimp only; scalar_tac, a2⟩, by dsimp only; scalar_tac⟩
omit X in
theorem draw_spent (N : Usize) {s} {g : MoulinMajority.Stream} {start : ℕ} (h : ReadsAt s g start) (m : U64) (bits : U32)
    (hb : bits.val = m.val.log2 + 1) (hN : N.val = (bits.val + 7) / 8) (hn : start + N.val * 1026 ≤ 2 ^ 25)
    (u : ¬ g.Unspent' m.val start 1) : hash.Stream.draw N s m bits = div := by
  obtain ⟨t, h1, h2⟩ := h
  have none (i) (hi : i < 1026) (lt : t.word bits.val N.val i < m.val) : False := u <| by
    show 1 ≤ (g.keptIn' m.val start 1026).length
    rw [← h2.kept hb hN hn]
    refine le_trans ?_ (kept_prefix (n := i + 1) hi).length_le
    rw [kept_succ, if_pos lt, List.length_append]
    exact Nat.le_add_left ..
  have : m.val.log2 < 64 := by
    rcases Nat.eq_zero_or_pos m.val with c | c
    · rw [c]; decide
    · exact (Nat.log2_lt c.ne').2 m.bv.isLt
  refine div_of ?_
  unfold hash.Stream.draw hash.words_for
  simp only [bind_assoc]
  step as ⟨a, ha⟩
  step as ⟨room, hr⟩
  rw [Spent.draw_within N h1 m bits room (by omega) (by omega) (by omega) fun i hi => none i (by omega)]
  exact div_bind (.div fun _ => False) fun _ h => h.elim

omit X in
theorem Spent.rounds {bits w : ℕ} (L : Laws I m) (z : Sizes m bits w) (n count : Usize) (starts : Slice Usize) (adds : Slice Bool)
    (base : List F) (T : ℕ → Xof) (hn : n.val ≤ 4) (hs : n.val ≤ starts.val.length) (ha : n.val ≤ adds.val.length)
    (hi : ∀ l < n.val, starts.val[l]!.val + count.val ≤ base.length) {l0 : ℕ} (h1 : l0 < n.val)
    (h2 : ((T l0).vals m bits w (2 * count.val + 1024)).length < count.val)
    (into : Slice F) (room : Usize) (four : hash.Four) (left : alloc.vec.Vec Usize) (all : Usize) (words : Slice U64) (kept : Slice F)
    (hr : room.val = 2 * count.val + 1024) (hf : FourIs four T) (hw : words.val.length = 204) (hk : kept.val.length = 17 * (24 / w))
    (h0 : ∀ d, Added L n.val count.val (starts.val[·]!.val) (adds.val[·]!) d base (fun _ => 0) into.val left.val all.val) :
    hash.draws_into_loop0 I count into starts adds n room four left all words kept ⦃ _ => False ⦄div := by
  unfold hash.draws_into_loop0
  generalize hR : 2 * count.val + 1024 = R at *
  generalize hK : 17 * (24 / w) = K at *
  have wK : w * K = 408 ∧ 0 < K := by rcases z.h3 with c | c <;> subst c hK <;> decide
  let d (l k : ℕ) : ZMod m := (((T l).vals m bits w R).getD k 0 : ℕ)
  refine loop_div (fun x => x.2.1.val) (fun x => ∃ a < R, x.2.1.val = R - a ∧ FourIs x.2.2.1 (fun l => (T l).past (w * a)) ∧
    x.2.2.2.2.2.1.val.length = 204 ∧ x.2.2.2.2.2.2.val.length = K ∧ Added L n.val count.val (starts.val[·]!.val) (adds.val[·]!) d base
      (fun l => min count.val ((T l).vals m bits w (min a R)).length) x.1.val x.2.2.2.1.val x.2.2.2.2.1.val) _ _ _ ?_
    ⟨0, by omega, hr, by simpa using hf, hw, hk, (h0 d).congr fun _ _ => by simp [Xof.vals]⟩
  rintro ⟨into, room, four, left, all, words, kept⟩ ⟨a, aR, x1, x2, x3, x4, s⟩
  dsimp only at x1 x2 x3 x4 s
  have few (b) := (vals_prefix (t := T l0) (m := m) (bits := bits) (w := w) (min_le_right b R)).length_le
  unfold hash.draws_into_loop0.body
  dsimp only
  rw [if_pos (by have := s.due h1; have := few a; scalar_tac)]
  refine bind_div (words_four_spec x2 words) ?_
  rintro ⟨four', words'⟩ ⟨y1, y2, y3⟩
  rw [x3] at y1 y2 y3
  refine div_bind (round_spent L z n count room starts adds d base _ (fun l => min count.val ((T l).vals m bits w (min (a + K) R)).length)
    words' (fun l => (T l).past (w * a)) _ hn hs ha hi y2 (fun j hj => (y3 j hj).trans (if_pos hj)) (fun l hl => ?_) into left all kept
    (x4.trans hK.symm) s) ?_
  · have e := vals_add (t := T l) (m := m) (bits := bits) (w := w) a (min K room.val)
    rw [show a + min K room.val = min (a + K) R by omega] at e
    have p := vals_prefix (t := T l) (m := m) (bits := bits) (w := w) (min_le_right (a + K) R)
    have le := congrArg List.length e
    rw [List.length_append] at le
    rw [hK, min_eq_left aR.le]
    refine ⟨by omega, fun j hj => ?_⟩
    simp only [d]
    rw [prefix_getD p (by omega), e, List.getD_append_right _ _ _ _ (by omega)]
    congr 2; omega
  rintro ⟨into', left', all', kept'⟩ ⟨u0, u1, u2⟩
  have more : K < room.val := by
    by_contra c
    have := u0 (by simpa [x4] using c) l0 h1
    have := few (a + K)
    omega
  have e : (core.num.Usize.saturating_sub room kept'.len).val = room.val - K := by
    rw [← x4, ← u1]
    exact (Rust.usize_mk_val _ (by have := room.hBounds; scalar_tac)).trans (by simp)
  simp only [Std.lift, bind_tc_ok, Std.uncurry_apply_pair, dspec_ok]
  refine ⟨⟨a + K, by omega, by omega, fun l hl => (y1 l hl).trans ?_, y2, u1.trans x4, u2⟩, by omega⟩
  dsimp only
  rw [past_past, Nat.mul_add, wK.1]
theorem draws_into_spent (L : Laws I m) (hw : (m.log2 + 8) / 8 = 3 ∨ (m.log2 + 8) / 8 = 6)
    (streams : alloc.vec.Vec hash.Stream) (count : Usize) (into : Slice F) (starts : Slice Usize) (adds : Slice Bool)
    (g : ℕ → MoulinMajority.Stream) (hn : streams.val.length ≤ 4) (hc : count.val ≤ 2 ^ 21)
    (ho : ∀ l (hl : l < streams.val.length), Opens streams.val[l] (g l))
    (hu : ∃ l < streams.val.length, ¬ (g l).Unspent' m 0 count.val) (hg : ∀ x ∈ into.val, L.good x)
    (hs : streams.val.length ≤ starts.val.length) (ha : streams.val.length ≤ adds.val.length)
    (hi : ∀ l < streams.val.length, starts.val[l]!.val + count.val ≤ into.val.length) :
    hash.draws_into I streams count into starts adds = div := by
  obtain ⟨l0, l1', l2⟩ := hu
  have z : Sizes m (m.log2 + 1) ((m.log2 + 8) / 8) := ⟨rfl, rfl, hw⟩
  generalize m.log2 + 1 = bits, (m.log2 + 8) / 8 = w at z
  choose t ht using ho
  let T (l : ℕ) : Xof := if h : l < streams.val.length then t l h else X.shake256 []
  obtain ⟨W, eW, hW⟩ := spec_imp_exists (width_spec L z)
  obtain ⟨zero, e0, -⟩ := spec_imp_exists L.zero
  have := z.h3
  have W0 : W.val ≠ 0 := by omega
  have := Code.usize_big
  refine div_of ?_
  unfold hash.draws_into hash.words_for hash.WORDS
  simp only [bind_assoc, eW, e0, bind_tc_ok]
  step as ⟨a, ha'⟩
  step as ⟨room, hr⟩
  refine Spent.bind_div (four_of_spec streams T hn fun l hl => by simp only [T, dif_pos hl]; exact (ht l hl).1) fun four hf => ?_
  step as ⟨left, el, _⟩
  step as ⟨all, hall⟩
  step as ⟨i, hi0⟩
  step as ⟨v, _, lv⟩
  simp only [secret_new, bind_tc_ok]
  step as ⟨i1, h1⟩
  step as ⟨i3, h3⟩
  refine Spent.bind_div (alloc.vec.from_elem_spec _ zero i3 (L.clone _)) fun v1 ⟨_, l1⟩ => ?_
  simp only [secret_deref_mut, alloc.vec.Vec.index_mut, core.slice.index.SliceIndexRangeFullSlice.index_mut, bind_tc_ok, pure,
    Std.uncurry_apply_pair]
  refine Spent.rounds L z streams.len count starts adds into.val T (by simpa using hn) (by simpa using hs) (by simpa using ha)
    (by simpa using hi) (l0 := l0) (by simpa using l1') ?_ into room four left all v.slice v1.slice (by omega)
    (fun l hl => (hf l hl).trans ?_) (by change v.length = _; omega) ?_ fun d => ?_
  · simp only [T, dif_pos l1', Xof.vals, List.length_map]
    have : w * (2 * count.val + 1024) ≤ 6 * (2 * count.val + 1024) := Nat.mul_le_mul_right _ (by omega)
    rw [(ht l0 l1').2.kept z.hb z.hw (by omega)]
    exact not_le.1 l2
  · dsimp only
    split
    · rfl
    · next c => simp only [T, dif_neg c]
  · change v1.length = _
    rw [l1, h3, h1, hW]
    rcases z.h3 with c | c <;> subst c <;> rfl
  · refine ⟨fun _ _ => Nat.zero_le _, by simp [el], fun l hl => ?_, by simp [hall], rfl, hg, fun i _ => ?_⟩
    · rw [el, getElem!_pos _ _ (by simpa using hl)]; simp
    · rw [addedAt, sum_eq_zero fun l _ => if_neg (by omega), add_zero]
end Refine.MoulinMajorityFull
