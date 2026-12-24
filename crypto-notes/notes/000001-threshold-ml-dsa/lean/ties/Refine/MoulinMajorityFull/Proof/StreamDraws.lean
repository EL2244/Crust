import Refine.MoulinMajorityFull.Proof.StreamDrawsLane
namespace Refine.MoulinMajorityFull
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full Finset
variable [X : MoulinMajority.Rust.Ext] {F : Type} {I : field.Scalar F} {m : ℕ}

omit X in
theorem rounds_spec {bits w : ℕ} (L : Laws I m) (z : Sizes m bits w) (n count : Usize) (starts : Slice Usize) (adds : Slice Bool)
    (d : ℕ → ℕ → ZMod m) (base : List F) (T : ℕ → Xof) (hn : n.val ≤ 4) (hs : n.val ≤ starts.val.length) (ha : n.val ≤ adds.val.length)
    (hi : ∀ l < n.val, starts.val[l]!.val + count.val ≤ base.length)
    (hd : ∀ l < n.val, count.val ≤ ((T l).vals m bits w (2 * count.val + 1024)).length ∧
      ∀ k < count.val, d l k = (((T l).vals m bits w (2 * count.val + 1024)).getD k 0 : ℕ))
    (into : Slice F) (room : Usize) (four : hash.Four) (left : alloc.vec.Vec Usize) (all : Usize) (words : Slice U64) (kept : Slice F)
    (hr : room.val = 2 * count.val + 1024) (hf : FourIs four T) (hw : words.val.length = 204) (hk : kept.val.length = 17 * (24 / w))
    (h0 : Added L n.val count.val (starts.val[·]!.val) (adds.val[·]!) d base (fun _ => 0) into.val left.val all.val) :
    hash.draws_into_loop0 I count into starts adds n room four left all words kept ⦃ r => ∃ left all,
      Added L n.val count.val (starts.val[·]!.val) (adds.val[·]!) d base (fun _ => count.val) r.val left all ⦄ := by
  unfold hash.draws_into_loop0
  generalize hR : 2 * count.val + 1024 = R at *
  generalize hK : 17 * (24 / w) = K at *
  have wK : w * K = 408 ∧ 0 < K := by rcases z.h3 with c | c <;> subst c hK <;> decide
  refine loop.spec_decr_nat (fun x => x.2.1.val) (fun x => ∃ a, x.2.1.val = R - a ∧ FourIs x.2.2.1 (fun l => (T l).past (w * a)) ∧
    x.2.2.2.2.2.1.val.length = 204 ∧ x.2.2.2.2.2.2.val.length = K ∧ Added L n.val count.val (starts.val[·]!.val) (adds.val[·]!) d base
      (fun l => min count.val ((T l).vals m bits w (min a R)).length) x.1.val x.2.2.2.1.val x.2.2.2.2.1.val) _ _ _ ?_
    ⟨0, hr, by simpa using hf, hw, hk, h0.congr fun _ _ => by simp [Xof.vals]⟩
  rintro ⟨into, room, four, left, all, words, kept⟩ ⟨a, x1, x2, x3, x4, s⟩
  dsimp only at x1 x2 x3 x4 s
  unfold hash.draws_into_loop0.body
  dsimp only
  split
  · next pos =>
    have aR : a < R := by
      by_contra c
      have := s.all
      rw [min_eq_right (by omega), sum_eq_zero fun l hl => by have := (hd l (mem_range.1 hl)).1; omega] at this
      scalar_tac
    refine spec_bind (words_four_spec x2 words) ?_
    rintro ⟨four', words'⟩ ⟨y1, y2, y3⟩
    rw [x3] at y1 y2 y3
    refine spec_bind (round_lanes L z n count room starts adds d base _ (fun l => min count.val ((T l).vals m bits w (min (a + K) R)).length)
      words' (fun l => (T l).past (w * a)) _ hn hs ha hi y2 (fun j hj => (y3 j hj).trans (if_pos hj)) (fun l hl => ?_) into left all kept
      (x4.trans hK.symm) s) ?_
    · obtain ⟨d1, d2⟩ := hd l hl
      have e := vals_add (t := T l) (m := m) (bits := bits) (w := w) a (min K room.val)
      rw [show a + min K room.val = min (a + K) R by omega] at e
      have p := vals_prefix (t := T l) (m := m) (bits := bits) (w := w) (min_le_right (a + K) R)
      have le := congrArg List.length e
      rw [List.length_append] at le
      rw [hK, min_eq_left aR.le]
      refine ⟨by omega, fun h => ?_, fun j hj => ?_⟩
      · rw [min_eq_right (show R ≤ a + K by have : room.val ≤ kept.val.length := by simpa using h
                                            omega)]; omega
      · rw [d2 _ (by omega), prefix_getD p (by omega), e, List.getD_append_right _ _ _ _ (by omega)]
        congr 2; omega
    rintro ⟨into', left', all', kept'⟩ ⟨u1, u2⟩
    have e : (core.num.Usize.saturating_sub room kept'.len).val = room.val - K := by
      rw [← x4, ← u1]
      exact (Rust.usize_mk_val _ (by have := room.hBounds; scalar_tac)).trans (by simp)
    simp only [Std.lift, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
    refine ⟨⟨a + K, by omega, fun l hl => (y1 l hl).trans ?_, y2, u1.trans x4, u2⟩, by omega⟩
    dsimp only
    rw [past_past, Nat.mul_add, wK.1]
  · next zero =>
    refine (spec_ok _).2 ⟨_, _, s.congr fun l hl => ?_⟩
    have := s.due hl
    scalar_tac
theorem draws_into_spec (L : Laws I m) (hw : (m.log2 + 8) / 8 = 3 ∨ (m.log2 + 8) / 8 = 6)
    (streams : alloc.vec.Vec hash.Stream) (count : Usize) (into : Slice F) (starts : Slice Usize) (adds : Slice Bool)
    (g : ℕ → MoulinMajority.Stream) (hn : streams.val.length ≤ 4) (hc : count.val ≤ 2 ^ 21)
    (ho : ∀ l (hl : l < streams.val.length), Opens streams.val[l] (g l))
    (hu : ∀ l < streams.val.length, (g l).Unspent' m 0 count.val) (hg : ∀ x ∈ into.val, L.good x)
    (hs : streams.val.length ≤ starts.val.length) (ha : streams.val.length ≤ adds.val.length)
    (hi : ∀ l < streams.val.length, starts.val[l]!.val + count.val ≤ into.val.length) :
    hash.draws_into I streams count into starts adds ⦃ r => r.val.length = into.val.length ∧ (∀ x ∈ r.val, L.good x) ∧
      ∀ i < into.val.length, (r.val.map L.val).getD i 0 = (into.val.map L.val).getD i 0 +
        drawnAt m streams.val.length count.val g (starts.val[·]!.val) (adds.val[·]!) i ⦄ := by
  have z : Sizes m (m.log2 + 1) ((m.log2 + 8) / 8) := ⟨rfl, rfl, hw⟩
  generalize m.log2 + 1 = bits, (m.log2 + 8) / 8 = w at z
  choose t ht using ho
  let T (l : ℕ) : Xof := if h : l < streams.val.length then t l h else X.shake256 []
  have full (l) (hl : l < streams.val.length) : count.val ≤ ((T l).vals m bits w (2 * count.val + 1024)).length ∧ ∀ k < count.val,
      ((T l).vals m bits w (2 * count.val + 1024)).getD k 0 = (g l).draw m k := by
    obtain ⟨f1, f2⟩ := (ht l hl).2.draw z.hb z.hw (by have := z.h3; omega) hc (hu l hl)
    simp only [T, dif_pos hl, Xof.vals, List.length_map]
    refine ⟨f1, fun k hk => ?_⟩
    rw [← f2 k hk]
    exact List.getD_map (f := Prod.fst) (d := (0 : ℕ × ℕ)) ..
  obtain ⟨W, eW, hW⟩ := spec_imp_exists (width_spec L z)
  obtain ⟨zero, e0, -⟩ := spec_imp_exists L.zero
  have := z.h3
  have W0 : W.val ≠ 0 := by omega
  have := Code.usize_big
  unfold hash.draws_into hash.words_for hash.WORDS
  simp only [bind_assoc, eW, e0, bind_tc_ok]
  step as ⟨a, ha'⟩
  step as ⟨room, hr⟩
  refine spec_bind (four_of_spec streams T hn fun l hl => by simp only [T, dif_pos hl]; exact (ht l hl).1) fun four hf => ?_
  step as ⟨left, el, _⟩
  step as ⟨all, hall⟩
  step as ⟨i, hi0⟩
  step as ⟨v, _, lv⟩
  simp only [secret_new, bind_tc_ok]
  step as ⟨i1, h1⟩
  step as ⟨i3, h3⟩
  refine spec_bind (alloc.vec.from_elem_spec _ zero i3 (L.clone _)) fun v1 ⟨_, l1⟩ => ?_
  simp only [secret_deref_mut, alloc.vec.Vec.index_mut, core.slice.index.SliceIndexRangeFullSlice.index_mut, bind_tc_ok, pure,
    Std.uncurry_apply_pair]
  refine spec_mono (rounds_spec L z streams.len count starts adds (fun l k => ((g l).draw m k : ZMod m)) into.val T
    (by simpa using hn) (by simpa using hs) (by simpa using ha) (by simpa using hi) (fun l hl => ?_) into room four left all
    v.slice v1.slice (by omega) (fun l hl => (hf l hl).trans ?_) (by change v.length = _; omega) ?_ ?_) fun r h => ?_
  · obtain ⟨f1, f2⟩ := full l (by simpa using hl)
    exact ⟨f1, fun k hk => by rw [f2 k hk]⟩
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
  · obtain ⟨_, _, h⟩ := h
    exact ⟨h.size, h.good, fun i hi => (h.val i hi).trans (by rw [Code.vec_len_val]; unfold addedAt drawnAt; with_reducible rfl)⟩
end Refine.MoulinMajorityFull
