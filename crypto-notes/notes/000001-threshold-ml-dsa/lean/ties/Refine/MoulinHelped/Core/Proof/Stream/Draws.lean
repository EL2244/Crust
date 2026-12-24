import Refine.MoulinHelped.Core.Proof.Stream.DrawsLane
import Refine.MoulinHelped.Core.Proof.Stream.Hash
open Refine.Moulin MoulinHelped
namespace Refine.Helped
open Rust hiding span_loop slice_eq array_eq
open moulin_core
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_core Finset
variable [X : moulin_core.Ext] {F : Type} {I : field.Scalar F} {m : ℕ}

omit X in
theorem rounds_spec {bits w : ℕ} (L : Laws I m) (z : Sizes m bits w) (n count : Usize) (starts : Slice Usize) (adds : Slice Bool)
    (d : ℕ → ℕ → ZMod m) (base : List F) (T : ℕ → Xof) (R : ℕ) (R0 : 0 < R) (hn : n.val ≤ 4) (hs : n.val ≤ starts.val.length)
    (ha : n.val ≤ adds.val.length) (hi : ∀ l < n.val, starts.val[l]!.val + count.val ≤ base.length)
    (hd : ∀ l < n.val, ∀ k, d l k = (((T l).vals' m bits w R).getD k 0 : ℕ))
    (into : Slice F) (room : Usize) (four : hash.Four) (left : alloc.vec.Vec Usize) (all : Usize) (words : Slice U64) (kept : Slice F)
    (hr : room.val = R) (hf : FourIs four T) (hw : words.val.length = 204) (hk : kept.val.length = 17 * (24 / w))
    (h0 : Added L n.val count.val (starts.val[·]!.val) (adds.val[·]!) d base (fun _ => 0) into.val left.val all.val) :
    hash.draws_into_loop0 I count into starts adds n room four left all words kept ⦃ r => ∃ left all,
      Added L n.val count.val (starts.val[·]!.val) (adds.val[·]!) d base (fun _ => count.val) r.val left all ⦄ := by
  unfold hash.draws_into_loop0
  generalize hK : 17 * (24 / w) = K at *
  have wK : w * K = 408 ∧ 0 < K := by rcases z.h3 with c | c <;> subst c hK <;> decide
  refine loop.spec_decr_nat (fun x => x.2.1.val) (fun x => ∃ a, x.2.1.val = R - a ∧ FourIs x.2.2.1 (fun l => (T l).past (w * a)) ∧
    x.2.2.2.2.2.1.val.length = 204 ∧ x.2.2.2.2.2.2.val.length = K ∧ Added L n.val count.val (starts.val[·]!.val) (adds.val[·]!) d base
      (fun l => if R ≤ a then count.val else min count.val ((T l).vals' m bits w a).length) x.1.val x.2.2.2.1.val x.2.2.2.2.1.val) _ _ _ ?_
    ⟨0, hr, by simpa using hf, hw, hk, h0.congr fun _ _ => by simp [Xof.vals', R0.ne']⟩
  rintro ⟨into, room, four, left, all, words, kept⟩ ⟨a, x1, x2, x3, x4, s⟩
  dsimp only at x1 x2 x3 x4 s
  unfold hash.draws_into_loop0.body
  dsimp only
  split
  · next pos =>
    have aR : a < R := by
      by_contra c
      have := s.all
      rw [sum_eq_zero fun l hl => by rw [if_pos (by omega), Nat.sub_self]] at this
      scalar_tac
    refine spec_bind (words_four_spec x2 words) ?_
    rintro ⟨four', words'⟩ ⟨y1, y2, y3⟩
    rw [x3] at y1 y2 y3
    refine spec_bind (round_lanes L z n count room starts adds d base _
      (fun l => if R ≤ a + K then count.val else min count.val ((T l).vals' m bits w (a + K)).length)
      words' (fun l => (T l).past (w * a)) _ hn hs ha hi y2 (fun j hj => (y3 j hj).trans (if_pos hj)) (fun l hl => ?_) into left all kept
      (x4.trans hK.symm) s) ?_
    · have e := vals_add (t := T l) (m := m) (bits := bits) (w := w) a (min K room.val)
      have p := vals_prefix (t := T l) (m := m) (bits := bits) (w := w) (show a + min K room.val ≤ R by omega)
      have le := congrArg List.length e
      rw [List.length_append] at le
      have last : decide (room ≤ kept.len) = true ↔ R ≤ a + K := by
        rw [decide_eq_true_iff, show room ≤ kept.len ↔ room.val ≤ kept.val.length by simp]; omega
      rw [hK, if_neg aR.not_ge]
      dsimp only
      by_cases c : R ≤ a + K
      · rw [if_pos c, if_pos (last.2 c)]
        refine ⟨rfl, fun j hj => ?_⟩
        rw [show a + min K room.val = R by omega] at e
        rw [hd l hl, e, List.getD_append_right _ _ _ _ (by omega)]
        congr 2; omega
      · rw [if_neg c, if_neg (mt last.1 c)]
        rw [show min K room.val = K by omega] at e p le ⊢
        refine ⟨by omega, fun j hj => ?_⟩
        rw [hd l hl, prefix_getD p (by omega), e, List.getD_append_right _ _ _ _ (by omega)]
        congr 2; omega
    rintro ⟨into', left', all', kept'⟩ ⟨u1, u2⟩
    have e : (core.num.Usize.saturating_sub room kept'.len).val = room.val - K := by
      rw [← x4, ← u1]
      exact (usize_mk_val _ (by have := room.hBounds; scalar_tac)).trans (by simp)
    simp only [Std.lift, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
    refine ⟨⟨a + K, by omega, fun l hl => (y1 l hl).trans ?_, y2, u1.trans x4, u2⟩, by omega⟩
    dsimp only
    rw [past_past, Nat.mul_add, wK.1]
  · next zero =>
    refine (spec_ok _).2 ⟨_, _, s.congr fun l hl => ?_⟩
    have := s.due hl
    have := s.le l hl
    have : all.val = 0 := by scalar_tac
    omega

omit X in
theorem words_for_spec (count : Usize) (h : 2 * count.val + 1024 ≤ Usize.max) :
    hash.words_for count ⦃ r => r.val = wordsFor count.val ⦄ := by
  have := Code.usize_big
  unfold hash.words_for wordsFor
  have s21 : (1#usize <<< 21#i32 : Result Usize) ⦃ i => i.val = 2 ^ 21 ⦄ := by
    step as ⟨i, hi⟩
    · rcases System.Platform.numBits_eq with e | e <;> simp [e]
    · rw [hi]; rcases System.Platform.numBits_eq with e | e <;> simp [Usize.size, Usize.numBits, e]
  have s22 : (1#usize <<< 22#i32 : Result Usize) ⦃ i => i.val = 2 ^ 22 ⦄ := by
    step as ⟨i, hi⟩
    · rcases System.Platform.numBits_eq with e | e <;> simp [e]
    · rw [hi]; rcases System.Platform.numBits_eq with e | e <;> simp [Usize.size, Usize.numBits, e]
  refine spec_bind s21 fun i hi => ?_
  refine spec_bind (Pₘ := fun x : Usize => x.val = max (2 * count.val) (2 ^ 22)) ?_ fun x hx => ?_
  · split
    · step as ⟨y, hy⟩; scalar_tac
    · exact spec_mono s22 fun y hy => by scalar_tac
  · have : x.val + 1024 ≤ Usize.max := by have : 2 ^ 22 + 1024 ≤ 2 ^ 32 - 1 := by decide
                                          omega
    step as ⟨y, hy⟩; omega
/-- draws_into on up to four unread streams, for each count: stream l adds or takes away its draws from starts l on. -/
theorem draws_into_xof (L : Laws I m) (hw : (m.log2 + 8) / 8 = 3 ∨ (m.log2 + 8) / 8 = 6)
    (streams : alloc.vec.Vec hash.Stream) (count : Usize) (into : Slice F) (starts : Slice Usize) (adds : Slice Bool)
    (t : ℕ → Xof) (hn : streams.val.length ≤ 4) (hc : 4 * count.val + 1024 ≤ Usize.max)
    (ho : ∀ l (hl : l < streams.val.length), Unread streams.val[l] (t l)) (hg : ∀ x ∈ into.val, L.good x)
    (hs : streams.val.length ≤ starts.val.length) (ha : streams.val.length ≤ adds.val.length)
    (hi : ∀ l < streams.val.length, starts.val[l]!.val + count.val ≤ into.val.length) :
    hash.draws_into I streams count into starts adds ⦃ r => r.val.length = into.val.length ∧ (∀ x ∈ r.val, L.good x) ∧
      ∀ i < into.val.length, (r.val.map L.val).getD i 0 = (into.val.map L.val).getD i 0 +
        addedAt streams.val.length (fun _ => count.val) (starts.val[·]!.val) (adds.val[·]!)
          (fun l k => ((t l).drawn' m count.val k : ZMod m)) i ⦄ := by
  have z : Sizes m (m.log2 + 1) ((m.log2 + 8) / 8) := ⟨rfl, rfl, hw⟩
  unfold Xof.drawn'
  generalize m.log2 + 1 = bits, (m.log2 + 8) / 8 = w at z
  let T (l : ℕ) : Xof := if l < streams.val.length then t l else X.shake256 []
  obtain ⟨W, eW, hW⟩ := spec_imp_exists (width_spec L z)
  obtain ⟨zero, e0, -⟩ := spec_imp_exists L.zero
  have := z.h3
  have W0 : W.val ≠ 0 := by omega
  have := Code.usize_big
  have : streams.val.length * count.val ≤ 4 * count.val := Nat.mul_le_mul_right _ hn
  unfold hash.draws_into hash.WORDS
  simp only [eW, e0, bind_tc_ok]
  refine spec_bind (words_for_spec count (by omega)) fun room hr => ?_
  have R0 : 0 < wordsFor count.val := Nat.succ_pos _
  generalize wordsFor count.val = R at hr R0
  refine spec_bind (four_of_spec streams t hn ho) fun four hf => ?_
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
  refine spec_mono (rounds_spec L z streams.len count starts adds (fun l k => (((t l).vals' m bits w R).getD k 0 : ℕ)) into.val T R R0
    (by simpa using hn) (by simpa using hs) (by simpa using ha) (by simpa using hi) (fun l hl k => ?_) into room four left all
    v.slice v1.slice hr hf (by change v.length = _; omega) ?_ ?_) fun r h => ?_
  · simp only [T, if_pos (show l < streams.val.length by simpa using hl)]
  · change v1.length = _
    rw [l1, h3, h1, hW]
    rcases z.h3 with c | c <;> subst c <;> rfl
  · refine ⟨fun _ _ => Nat.zero_le _, by simp [el], fun l hl => ?_, by simp [hall], rfl, hg, fun i _ => ?_⟩
    · rw [el, getElem!_pos _ _ (by simpa using hl)]; simp
    · rw [addedAt, sum_eq_zero fun l _ => if_neg (by omega), add_zero]
  · obtain ⟨_, _, h⟩ := h
    exact ⟨h.size, h.good, fun i hi => (h.val i hi).trans (by rw [Code.vec_len_val])⟩
omit X in
/-- For at most 2^21 values these are the draws of the game's stream. -/
theorem _root_.moulin_core.Xof.Reads'.drawn {t : Xof} {g : MoulinHelped.Stream} {count : ℕ} (h : t.Reads' g 0) (hw : (m.log2 + 8) / 8 ≤ 6)
    (hc : count ≤ 2 ^ 21) (k : ℕ) : t.drawn' m count k = g.draw m k := by
  have e : wordsFor count = 2 ^ 22 + 1024 := by unfold wordsFor; omega
  have b : 0 + (m.log2 + 8) / 8 * wordsFor count ≤ 2 ^ 25 := by
    have := Nat.mul_le_mul_right (wordsFor count) hw; omega
  rw [Xof.drawn', Xof.vals', h.kept rfl rfl b, draw_getD, Stream.kept_eq_in, ← e]
  exact List.getD_map (f := Prod.fst) (d := (0 : ℕ × ℕ)) ..
/-- draws_into adds the draws of the game's streams, for at most 2^21 values. -/
theorem draws_into_spec (L : Laws I m) (hw : (m.log2 + 8) / 8 = 3 ∨ (m.log2 + 8) / 8 = 6)
    (streams : alloc.vec.Vec hash.Stream) (count : Usize) (into : Slice F) (starts : Slice Usize) (adds : Slice Bool)
    (g : ℕ → MoulinHelped.Stream) (hn : streams.val.length ≤ 4) (hc : count.val ≤ 2 ^ 21)
    (ho : ∀ l (hl : l < streams.val.length), Opens streams.val[l] (g l)) (hg : ∀ x ∈ into.val, L.good x)
    (hs : streams.val.length ≤ starts.val.length) (ha : streams.val.length ≤ adds.val.length)
    (hi : ∀ l < streams.val.length, starts.val[l]!.val + count.val ≤ into.val.length) :
    hash.draws_into I streams count into starts adds ⦃ r => r.val.length = into.val.length ∧ (∀ x ∈ r.val, L.good x) ∧
      ∀ i < into.val.length, (r.val.map L.val).getD i 0 = (into.val.map L.val).getD i 0 +
        drawnAt m streams.val.length count.val g (starts.val[·]!.val) (adds.val[·]!) i ⦄ := by
  choose t ht using ho
  have := Code.usize_big
  refine spec_mono (draws_into_xof L hw streams count into starts adds (fun l => if h : l < streams.val.length then t l h else 0) hn
    (by omega) (fun l hl => by rw [dif_pos hl]; exact (ht l hl).1) hg hs ha hi) fun r h => ⟨h.1, h.2.1, fun i hi => ?_⟩
  rw [h.2.2 i hi, addedAt, drawnAt]
  refine congrArg _ (sum_congr rfl fun l hl => ?_)
  rw [dif_pos (mem_range.1 hl), (ht l (mem_range.1 hl)).2.drawn (by omega) hc]
end Refine.Helped
