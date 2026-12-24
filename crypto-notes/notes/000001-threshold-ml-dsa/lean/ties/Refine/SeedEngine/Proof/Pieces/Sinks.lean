import Refine.SeedEngine.Proof.Pieces.Lists
/-! # The two sinks of pieces.rs -/
noncomputable section
namespace Refine.SeedEngine.Proof.Pieces
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Reader
open Common (Bytes)
open Refine.Mldsa (read)

theorem put_map {α β : Type} (f : α → β) (l s : List α) (i : ℕ) : (l.setSlice! i s).map f = (l.map f).setSlice! i (s.map f) := by
  simp [List.setSlice!, List.map_take, List.map_drop]
theorem word_val (b : Slice U8) (i : Usize) (h : 8 * i.val + 8 ≤ b.val.length) :
    lanes.word b i ⦃ r => r.val = number (((bytes b.val).drop (8 * i.val)).take 8) ⦄ := by
  refine spec_mono (word_bv b i h) fun x ex => ?_
  have := number_lt (((bytes b.val).drop (8 * i.val)).take 8)
  rw [List.length_take, Nat.min_eq_left (by simp; omega)] at this
  rw [show x.val = x.bv.toNat from rfl, ex, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
theorem words_loop (b : Slice U8) (s : Slice U64) (n : Usize) (h : s.val.length = b.val.length / 8) (hn : n.val = s.val.length) :
    pieces.Words.Insts.Seed_engineExtSink.take_loop ⟨0#usize, n⟩ b s ⦃ r => nats r.val = wordsOf (bytes b.val) ⦄ := by
  unfold pieces.Words.Insts.Seed_engineExtSink.take_loop
  refine index_loop _ (fun k (x : Slice U64) => x.val.length = s.val.length ∧ (nats x.val).take k = (wordsOf (bytes b.val)).take k) _ _ _ _
    (by simp) (by simp) ?_ ?_
  · rintro i it it' x hi e ⟨h1, h2⟩
    simp only [pieces.Words.Insts.Seed_engineExtSink.take_loop.body, e, bind_tc_ok]
    step with word_val b i (by omega) as ⟨y, hy⟩
    step as ⟨z, hz⟩
    refine ⟨_, rfl, by simp [hz, h1], ?_⟩
    rw [List.take_succ_eq_append_getElem (by simp [hz]; omega), List.take_succ_eq_append_getElem (by simp; omega), ← h2]
    simp [hz, nats, wordsOf, hy, List.take_set_of_le]
  · rintro it it' x e ⟨h1, h2⟩
    simp only [pieces.Words.Insts.Seed_engineExtSink.take_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rwa [List.take_of_length_le (by simp; omega), List.take_of_length_le (by simp; omega)] at h2
theorem words_take (s : pieces.Words) (a : Usize) (b : Slice U8) (h : s.from.val + 2 * a.val + b.val.length / 8 ≤ s.out.val.length) :
    pieces.Words.Insts.Seed_engineExtSink.take s a b ⦃ r => r.from = s.from ∧
      nats r.out.val = (nats s.out.val).setSlice! (s.from.val + 2 * a.val) (wordsOf (bytes b.val)) ⦄ := by
  unfold pieces.Words.Insts.Seed_engineExtSink.take
  have := s.out.property
  step as ⟨i, hi⟩
  step as ⟨j, hj⟩
  step as ⟨x, back, h1, h2, h3⟩
  step as ⟨n, hn⟩
  have hn : n.val = b.val.length / 8 := by simpa using hn
  have lx : n.val ≤ x.length := by rw [h2]; show _ ≤ s.out.val.length - _; omega
  step as ⟨y, back1, h4, h5, h6⟩
  step with words_loop b y y.len (hn ▸ h5) (by simp) as ⟨z, hz⟩
  have lz : z.val.length = b.val.length / 8 := by simpa using congrArg List.length hz
  rw [h3, h6, h1, put_twice _ _ _ (by omega), ← hz, hj, hi, nats, put_map]; rfl
theorem flat16 (s : Slice (Array U8 16#usize)) (h : 16 * s.val.length ≤ Usize.max) :
    core.slice.SliceArray.as_flattened s ⦃ r => r.val = s.val.flatMap (·.val) ⦄ := by
  unfold core.slice.SliceArray.as_flattened
  rw [dif_pos (by rw [flat_length]; exact h)]
  simp
theorem flat16_mut (s : Slice (Array U8 16#usize)) (h : 16 * s.val.length ≤ Usize.max) : core.slice.SliceArray.as_flattened_mut s ⦃ r back =>
    r.val.length = 16 * s.val.length ∧ ∀ y, y.val.length = 16 * s.val.length →
      (back y).val.length = s.val.length ∧ (back y).val.flatMap (·.val) = y.val ⦄ := by
  unfold core.slice.SliceArray.as_flattened_mut
  step with flat16 s h as ⟨f, hf⟩
  refine ⟨by rw [hf, flat_length], fun y hy => ⟨by simp, ?_⟩⟩
  have e : ∀ n, ((List.range n).map fun i => (y.val.drop (16 * i)).take 16).flatten = y.val.take (16 * n) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [List.range_succ, List.map_append, List.flatten_append, ih, Nat.mul_succ, List.take_add]; simp
  refine Eq.trans ?_ ((e s.val.length).trans (List.take_of_length_le hy.le))
  rw [List.flatMap_def]
  refine congrArg List.flatten (List.ext_getElem (by simp) fun i hi _ => ?_)
  have hi' : i < s.val.length := by simpa using hi
  simp only [Slice.from_val, List.getElem_map, List.getElem_mapIdx, List.getElem_range]
  rw [dif_pos (by simp; omega)]
  simp
theorem blocks_take (W : Words64) (s : pieces.Blocks) (a : Usize) (b : Slice U8) {t f m} (hb : bytes b.val = read t (16 * f) (16 * m))
    (h : s.from.val + a.val + m ≤ s.out.val.length) :
    pieces.Blocks.Insts.Seed_engineExtSink.take s a b ⦃ r => r.from = s.from ∧
      bs r.out.val = (bs s.out.val).setSlice! (s.from.val + a.val) (blocksOf t (f, m)) ⦄ := by
  unfold pieces.Blocks.Insts.Seed_engineExtSink.take
  have := s.out.property
  have := b.property
  have lb : b.val.length = 16 * m := by simpa [read_length] using congrArg List.length hb
  step as ⟨j, hj⟩
  step as ⟨x, back, h1, h2, h3⟩
  step as ⟨n, hn⟩
  have hn : n.val = m := by rw [hn]; simp [lb]
  have lx : n.val ≤ x.length := by rw [h2]; show _ ≤ s.out.val.length - _; omega
  step as ⟨y, back1, h4, h5, h6⟩
  have ly : y.val.length = m := hn ▸ h5
  step with flat16_mut y (by omega) as ⟨u, back2, h7, h8⟩
  step as ⟨z, hz⟩
  obtain ⟨l1, l2⟩ := h8 z (by rw [hz]; omega)
  rw [h3, h6, h1, put_twice _ _ _ (by omega), bs, put_map, hj]
  exact congrArg _ (bs_of_flat (l1.trans ly) (by rw [l2, hz, hb]))
/-- The sinks keep the runs that are poured into them. -/
theorem words_keep (t : Tape) (out : List U64) (a : Usize) (first count : ℕ) (h : a.val + 2 * count ≤ out.length) :
    Keeps pieces.Words.Insts.Seed_engineExtSink t first count fun k s => s.from = a ∧
      nats s.out.val = (nats out).setSlice! a.val (wordsOf (read t (16 * first) (16 * k))) := by
  rintro s place b m - hm ⟨rfl, h2⟩ hb
  have lb : b.val.length = 16 * m := by simpa [read_length] using congrArg List.length hb
  have l : (wordsOf (read t (16 * first) (16 * place.val))).length = 2 * place.val := by rw [wordsOf_length, read_length]; omega
  have ls : s.out.val.length = out.length := by
    have := congrArg List.length h2
    rwa [put_length _ _ _ (by rw [l, nats_length]; omega), nats_length, nats_length] at this
  refine spec_mono (words_take s place b (by omega)) fun r ⟨e1, e2⟩ => ⟨e1, ?_⟩
  rw [e2, h2, ← l, put_next _ _ _ _ (by rw [l, wordsOf_length, bytes_length, nats_length]; omega), hb, Nat.mul_add 16 place.val, read_add,
    wordsOf_append _ _ (by rw [read_length]; omega), Nat.mul_add]
theorem blocks_keep (W : Words64) (t : Tape) (out : List (Array U8 16#usize)) (a : Usize) (first count : ℕ) (h : a.val + count ≤ out.length) :
    Keeps pieces.Blocks.Insts.Seed_engineExtSink t first count fun k s => s.from = a ∧
      bs s.out.val = (bs out).setSlice! a.val (blocksOf t (first, k)) := by
  rintro s place b m - hm ⟨rfl, h2⟩ hb
  have l : ∀ f c, (blocksOf t (f, c)).length = c := by simp [blocksOf]
  have ls : s.out.val.length = out.length := by
    have := congrArg List.length h2
    rwa [put_length _ _ _ (by rw [l, List.length_map]; omega), List.length_map, List.length_map] at this
  refine spec_mono (blocks_take W s place b hb (by omega)) fun r ⟨e1, e2⟩ => ⟨e1, ?_⟩
  rw [e2, h2, blocksOf_add, ← put_next _ _ _ _ (by rw [l, l, List.length_map]; omega), l]

end Refine.SeedEngine.Proof.Pieces
