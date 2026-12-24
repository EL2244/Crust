import Refine.AllLive.Proof.Steer.Table
/-! # steer.rs: the score of one offset -/
namespace AllLive.Tie.Steer
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Finset Common Rust all_live AllLive.Tie.SteerModel
open Rime (Phase phase turn co phases cells nearest times conj least shiftOf)
open Refine.Mldsa (Poly SignedPoly Red rq ri si centre1 norm1 intProduct AllUnder AllRed vq vi IsMatrix)

theorem closeness_spec (g reach : U8) : all_live.steer.closeness g reach ⦃ r => r.val = inside reach.val g.val ⦄ := by
  have hb : (core.num.U8.wrapping_sub 0#u8 g).val = (256 - g.val) % 256 := by
    rw [core.num.U8.wrapping_sub_val_eq]; simp [U8.size, U8.numBits]
  have : g.val < 256 := by scalar_tac
  unfold all_live.steer.closeness
  simp only [Std.lift, bind_tc_ok]
  split <;> rename_i c <;> simp only [bind_tc_ok, spec_ok, sat_sub8, hb, inside] <;> simp only [UScalar.lt_equiv, hb] at c <;> omega
theorem squares_spec (t : Array U8 256#usize) : all_live.steer.squares t ⦃ r => r.val = ∑ i ∈ range 256, (t.val[i]!).val ^ 2 ⦄ := by
  unfold all_live.steer.squares all_live.steer.squares_loop
  refine spec_bind (range_loop _ 256 (fun i (s : I32) => s.val = ((∑ k ∈ range i, (t.val[k]!).val ^ 2 : ℕ) : ℤ) ∧ s.val ≤ i * 65025)
    (fun s : I32 => s.val = ((∑ k ∈ range 256, (t.val[k]!).val ^ 2 : ℕ) : ℤ) ∧ s.val ≤ 256 * 65025) _ _ rfl (by simp) (by simp) ?_ ?_) ?_
  · rintro i it it' s hi e ⟨h1, h2⟩
    unfold all_live.steer.squares_loop.body
    dsimp only; rw [e]; simp only [bind_tc_ok]
    refine spec_bind (array_index t i hi) fun x hx => ?_
    have hx' : x.val < 256 := by scalar_tac
    refine spec_bind (UScalar.hcast_inBounds_spec .I16 x (by scalar_tac)) fun y hy => ?_
    refine spec_bind (IScalar.cast_inBounds_spec .I32 y (by scalar_tac)) fun z hz => ?_
    simp only [Std.lift, bind_tc_ok]
    have hq : (x.val : ℤ) * x.val ≤ 65025 := by nlinarith
    have hq0 : 0 ≤ (x.val : ℤ) * x.val := by positivity
    have e1 : (core.num.I32.wrapping_mul z z).val = x.val * x.val := by
      rw [core.num.I32.wrapping_mul_val_eq, hz, hy]; exact Int.bmod_eq_of_le (by simp; omega) (by simp; omega)
    have e2 : (core.num.I32.wrapping_add s (core.num.I32.wrapping_mul z z)).val = s.val + x.val * x.val := by
      rw [core.num.I32.wrapping_add_val_eq, e1]; exact Int.bmod_eq_of_le (by simp; omega) (by simp; omega)
    refine (spec_ok _).2 ⟨_, rfl, ?_, ?_⟩
    · rw [e2, h1, sum_range_succ, ← hx]; push_cast; ring
    · rw [e2]; push_cast; omega
  · rintro it s e h
    unfold all_live.steer.squares_loop.body
    dsimp only; rw [e]; simp only [bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
  · rintro s ⟨h1, h2⟩
    rw [spec_ok, IScalar.hcast_val_eq]
    generalize ∑ k ∈ range 256, (t.val[k]!).val ^ 2 = S at *
    simp only [h1, UScalarTy.numBits] at *; omega
/-- The 256 places of a row from place a on. -/
theorem turned_spec {T : Type} [Inhabited T] (column : Array T 768#usize) (a b : Usize) (n : ℕ) (ha : a.val + n ≤ 768)
    (hb : b.val = a.val + n) : core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeUsizeSlice T))
      column { start := a, «end» := b } ⦃ s => s.val.length = n ∧ ∀ i < n, s.val[i]! = column.val[a.val + i]! ⦄ :=
  spec_mono (Array.index_SliceIndexRangeUsizeSlice.step column _ (by scalar_tac) (by scalar_tac)) fun s h =>
    ⟨by have := h.2; scalar_tac, fun i hi => by rw [h.1]; exact slice_get _ _ _ _ (by dsimp only; omega) (by scalar_tac)⟩
theorem row_score_spec (base : Array U8 256#usize) (column : Array U8 768#usize) (a : Usize) (ha : a.val ≤ 512) (reach : U8) :
    all_live.steer.row_score base column a reach ⦃ r =>
      r.val = ∑ i ∈ range 256, inside reach.val (((base.val[i]!).val + (column.val[a.val + i]!).val) % 256) ^ 2 ⦄ := by
  unfold all_live.steer.row_score all_live.steer.row_score_loop
  step as ⟨b, hb⟩
  refine spec_bind (turned_spec column a b 256 (by omega) hb) fun s ⟨h1, h2⟩ => ?_
  refine spec_bind (fill_loop _ (fun i x => x.val = inside reach.val (((base.val[i]!).val + (column.val[a.val + i]!).val) % 256))
    _ _ _ (by simp) (by simp) ?_ ?_) fun t ht => spec_mono (squares_spec t) fun r hr =>
      hr.trans (sum_congr rfl fun i hi => by rw [ht.1 i (Nat.zero_le _) (by simpa using hi)])
  · intro i it it' o _ hi e _ _
    have hi' : i.val < 256 := hi
    unfold all_live.steer.row_score_loop.body; unfold nextOf at e
    dsimp only; rw [e]; simp only [bind_tc_ok]
    refine spec_bind (array_index base i hi) fun x hx => spec_bind (slice_index s i (by omega)) fun y hy => ?_
    simp only [Std.lift, bind_tc_ok]
    refine spec_bind (closeness_spec _ _) fun c hc => ?_
    refine spec_bind (Array.update_spec o i c (by simpa using hi)) fun o' ho => (spec_ok _).2 ⟨c, ?_, by rw [ho]⟩
    rw [hc, add8, hx, hy, h2 _ hi']
  · intro it it' o e
    unfold all_live.steer.row_score_loop.body; unfold nextOf at e
    dsimp only; rw [e]; simp only [bind_tc_ok]; exact (spec_ok _).2 rfl
/-- The byte that row l of the base and the column turned to place a give at place i. -/
def byteAt (base : List (Array U8 256#usize)) (column : List (Array U8 768#usize)) (first a l i : ℕ) : ℕ :=
  ((at2 base (first + l) i).val + (at2 column l (a + i)).val) % 256
def rowScore (base : List (Array U8 256#usize)) (column : List (Array U8 768#usize)) (first a r l : ℕ) : ℕ :=
  ∑ i ∈ range 256, inside r (byteAt base column first a l i) ^ 2
/-- The score of six rows of the base from row first on. -/
def wholeScore (base : List (Array U8 256#usize)) (column : List (Array U8 768#usize)) (first a r : ℕ) : ℕ :=
  ∑ l ∈ range 6, rowScore base column first a r l
theorem rowScore_le (base column f a l) {r : ℕ} (h : r < 256) : rowScore base column f a r l ≤ 2 ^ 24 :=
  (sum_le_card_nsmul _ _ (256 ^ 2) fun i _ => Nat.pow_le_pow_left (by unfold inside; omega) 2).trans (by simp)
theorem rows_le (base column f a n) {r : ℕ} (h : r < 256) : ∑ l ∈ range n, rowScore base column f a r l ≤ n * 2 ^ 24 :=
  (sum_le_card_nsmul _ _ _ fun l _ => rowScore_le base column f a l h).trans (by simp)
/-- The whole score, or a part of it that is at least best. -/
theorem shift_score_spec (base : Slice (Array U8 256#usize)) (column : Slice (Array U8 768#usize)) (hb : base.val.length = 6)
    (hc : column.val.length = 6) (a : Usize) (ha : a.val ≤ 512) (reach : U8) (best : U32) :
    all_live.steer.shift_score base column a reach best ⦃ r => r.val ≤ wholeScore base.val column.val 0 a.val reach.val ∧
      (r.val < best.val → r.val = wholeScore base.val column.val 0 a.val reach.val) ⦄ := by
  have hr : reach.val < 256 := by scalar_tac
  unfold all_live.steer.shift_score all_live.steer.shift_score_loop
  refine loop.spec_decr_nat (fun x => 6 - x.2.val)
    (fun x => x.2.val ≤ 6 ∧ x.1.val = ∑ l ∈ range x.2.val, rowScore base.val column.val 0 a.val reach.val l) _ _ _ ?_ (by simp)
  rintro ⟨s, l⟩ ⟨h1, h2⟩
  dsimp only at h1 h2 ⊢
  have hle : s.val ≤ wholeScore base.val column.val 0 a.val reach.val := h2 ▸ sum_le_sum_of_subset (range_subset_range.2 h1)
  unfold all_live.steer.shift_score_loop.body
  dsimp only
  split
  · rename_i c
    have c' : l.val < 6 := by scalar_tac
    split
    · refine spec_bind (slice_index base l (by omega)) fun x hx => spec_bind (slice_index column l (by omega)) fun y hy => ?_
      refine spec_bind (row_score_spec x y a ha reach) fun z hz => ?_
      have hz' : z.val = rowScore base.val column.val 0 a.val reach.val l.val := by
        rw [hz, hx, hy]; simp only [rowScore, byteAt, at2, Nat.zero_add]
      have b1 := rows_le base.val column.val 0 a.val l.val hr
      have b2 := rowScore_le base.val column.val 0 a.val l.val hr
      step as ⟨s1, hs⟩
      step as ⟨l1, hl⟩
      exact ⟨by omega, by rw [hl, sum_range_succ, hs, h2, hz'], by omega⟩
    · rename_i c2
      exact (spec_ok _).2 ⟨hle, fun h => absurd h (by scalar_tac)⟩
  · rename_i c
    have c' : l.val = 6 := by scalar_tac
    exact (spec_ok _).2 ⟨hle, fun _ => by rw [h2, c']; rfl⟩
theorem base_row_spec (w : Array U16 256#usize) (column : Array U16 768#usize) (a : Usize) (ha : a.val ≤ 512) :
    all_live.steer.base_row w column a ⦃ r => ∀ i < 256,
      (r.val[i]!).val = co (((w.val[i]!).val : ℕ) + ((column.val[a.val + i]!).val : ℕ)) ^^^ 128 ⦄ := by
  unfold all_live.steer.base_row all_live.steer.base_row_loop
  refine spec_mono (fill_loop _ (fun i (x : U8) => x.val = co (((w.val[i]!).val : ℕ) + ((column.val[a.val + i]!).val : ℕ)) ^^^ 128)
    _ _ _ (by simp) (by simp) ?_ ?_) fun r hr k hk => hr.1 k (Nat.zero_le _) hk
  · intro i it it' o _ hi e _ _
    have hi' : i.val < 256 := hi
    unfold all_live.steer.base_row_loop.body; unfold nextOf at e
    dsimp only; rw [e]; simp only [bind_tc_ok]
    refine spec_bind (array_index w i hi) fun x hx => ?_
    step as ⟨j, hj⟩
    refine spec_bind (array_index column j (by simp; omega)) fun y hy => ?_
    simp only [Std.lift, bind_tc_ok]
    refine spec_bind (co_spec _) fun c hc => ?_
    refine spec_bind (Array.update_spec o i _ (by simpa using hi)) fun o' ho => (spec_ok _).2 ⟨c ^^^ 128#u8, ?_, by rw [ho]⟩
    rw [UScalar.val_xor, hc, add16, show 65536 = 2 ^ 16 from rfl, ZMod.natCast_mod, Nat.cast_add, hx, hy, hj]; rfl
  · intro it it' o e
    unfold all_live.steer.base_row_loop.body; unfold nextOf at e
    dsimp only; rw [e]; simp only [bind_tc_ok]; exact (spec_ok _).2 rfl
theorem bases_spec (t : all_live.steer.Table) (ht : t.second.val.length = 6) (w : Slice (Array U16 256#usize)) (hw : w.val.length = 6) :
    all_live.steer.bases t w ⦃ r => r.val.length = 48 ∧ ∀ p < 48, ∀ i < 256, (at2 r.val p i).val =
      co (((at2 w.val (p % 6) i).val : ℕ) + ((at2 t.second.val (p % 6) (startAt (p / 6) + i)).val : ℕ)) ^^^ 128 ⦄ := by
  have hn : (Slice.len w).val = 6 := by simpa using hw
  unfold all_live.steer.bases all_live.steer.bases_loop
  dsimp only
  step as ⟨n, en⟩
  refine spec_bind (rows_spec _ (fun _ => rfl) _ _) fun o ho => ?_
  step as ⟨n', en'⟩
  refine spec_mono (fill_list (fun x : alloc.vec.Vec (Array U8 256#usize) => x.val) _ (fun p x => ∀ i < 256, (x.val[i]!).val =
      co (((at2 w.val (p % 6) i).val : ℕ) + ((at2 t.second.val (p % 6) (startAt (p / 6) + i)).val : ℕ)) ^^^ 128) _ _ _
    (Nat.zero_le _) (by omega) ?_ ?_) fun r hr => ⟨by have := hr.1; omega, fun p hp => hr.2.1 p (Nat.zero_le _) (by omega)⟩
  · intro p it it' s _ hp e hs _ _
    unfold all_live.steer.bases_loop.body; unfold nextOf at e
    dsimp only at hs ⊢; rw [e]; simp only [bind_tc_ok]
    step as ⟨l, el⟩
    rw [hn] at el
    refine spec_bind (slice_index w l (by omega)) fun x hx => ?_
    step as ⟨l', el'⟩
    rw [hn] at el'
    refine spec_bind (vec_index t.second l' (by omega)) fun y hy => ?_
    step as ⟨d, ed⟩
    rw [hn] at ed
    refine spec_bind (start_spec d (by omega)) fun a ha => ?_
    refine spec_bind (base_row_spec x y a (ha ▸ startAt_le (by omega))) fun z hz => spec_bind (vec_put' s p (by omega)) ?_
    rintro ⟨_, back⟩ ⟨-, hb⟩
    refine (spec_ok _).2 ⟨_, z, ?_, hb z, rfl⟩
    rw [hx, hy, ha, el, el', ed] at hz; exact hz
  · intro it it' s e
    unfold all_live.steer.bases_loop.body; unfold nextOf at e
    dsimp only; rw [e]; simp only [bind_tc_ok]; exact (spec_ok _).2 rfl
end AllLive.Tie.Steer
