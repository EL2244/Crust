import Refine.SeedEngine.Proof.Pieces.Sinks
/-! # The call read -/
noncomputable section
namespace Refine.SeedEngine.Proof.Pieces
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Reader
open Common (Bytes)
open Refine.Mldsa (read)

/-- The numbers of the blocks of some runs. -/
def numbersOf (R : List (ℕ × ℕ)) : List Bytes := R.flatMap fun r => (List.range' r.1 r.2).map (le 16)
theorem numbersOf_length (R : List (ℕ × ℕ)) : (numbersOf R).length = blocksIn R := by
  exact (flat_size (fun r => (List.range' r.1 r.2).map (le 16)) 1 (by simp) R).trans (one_mul _)
theorem number_spec (W : Words64) (v : alloc.vec.Vec (Array U8 16#usize)) (first count : Usize) (h : first.val + count.val < 2 ^ 56)
    (hv : v.val.length + count.val < 2 ^ 56) :
    pieces.number v first count ⦃ r => bs r.val = bs v.val ++ (List.range' first.val count.val).map (le 16) ⦄ := by
  have M := usize_max W
  unfold pieces.number
  step as ⟨e, he⟩
  unfold pieces.number_loop
  refine index_loop _ (fun k (x : alloc.vec.Vec (Array U8 16#usize)) => first.val ≤ k ∧
    bs x.val = bs v.val ++ (List.range' first.val (k - first.val)).map (le 16)) _ _ _ _ (by omega) (by simp) ?_ ?_
  · rintro i it it' x hi nx ⟨h1, h2⟩
    have lx : x.val.length = v.val.length + (i.val - first.val) := by simpa using congrArg List.length h2
    simp only [pieces.number_loop.body, nx, bind_tc_ok]
    step as ⟨c, hc⟩
    step as ⟨a, ha⟩
    step as ⟨y, hy⟩
    refine ⟨_, rfl, by omega, ?_⟩
    have ec : c.val = i.val := by rw [hc]; scalar_tac
    rw [hy, bs, List.map_append, ← bs, h2, show i.val + 1 - first.val = i.val - first.val + 1 by omega, List.range'_concat, List.map_append,
      List.append_assoc]
    congr 2
    rw [List.map_singleton, List.map_singleton, ha, toLE_bytes 16 c.bv, show c.bv.toNat = c.val from rfl, ec]
    congr 2; omega
  · rintro it it' x nx ⟨-, h2⟩
    simp only [pieces.number_loop.body, nx, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [h2, he, Nat.add_sub_cancel_left]⟩
theorem runs_get (runs : List (Usize × Usize)) (i : ℕ) (h : i < runs.length) : (runsOf runs)[i]! = (runs[i].1.val, runs[i].2.val) := by
  rw [getElem!_pos _ _ (by simpa [runsOf] using h)]; simp [runsOf]
theorem runs_length (runs : List (Usize × Usize)) : (runsOf runs).length = runs.length := by simp [runsOf]
theorem short_at {runs : List (Usize × Usize)} (h : Short (runsOf runs)) (i : ℕ) (hi : i < runs.length) :
    runs[i].1.val + runs[i].2.val < 2 ^ 56 := h.1 (_, _) (List.mem_map.2 ⟨_, List.getElem_mem hi, rfl⟩)
theorem take_next (runs : List (Usize × Usize)) (i : ℕ) (h : i < runs.length) :
    (runsOf runs).take (i + 1) = (runsOf runs).take i ++ [(runs[i].1.val, runs[i].2.val)] := by
  rw [List.take_succ_eq_append_getElem (by simpa [runsOf] using h)]; simp [runsOf]
theorem encrypted [X : Ext] {aes} (A : Aes X aes) (c : ext.Cipher) (input out : Slice (Array U8 16#usize)) {R} (h : bs input.val = numbersOf R)
    (hl : input.val.length = out.val.length) :
    ext.Cipher.encrypt c input out ⦃ r => bs r.val = R.flatMap (blocksOf (counter aes (bytes c.key))) ⦄ := by
  refine spec_mono (A.encrypt c input out hl) fun r hr => ?_
  rw [bs, hr, show input.val.map (fun b => List.ofFn (aes (bytes c.key) (bytes b.val))) =
    (bs input.val).map fun b => List.ofFn (aes (bytes c.key) b) by simp, h, numbersOf, List.map_flatMap]
  exact List.flatMap_congr fun r _ => by simp [blocksOf, counter_block]
theorem wipe16 (v : alloc.vec.Vec (Array U8 16#usize)) : alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize 16#usize
    (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v ⦃ _ => True ⦄ :=
  spec_bind (each_ends _ wipe_bytes _) fun _ _ => by simp
theorem zeros16 (n : Usize) : alloc.vec.from_elem (core.clone.CloneArray 16#usize core.clone.CloneU8) (Array.repeat 16#usize 0#u8) n
    ⦃ v => v.val.length = n.val ⦄ := by
  refine spec_mono (alloc.vec.from_elem_spec _ _ _ ?_) fun v hv => by simp_all
  obtain ⟨s', e, h⟩ := spec_imp_exists (core.array.CloneArray.clone_spec core.clone.CloneU8 (Array.repeat 16#usize 0#u8) fun _ _ => rfl)
  exact h ▸ e

section
variable (t : Tape) (runs : List (Usize × Usize))
/-- The words of run number i. -/
def wordsAt (i : ℕ) : List ℕ := wordsOf (read t (16 * (runsOf runs)[i]!.1) (16 * (runsOf runs)[i]!.2))
theorem pre_words {k : ℕ} (hk : k ≤ runs.length) : (pre (wordsAt t runs) k).length = 2 * blocksIn ((runsOf runs).take k) := by
  have := pre_eq (runsOf runs) (fun r => wordsOf (read t (16 * r.1) (16 * r.2))) k (by rwa [runs_length])
  rw [show wordsAt t runs = fun i => (fun r : ℕ × ℕ => wordsOf (read t (16 * r.1) (16 * r.2))) (runsOf runs)[i]! from rfl, this]
  exact flat_size _ 2 (fun r => by rw [wordsOf_length, read_length]; omega) _
theorem pre_all : pre (wordsAt t runs) runs.length = wordsOf (runBytes t (runsOf runs)) := by
  have := pre_eq (runsOf runs) (fun r => wordsOf (read t (16 * r.1) (16 * r.2))) _ (runs_length runs).ge
  rw [show wordsAt t runs = fun i => (fun r : ℕ × ℕ => wordsOf (read t (16 * r.1) (16 * r.2))) (runsOf runs)[i]! from rfl, this,
    List.take_of_length_le (runs_length runs).le, wordsOf_runs]
theorem pre_room : (pre (wordsAt t runs) runs.length).length = 2 * blocksIn (runsOf runs) := by
  rw [pre_words t runs le_rfl, List.take_of_length_le (runs_length runs).le]
theorem wordsAt_eq {i : ℕ} (h : i < runs.length) : wordsAt t runs i = wordsOf (read t (16 * runs[i].1.val) (16 * runs[i].2.val)) := by
  rw [wordsAt, runs_get runs i h]
theorem pre_next {i : ℕ} (h : i < runs.length) :
    (pre (wordsAt t runs) (i + 1)).length = (pre (wordsAt t runs) i).length + 2 * runs[i].2.val := by
  rw [pre_succ, List.length_append, wordsAt_eq t runs h, wordsOf_length, read_length]; omega
/-- The short runs among the first k. -/
def few (k : ℕ) : List (ℕ × ℕ) := ((runsOf runs).take k).filter (·.2 < 32)
theorem few_next {i : ℕ} (h : i < runs.length) :
    few runs (i + 1) = few runs i ++ if runs[i].2.val < 32 then [(runs[i].1.val, runs[i].2.val)] else [] := by
  rw [few, take_next runs i h, List.filter_append, few]
  split <;> simp [*]
theorem few_le (k : ℕ) : blocksIn (few runs k) ≤ blocksIn (runsOf runs) := blocksIn_sub (List.filter_sublist.trans (List.take_sublist ..))
theorem few_prefix {k : ℕ} (hk : k ≤ runs.length) : ∃ T, few runs runs.length = few runs k ++ T :=
  ⟨((runsOf runs).drop k).filter (·.2 < 32), by
    rw [few, few, ← List.filter_append, List.take_append_drop, List.take_of_length_le (runs_length runs).le]⟩
end

variable (W : Words64) [X : Ext] {aes} (A : Aes X aes) (runs : Slice (Usize × Usize)) (hs : Short (runsOf runs.val))
  (out : List U64) (ho : 2 * blocksIn (runsOf runs.val) ≤ out.length)
include W A hs ho
theorem read_keccak (streams : alloc.vec.Vec (Array U8 64#usize)) (r : long.Reader) (a : Usize) (v : alloc.vec.Vec U64) {form}
    (hr : Reads r form) (ha : a.val < streams.val.length) (hv : v.val = out) :
    pieces.Pieces.read_loop ⟨0#usize, runs.len⟩ streams r a runs v 0#usize ⦃ r' x => Reads r' form ∧
      Done (wordsAt (longTape aes form (bytes streams.val[a.val].val)) runs.val) runs.val.length (nats out) (fun _ => True) (nats x.val) ⦄ := by
  generalize et : longTape aes form (bytes streams.val[a.val].val) = t
  have M := usize_max W
  have room := pre_room t runs.val
  have := hs.2
  unfold pieces.Pieces.read_loop
  refine index_loop _ (fun k (z : long.Reader × alloc.vec.Vec U64 × Usize) => Reads z.1 form ∧ z.2.2.val = (pre (wordsAt t runs.val) k).length ∧
    Done (wordsAt t runs.val) runs.val.length (nats out) (· < k) (nats z.2.1.val)) _ _ _ _ (by simp)
    ⟨hr, rfl, hv ▸ Done.start.mono fun _ _ h => absurd h (by simp)⟩ ?_ ?_
  · rintro i it it' ⟨r, x, f⟩ hi nx ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3
    have hi : i.val < runs.val.length := by simpa using hi
    have nxt := pre_next t runs.val hi
    have le := pre_le (wordsAt t runs.val) (show i.val + 1 ≤ runs.val.length from hi)
    have lx : x.val.length = out.length := by simpa using h3.1
    simp only [pieces.Pieces.read_loop.body, nx, bind_tc_ok]
    step as ⟨key, hk⟩
    step as ⟨first, c0, e0⟩
    step as ⟨f1, count, e1⟩
    obtain rfl : first = runs.val[i.val].1 := by rw [← e0]
    obtain rfl : count = runs.val[i.val].2 := by rw [← e1]
    step with pour_spec W A h1 key _ _ (⟨x, f⟩ : pieces.Words) (short_at hs _ hi) (I := fun k s => s.from = f ∧
      nats s.out.val = (nats x.val).setSlice! f.val (wordsOf (read t (16 * runs.val[i.val].1.val) (16 * k))))
      ⟨rfl, by simp [wordsOf, put_nil, read_length]⟩ _ (by rw [hk, et]; exact words_keep t x.val f _ _ (by omega)) as ⟨r1, w, g1, g2, g3⟩
    step as ⟨f2, count, e2⟩
    obtain rfl : count = runs.val[i.val].2 := by rw [← e2]
    step as ⟨j, hj⟩
    rw [g2]
    step as ⟨j', hj'⟩
    refine ⟨_, rfl, g1, by dsimp only; omega, ?_⟩
    dsimp only
    rw [g3, h2, ← wordsAt_eq t runs.val hi]
    exact (h3.put hi (by rw [nats_length]; omega)).mono fun _ _ _ => by omega
  · rintro it it' ⟨r, x, f⟩ nx ⟨h1, -, h3⟩
    simp only [pieces.Pieces.read_loop.body, nx, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h1, h3.mono fun _ h _ => by simpa using h⟩
theorem long_runs_spec (p : pieces.Pieces) (c : ext.Cipher) (v : alloc.vec.Vec U64) (hv : v.val = out) :
    pieces.Pieces.long_runs p c runs ⟨v, 0#usize⟩ ⦃ p' w => p' = { p with numbers := p'.numbers } ∧
      bs p'.numbers.val = numbersOf (few runs.val runs.val.length) ∧ Done (wordsAt (counter aes (bytes c.key)) runs.val) runs.val.length (nats out)
        (fun i => ¬ (runsOf runs.val)[i]!.2 < 32) (nats w.out.val) ⦄ := by
  generalize et : counter aes (bytes c.key) = t
  have M := usize_max W
  have room := pre_room t runs.val
  have := hs.2
  have s32 : pieces.SHORT.val = 32 := by simp [pieces.SHORT]
  unfold pieces.Pieces.long_runs pieces.Pieces.long_runs_loop
  rw [alloc.vec.Vec.clear, bind_tc_ok]
  refine spec_bind (index_loop _ (fun k (z : alloc.vec.Vec (Array U8 16#usize) × pieces.Words) => bs z.1.val = numbersOf (few runs.val k) ∧
    z.2.from.val = (pre (wordsAt t runs.val) k).length ∧
    Done (wordsAt t runs.val) runs.val.length (nats out) (fun i => i < k ∧ ¬ (runsOf runs.val)[i]!.2 < 32) (nats z.2.out.val))
    (fun z => bs z.1.val = numbersOf (few runs.val runs.val.length) ∧
      Done (wordsAt t runs.val) runs.val.length (nats out) (fun i => ¬ (runsOf runs.val)[i]!.2 < 32) (nats z.2.out.val)) _ _ _ (by simp)
    ⟨by simp [few, numbersOf], rfl, by rw [hv]; exact Done.start.mono fun _ _ h => absurd h.1 (by simp)⟩ ?_ ?_) ?_
  · rintro i it it' ⟨n, x, f⟩ hi nx ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3
    have hi : i.val < runs.val.length := by simpa using hi
    have nxt := pre_next t runs.val hi
    have le := pre_le (wordsAt t runs.val) (show i.val + 1 ≤ runs.val.length from hi)
    have lx : x.val.length = out.length := by simpa using h3.1
    have sh := short_at hs _ hi
    simp only [pieces.Pieces.long_runs_loop.body, nx, bind_tc_ok]
    step as ⟨first, c0, e0⟩
    step as ⟨f1, count, e1⟩
    obtain rfl : first = runs.val[i.val].1 := by rw [← e0]
    obtain rfl : count = runs.val[i.val].2 := by rw [← e1]
    apply spec_bind (Pₘ := fun z : alloc.vec.Vec (Array U8 16#usize) × pieces.Words => bs z.1.val = numbersOf (few runs.val (i.val + 1)) ∧
      z.2.from = f ∧ Done (wordsAt t runs.val) runs.val.length (nats out) (fun j => j < i.val + 1 ∧ ¬ (runsOf runs.val)[j]!.2 < 32) (nats z.2.out.val))
    · split <;> rename_i big
      · have big : ¬ runs.val[i.val].2.val < 32 := by scalar_tac
        step as ⟨u, hu⟩
        have hu : u.val = runs.val[i.val].1.val := by rw [hu, UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by show _ < 2 ^ 64; omega)
        step with cipher_pour W A c u runs.val[i.val].2 (⟨x, f⟩ : pieces.Words) (by omega) (I := fun k s => s.from = f ∧
          nats s.out.val = (nats x.val).setSlice! f.val (wordsOf (read t (16 * runs.val[i.val].1.val) (16 * k))))
          ⟨rfl, by simp [wordsOf, put_nil, read_length]⟩ _ (by rw [et, hu]; exact words_keep t x.val f _ _ (by omega)) as ⟨w, g2, g3⟩
        refine ⟨by rw [few_next _ hi, if_neg big, List.append_nil, h1], g2, ?_⟩
        rw [g3, h2, ← wordsAt_eq t runs.val hi]
        exact (h3.put hi (by rw [nats_length]; omega)).mono fun j _ h => by
          by_cases e : j = i.val
          · exact .inr e
          · exact .inl ⟨by omega, h.2⟩
      · have small : runs.val[i.val].2.val < 32 := by scalar_tac
        have ln : n.val.length = blocksIn (few runs.val i.val) := by rw [← numbersOf_length, ← h1, List.length_map]
        have := few_le runs.val i.val
        step with number_spec W n _ _ sh (by omega) as ⟨n', hn⟩
        refine ⟨by rw [hn, h1, few_next _ hi, if_pos small]; simp [numbersOf], h3.mono fun j _ h => ⟨?_, h.2⟩⟩
        by_contra e
        obtain rfl : j = i.val := by omega
        exact h.2 (by rw [runs_get _ _ hi]; exact small)
    rintro ⟨n', x', f'⟩ ⟨g1, rfl, g3⟩
    step as ⟨j, hj⟩
    step as ⟨j', hj'⟩
    exact ⟨_, rfl, g1, by dsimp only at *; omega, g3⟩
  · rintro it it' ⟨n, x⟩ nx ⟨h1, -, h3⟩
    simp only [pieces.Pieces.long_runs_loop.body, nx, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using h1, h3.mono fun _ h g => ⟨by simpa using h, g⟩⟩
  · rintro ⟨n, x⟩ ⟨h1, h2⟩
    exact (spec_ok _).2 ⟨rfl, h1, h2⟩
omit A in
theorem short_loop {t : Tape} (b : alloc.vec.Vec (Array U8 16#usize)) (v : alloc.vec.Vec U64) {rest}
    (hb : bs b.val = (few runs.val runs.val.length).flatMap (blocksOf t) ++ rest)
    (hv : Done (wordsAt t runs.val) runs.val.length (nats out) (fun i => ¬ (runsOf runs.val)[i]!.2 < 32) (nats v.val)) :
    pieces.Pieces.short_runs_loop ⟨0#usize, runs.len⟩ b runs v 0#usize 0#usize ⦃ x _ =>
      Done (wordsAt t runs.val) runs.val.length (nats out) (fun _ => True) (nats x.val) ⦄ := by
  have M := usize_max W
  have room := pre_room t runs.val
  have := hs.2
  have s32 : pieces.SHORT.val = 32 := by simp [pieces.SHORT]
  have size := fun R => (flat_size (blocksOf t) 1 (by simp [blocksOf]) R).trans (one_mul _)
  unfold pieces.Pieces.short_runs_loop
  refine index_loop _ (fun k (z : alloc.vec.Vec U64 × Usize × Usize) => z.2.1.val = (pre (wordsAt t runs.val) k).length ∧
    z.2.2.val = blocksIn (few runs.val k) ∧
    Done (wordsAt t runs.val) runs.val.length (nats out) (fun i => i < k ∨ ¬ (runsOf runs.val)[i]!.2 < 32) (nats z.1.val)) _ _ _ _ (by simp)
    ⟨rfl, rfl, hv.mono fun _ _ h => h.resolve_left (by simp)⟩ ?_ ?_
  · rintro i it it' ⟨x, f, g⟩ hi nx ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3
    have hi : i.val < runs.val.length := by simpa using hi
    have nxt := pre_next t runs.val hi
    have le := pre_le (wordsAt t runs.val) (show i.val + 1 ≤ runs.val.length from hi)
    have lx : x.val.length = out.length := by simpa using h3.1
    simp only [pieces.Pieces.short_runs_loop.body, nx, bind_tc_ok]
    step as ⟨f1, count, e1⟩
    obtain rfl : count = runs.val[i.val].2 := by rw [← e1]
    apply spec_bind (Pₘ := fun z : pieces.Words × Usize => z.1.from = f ∧ z.2.val = blocksIn (few runs.val (i.val + 1)) ∧
      Done (wordsAt t runs.val) runs.val.length (nats out) (fun j => j < i.val + 1 ∨ ¬ (runsOf runs.val)[j]!.2 < 32) (nats z.1.out.val))
    · split <;> rename_i c
      · have small : runs.val[i.val].2.val < 32 := by scalar_tac
        obtain ⟨T, eT⟩ := few_prefix runs.val (show i.val + 1 ≤ runs.val.length from hi)
        have nf := few_next runs.val hi
        rw [if_pos small] at nf
        have bf : blocksIn (few runs.val (i.val + 1)) = g.val + runs.val[i.val].2.val := by rw [nf, blocksIn_append, h2]; simp [blocksIn]
        have := few_le runs.val (i.val + 1)
        rw [eT, nf, List.flatMap_append, List.flatMap_append, List.flatMap_singleton, List.append_assoc, List.append_assoc] at hb
        have lb : g.val + runs.val[i.val].2.val ≤ b.val.length := by
          have := congrArg List.length hb
          rw [List.length_map, List.length_append, size, List.length_append] at this
          simp only [blocksOf, List.length_map, List.length_range'] at this
          omega
        step as ⟨j, hj⟩
        step as ⟨s, hs1, hs2⟩
        have ls : s.val.length = runs.val[i.val].2.val := by have : s.val.length = j.val - g.val := hs2; omega
        step with flat16 s (by omega) as ⟨u, hu⟩
        have eu : bytes u.val = read t (16 * runs.val[i.val].1.val) (16 * runs.val[i.val].2.val) := by
          rw [hu, bytes_flat, ← blocksOf_flat, hs1, List.slice, bs, List.map_take, List.map_drop, ← bs, hb, List.drop_left' (by rw [size, h2]),
            List.take_left' (by simp [blocksOf]; omega)]
        have lu : u.val.length = 16 * runs.val[i.val].2.val := by simpa [read_length] using congrArg List.length eu
        step with words_take ⟨x, f⟩ 0#usize u (by dsimp only; simp only [show (0#usize).val = 0 from rfl]; omega) as ⟨w, g1, g2⟩
        step as ⟨j', hj'⟩
        refine ⟨g1, by omega, ?_⟩
        rw [g2, eu, ← wordsAt_eq t runs.val hi, mul_zero, add_zero, h1]
        exact (h3.put hi (by rw [nats_length]; omega)).mono fun j _ h => by
          by_cases e : j = i.val
          · exact .inr e
          · exact .inl (h.imp_left fun _ => by omega)
      · have big : ¬ runs.val[i.val].2.val < 32 := by scalar_tac
        refine (spec_ok _).2 ⟨rfl, by rw [few_next _ hi, if_neg big, List.append_nil, h2], h3.mono fun j _ h => ?_⟩
        by_cases e : j = i.val
        · exact .inr (by rw [e, runs_get _ _ hi]; exact big)
        · exact h.imp_left fun _ => by omega
    rintro ⟨⟨x', f'⟩, g'⟩ ⟨rfl, g2, g3⟩
    step as ⟨j, hj⟩
    step as ⟨j', hj'⟩
    exact ⟨_, rfl, by dsimp only at *; omega, g2, g3⟩
  · rintro it it' ⟨x, f, g⟩ nx ⟨-, -, h3⟩
    simp only [pieces.Pieces.short_runs_loop.body, nx, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h3.mono fun _ h _ => .inl (by simpa using h)⟩
theorem short_runs_spec (p : pieces.Pieces) (c : ext.Cipher) (w : pieces.Words) (hn : bs p.numbers.val = numbersOf (few runs.val runs.val.length))
    (hv : Done (wordsAt (counter aes (bytes c.key)) runs.val) runs.val.length (nats out) (fun i => ¬ (runsOf runs.val)[i]!.2 < 32) (nats w.out.val)) :
    pieces.Pieces.short_runs p c runs w ⦃ p' w' => p' = { p with blocks := p'.blocks } ∧
      Done (wordsAt (counter aes (bytes c.key)) runs.val) runs.val.length (nats out) (fun _ => True) (nats w'.out.val) ⦄ := by
  have M := usize_max W
  have := hs.2
  have := few_le runs.val runs.val.length
  have ln : p.numbers.val.length = blocksIn (few runs.val runs.val.length) := by rw [← numbersOf_length, ← hn, List.length_map]
  unfold pieces.Pieces.short_runs
  apply spec_bind (Pₘ := fun v : alloc.vec.Vec (Array U8 16#usize) => p.numbers.val.length ≤ v.val.length)
  · split
    · refine spec_bind (wipe16 _) fun _ _ => ?_
      step as ⟨i, hi⟩
      exact spec_mono (zeros16 i) fun v hv => by simp at hi; omega
    · exact (spec_ok _).2 (by scalar_tac)
  intro v lv
  step as ⟨s, back, h1, h2, h3⟩
  step with encrypted A c p.numbers.deref s (by rw [deref_val, hn]) (by rw [deref_val]; simpa using h2.symm) as ⟨e, he⟩
  have le : e.val.length = p.numbers.val.length := by
    have := congrArg List.length he
    rwa [List.length_map, (flat_size _ 1 (by simp [blocksOf]) _).trans (one_mul _), ← ln] at this
  step with short_loop W runs hs out ho (back e) w.out (rest := bs (v.val.drop e.val.length))
    (by rw [h3, put_eq _ _ _ (by omega), ← he]; simp) hv as ⟨x, _, hx⟩
  exact hx

end Refine.SeedEngine.Proof.Pieces
