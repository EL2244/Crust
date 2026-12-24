import Refine.SeedEngine.Proof.Pieces.Read
import Refine.SeedEngine.Proof.Keys
/-! # The claim on pieces.rs -/
noncomputable section
namespace Refine.SeedEngine.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Reader Pieces
open Common (Bytes)
open Refine.Mldsa (read)

namespace Pieces
theorem eq_long (a b : keys.Long) : keys.Long.Insts.CoreCmpPartialEqLong.eq a b ⦃ r => (r = true ↔ a = b) ⦄ := by
  cases a <;> cases b <;> simp [keys.Long.Insts.CoreCmpPartialEqLong.eq, read_discriminant, keys.Long.read_discriminant]
theorem opens_key {p k nm} (h : Opens p k nm) {a : ℕ} (ha : a < k.sets.val.length) :
    ∃ hl : a < p.streams.val.length, bytes p.streams.val[a].val = pieceKey k nm a := by
  have hl : a < p.streams.val.length := by have := congrArg List.length h.streams; simp at this; omega
  refine ⟨hl, ?_⟩
  have := List.getElem_of_eq h.streams (i := a) (by simpa using hl)
  simpa using this
/-- The cipher under the first 32 bytes of a key. -/
theorem cipher_of [X : Ext] {aes} (A : Aes X aes) {β : Type} (key : Array U8 64#usize) {f : ext.Cipher → Result β} {post : β → Prop}
    (h : ∀ c : ext.Cipher, counter aes (bytes c.key) = longTape aes .Aes (bytes key.val) → f c ⦃ post ⦄) :
    (do let s ← core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeToUsizeSlice U8)) key { «end» := 32#usize }
        let c ← ext.Cipher.new s
        f c) ⦃ post ⦄ := by
  step as ⟨s, h1, h2⟩
  step with cipher_new A s (by simpa using h2) as ⟨c, hc⟩
  exact h c (by rw [hc, h1, longTape]; simp [List.slice, bytes_take])
end Pieces

variable (W : Words64) [X : Ext] {aes} (A : Aes X aes) {k : keys.Keys} {nm : Bytes} {p : pieces.Pieces}
include W in
theorem pieces_new_on (this : k.seeds.val.length = k.sets.val.length) (ls : k.sets.val.length ≤ 2 ^ 22) (nm : Array U8 64#usize) :
    pieces.Pieces.new k nm ⦃ p => Opens p k (bytes nm.val) ⦄ := by
  unfold pieces.Pieces.new
  obtain ⟨s', e, rfl⟩ := spec_imp_exists (Slice.clone_spec (clone := core.clone.CloneU32.clone) (s := k.sets.slice) fun _ _ => rfl)
  rw [show alloc.vec.CloneVec.clone core.clone.CloneU32 k.sets = ok k.sets by simp [alloc.vec.CloneVec.clone, e], bind_tc_ok]
  step with long_keys_spec W k.seeds.deref k.sets.deref .Release k.«name» nm (by simp [this]) (by simp; omega) as ⟨v, hv⟩
  step as ⟨r, hr⟩
  refine ⟨rfl, rfl, hv.trans (List.ext_getElem (by simp [this]) fun i h1 h2 => ?_), hr⟩
  have hi : i < k.sets.val.length := by simpa using h2
  simp only [deref_val, List.getElem_zipWith, List.getElem_map, List.getElem_range, pieceKey]
  rw [getElem!_pos _ i (by simp [keyList]; omega), getElem!_pos _ i (by simpa using hi)]
  simp [keyList]
include W in
theorem pieces_new_spec (hk : Fit k) (nm : Array U8 64#usize) : pieces.Pieces.new k nm ⦃ p => Opens p k (bytes nm.val) ⦄ :=
  pieces_new_on W hk.seeds (by rw [← nats_length, hk.sets, sets_length _ _ _ hk.valid.2.2.1 hk.me]; exact hk.valid.2.2.2.1) nm
theorem pieces_sets_spec (h : Opens p k nm) : pieces.Pieces.impl.sets p ⦃ r => r.val = k.sets.val ⦄ := by
  simp [pieces.Pieces.impl.sets, h.sets]
include W in
theorem pieces_fix_spec (h : Opens p k nm) (runs : Slice (Usize × Usize)) (hs : Short (runsOf runs.val)) :
    pieces.Pieces.fix p runs ⦃ p' => Opens p' k nm ∧ Fixes p' (runsOf runs.val) ⦄ := by
  unfold pieces.Pieces.fix pieces.Pieces.fix_loop
  rw [alloc.vec.Vec.clear, bind_tc_ok]
  refine spec_bind (index_loop _ (fun i (v : alloc.vec.Vec (Array U8 16#usize)) => bs v.val = numbersOf ((runsOf runs.val).take i))
    (fun v => bs v.val = numbersOf (runsOf runs.val)) _ _ _ (by simp) (by simp [numbersOf]) ?_ ?_) fun v hv => ?_
  · intro i it it' x hi nx hx
    have hi : i.val < runs.val.length := by simpa using hi
    have lx : x.val.length = blocksIn ((runsOf runs.val).take i.val) := by rw [← numbersOf_length, ← hx, List.length_map]
    have le := blocksIn_sub (List.take_sublist (i.val + 1) (runsOf runs.val))
    rw [take_next _ _ hi, blocksIn_append, show blocksIn [(runs.val[i.val].1.val, runs.val[i.val].2.val)] = runs.val[i.val].2.val by simp [blocksIn]] at le
    have := hs.2
    simp only [pieces.Pieces.fix_loop.body, nx, bind_tc_ok]
    step as ⟨first, c0, e0⟩
    step as ⟨f1, count, e1⟩
    obtain rfl : first = runs.val[i.val].1 := by rw [← e0]
    obtain rfl : count = runs.val[i.val].2 := by rw [← e1]
    step with number_spec W x _ _ (short_at hs _ hi) (by omega) as ⟨y, hy⟩
    exact ⟨_, rfl, by rw [hy, hx, take_next _ _ hi]; simp [numbersOf]⟩
  · intro it it' x nx hx
    simp only [pieces.Pieces.fix_loop.body, nx, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp [runs_length])] at hx⟩
  refine spec_bind (wipe16 _) fun _ _ => spec_bind (zeros16 _) fun z hz => ?_
  obtain ⟨⟨s'⟩, e, rfl⟩ := spec_imp_exists (alloc.slice.Slice.to_vec_spec (BuiltinClone (Usize × Usize)) runs fun _ _ => rfl)
  rw [e, bind_tc_ok]
  exact (spec_ok _).2 ⟨⟨h.long, h.sets, h.streams, h.reader⟩, ⟨rfl, hs⟩, hv, by rw [← numbersOf_length, ← hv, List.length_map]; simpa using hz⟩
include W A
theorem pieces_read_spec (h : Opens p k nm) (a : Usize) (ha : a.val < k.sets.val.length) (runs : Slice (Usize × Usize))
    (out : alloc.vec.Vec U64) (hs : Short (runsOf runs.val)) (ho : 2 * blocksIn (runsOf runs.val) ≤ out.val.length) :
    pieces.Pieces.read p a runs out ⦃ p' r => Opens p' k nm ∧ nats r.val =
      wordsOf (runBytes (pieceTape aes k nm a.val) (runsOf runs.val)) ++ (nats out.val).drop (2 * blocksIn (runsOf runs.val)) ⦄ := by
  obtain ⟨hl, hk⟩ := opens_key h ha
  have last : ∀ {v}, Done (wordsAt (pieceTape aes k nm a.val) runs.val) runs.val.length (nats out.val) (fun _ => True) v →
      v = wordsOf (runBytes (pieceTape aes k nm a.val) (runsOf runs.val)) ++ (nats out.val).drop (2 * blocksIn (runsOf runs.val)) := fun d => by
    rw [d.all (by rw [pre_room, nats_length]; exact ho), pre_room, pre_all]
  unfold pieces.Pieces.read
  simp only [core.mem.take, alloc.vec.Vec.Insts.CoreDefaultDefault.default, bind_tc_ok]
  step with eq_long as ⟨b, hb⟩
  split
  · step with read_keccak W A runs hs out.val ho p.streams p.reader a out h.reader hl rfl as ⟨r, x, g1, g2⟩
    rw [hk] at g2
    exact ⟨⟨h.long, h.sets, h.streams, g1⟩, last g2⟩
  · have form : k.terms.long = .Aes := by
      rw [← h.long]; cases e : p.long <;> simp_all
    step as ⟨key, ek⟩
    refine cipher_of A key fun c hc => ?_
    rw [ek, hk, ← form, ← pieceTape] at hc
    step with long_runs_spec W A runs hs out.val ho p c out rfl as ⟨p1, w, e1, g1, g2⟩
    step with short_runs_spec W A runs hs out.val ho p1 c w g1 g2 as ⟨p2, w', e2, g3⟩
    rw [hc] at g3
    refine ⟨?_, last g3⟩
    rw [e2, e1]
    exact ⟨h.long, h.sets, h.streams, h.reader⟩
theorem fill_keccak (streams : alloc.vec.Vec (Array U8 64#usize)) (r : long.Reader) (runs : alloc.vec.Vec (Usize × Usize)) (a : Usize)
    (v : alloc.vec.Vec (Array U8 16#usize)) {form} (hr : Reads r form) (ha : a.val < streams.val.length) (hs : Short (runsOf runs.val))
    (hv : v.val.length = blocksIn (runsOf runs.val)) :
    pieces.Pieces.fill_loop ⟨0#usize, runs.len⟩ streams r runs a v 0#usize ⦃ r' x => Reads r' form ∧
      bs x.val = (runsOf runs.val).flatMap (blocksOf (longTape aes form (bytes streams.val[a.val].val))) ⦄ := by
  generalize et : longTape aes form (bytes streams.val[a.val].val) = t
  have M := usize_max W
  have := hs.2
  have size := fun R => (flat_size (blocksOf t) 1 (by simp [blocksOf]) R).trans (one_mul _)
  unfold pieces.Pieces.fill_loop
  refine index_loop _ (fun k (z : long.Reader × alloc.vec.Vec (Array U8 16#usize) × Usize) => Reads z.1 form ∧
    z.2.2.val = blocksIn ((runsOf runs.val).take k) ∧ z.2.1.val.length = v.val.length ∧
    bs z.2.1.val = (bs v.val).setSlice! 0 (((runsOf runs.val).take k).flatMap (blocksOf t))) _ _ _ _ (by simp)
    ⟨hr, rfl, rfl, by simp [put_nil]⟩ ?_ ?_
  · rintro i it it' ⟨r, x, f⟩ hi nx ⟨h1, h2, lx, h3⟩
    dsimp only at h1 h2 h3 lx
    have hi : i.val < runs.val.length := by simpa using hi
    have le := blocksIn_sub (List.take_sublist (i.val + 1) (runsOf runs.val))
    have nxt : blocksIn ((runsOf runs.val).take (i.val + 1)) = f.val + runs.val[i.val].2.val := by
      rw [take_next _ _ hi, blocksIn_append, h2]; simp [blocksIn]
    simp only [pieces.Pieces.fill_loop.body, nx, bind_tc_ok]
    step as ⟨first, count, e0⟩
    obtain rfl : first = runs.val[i.val].1 := by rw [← e0]
    obtain rfl : count = runs.val[i.val].2 := by rw [← e0]
    step as ⟨key, hk⟩
    step with pour_spec W A h1 key _ _ (⟨x, f⟩ : pieces.Blocks) (short_at hs _ hi) (I := fun k s => s.from = f ∧
      bs s.out.val = (bs x.val).setSlice! f.val (blocksOf t (runs.val[i.val].1.val, k)))
      ⟨rfl, by simp [blocksOf, put_nil]⟩ _ (by rw [hk, et]; exact blocks_keep W t x.val f _ _ (by omega)) as ⟨r1, w, g1, g2, g3⟩
    rw [g2]
    step as ⟨j, hj⟩
    have lr : (blocksOf t (runs.val[i.val].1.val, runs.val[i.val].2.val)).length = runs.val[i.val].2.val := by simp [blocksOf]
    refine ⟨_, rfl, g1, by dsimp only; omega, ?_, ?_⟩
    · have := congrArg List.length g3
      rwa [put_length _ _ _ (by rw [lr, List.length_map]; omega), List.length_map, List.length_map, lx] at this
    · dsimp only
      rw [g3, h3, take_next _ _ hi, List.flatMap_append, List.flatMap_singleton, ← put_next _ _ _ _ (by rw [size, lr, List.length_map]; omega),
        size, zero_add, h2]
  · rintro it it' ⟨r, x, f⟩ nx ⟨h1, -, -, h3⟩
    simp only [pieces.Pieces.fill_loop.body, nx, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, h1, ?_⟩
    dsimp only at h3 ⊢
    rw [h3, List.take_of_length_le (by simp [runs_length]), put_eq _ _ _ (by rw [size, List.length_map]; omega),
      List.drop_eq_nil_of_le (by rw [size, List.length_map]; omega)]
    simp
omit A in
theorem filled_of {runs t} (hf : Fixes p runs) (h : bs p.blocks.val = runs.flatMap (blocksOf t)) :
    pieces.Pieces.filled p ⦃ b => bytes b.val = runBytes t runs ⦄ := by
  have M := usize_max W
  have := hf.listed.2.2
  have := hf.blocks
  have ln : p.numbers.val.length = blocksIn runs := by rw [← numbersOf_length, numbersOf, ← hf.numbers, List.length_map]
  unfold pieces.Pieces.filled
  step as ⟨s, h1, h2⟩
  have es : s.val = p.blocks.val := by rw [h1]; simp [List.slice, ln, ← this]
  exact spec_mono (flat16 s (by rw [es]; omega)) fun b hb => by rw [hb, bytes_flat, es, h, blocks_flat]
theorem pieces_fill_spec (h : Opens p k nm) (a : Usize) (ha : a.val < k.sets.val.length) {runs} (hf : Fixes p runs) :
    pieces.Pieces.fill p a ⦃ p' => Opens p' k nm ∧ Fixes p' runs ∧
      pieces.Pieces.filled p' ⦃ b => bytes b.val = runBytes (pieceTape aes k nm a.val) runs ⦄ ⦄ := by
  obtain ⟨hl, hk⟩ := opens_key h ha
  have lb := hf.blocks
  have ln : p.numbers.val.length = blocksIn runs := by rw [← numbersOf_length, numbersOf, ← hf.numbers, List.length_map]
  have last : ∀ (r : long.Reader) (v : alloc.vec.Vec (Array U8 16#usize)), Reads r k.terms.long →
      bs v.val = runs.flatMap (blocksOf (pieceTape aes k nm a.val)) → Opens { p with reader := r, blocks := v } k nm ∧
      Fixes { p with reader := r, blocks := v } runs ∧ pieces.Pieces.filled { p with reader := r, blocks := v } ⦃ b =>
        bytes b.val = runBytes (pieceTape aes k nm a.val) runs ⦄ := fun r v hr hv =>
    have F : Fixes { p with reader := r, blocks := v } runs := ⟨hf.listed, hf.numbers, by
      have := congrArg List.length hv
      rwa [List.length_map, (flat_size _ 1 (by simp [blocksOf]) _).trans (one_mul _)] at this⟩
    ⟨⟨h.long, h.sets, h.streams, hr⟩, F, filled_of W F hv⟩
  unfold pieces.Pieces.fill
  step with eq_long as ⟨b, hb⟩
  split
  · have form : k.terms.long = .Aes := by rw [← h.long]; simp_all
    step as ⟨key, ek⟩
    refine cipher_of A key fun c hc => ?_
    rw [ek, hk, ← form, ← pieceTape] at hc
    step as ⟨s, back, h1, h2, h3⟩
    step with encrypted A c p.numbers.deref s (R := runs) (by rw [deref_val]; exact hf.numbers) (by rw [deref_val]; simpa using h2.symm) as ⟨e, he⟩
    have le : e.val.length = p.blocks.val.length := by
      have := congrArg List.length he
      rwa [List.length_map, (flat_size _ 1 (by simp [blocksOf]) _).trans (one_mul _), ← lb] at this
    refine last p.reader (back e) h.reader ?_
    rw [h3, put_eq _ _ _ (by omega), List.drop_eq_nil_of_le (by omega), ← hc, ← he]; simp
  · simp only [core.mem.take, alloc.vec.Vec.Insts.CoreDefaultDefault.default, bind_tc_ok]
    obtain ⟨rfl, hs⟩ := hf.listed
    step with fill_keccak W A p.streams p.reader p.runs a p.blocks h.reader hl hs lb as ⟨r, v, g1, g2⟩
    rw [hk] at g2
    exact last r v g1 g2
omit W
theorem pieces_spare_spec (h : Opens p k nm) (a : Usize) (ha : a.val < k.sets.val.length) (s : Usize) :
    pieces.Pieces.spare p a s ⦃ x => x.val = spare aes k.terms.long (pieceKey k nm a.val) false s.val ⦄ := by
  obtain ⟨hl, hk⟩ := opens_key h ha
  unfold pieces.Pieces.spare
  step as ⟨key, ek⟩
  exact spec_mono (spare_spec A _ key s false) fun x hx => by rw [hx, ek, hk, h.long]
theorem pieces_spare_under_spec (h : Opens p k nm) (a : Usize) (ha : a.val < k.sets.val.length) (s : Usize) (bound : U64) :
    pieces.Pieces.spare_under p a s bound ⦃ x => x.val = spareUnder aes k.terms.long (pieceKey k nm a.val) s.val bound.val ⦄ := by
  obtain ⟨hl, hk⟩ := opens_key h ha
  unfold pieces.Pieces.spare_under
  step as ⟨key, ek⟩
  exact spec_mono (spare_under_spec A _ key s bound) fun x hx => by rw [hx, ek, hk, h.long, spareUnder]
omit A X

theorem handsPieces_holds : HandsPieces := fun W _ _ A _ hk => ⟨pieces_new_spec W hk, fun _ _ h => ⟨pieces_sets_spec h, pieces_fix_spec W h,
  fun a ha => ⟨pieces_read_spec W A h a ha, fun _ hf => pieces_fill_spec W A h a ha hf,
    fun s => ⟨pieces_spare_spec A h a ha s, pieces_spare_under_spec A h a ha s⟩⟩⟩⟩

end Refine.SeedEngine.Proof
