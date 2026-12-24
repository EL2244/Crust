import Refine.SeedEngineFirm.Proof.Account.Shape
/-! # The parts of a message, masks and digests -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Proof.Account
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Proof hiding cell
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Prove (Book overTwo IsPile ArePiles PileOn Each IsBook)
open Refine.SeedEngine.Batch.Proof.Relay (branch_ok branch_err passed_on)
open Sheet (add_bytes byte_cast four_bytes rings_val lend)
open Refine.Mldsa (Gives)
variable {v : firm.account.shape.Shape} {s : Shape}

theorem most_spec (W : Words64) : firm.account.MOST ⦃ m => m.val = 2 ^ 18 ⦄ ∧ firm.account.MOST_BYTES ⦃ m => m.val = 2 ^ 18 ⦄ := by
  have : (1#usize <<< 18#i32 : Result Usize) ⦃ m => m.val = 2 ^ 18 ⦄ := spec_mono (Usize.ShiftLeft_IScalar_spec _ _ (by simp) (by
    rw [show System.Platform.numBits = 64 from W]; simp)) fun m hm => by
      rw [hm.1]; simp [Usize.size, Usize.numBits, show System.Platform.numBits = 64 from W]
  unfold firm.account.MOST firm.account.MOST_BYTES
  exact ⟨this, this⟩
theorem of_spec (W : Words64) (B : Prove.Books) {b y} (hb : IsBook b y) (o : y.Ok) (small : entries y < 2 ^ 30) :
    firm.account.shape.Shape.of b ⦃ r => Matches IsShape r (orElse .Order (shapeOf y)) ⦄ := by
  have := umax W
  obtain ⟨c1, c2, -⟩ := (B W).2 b y hb o
  have six : y.sizes.length = 6 := rfl
  have three {i : ℕ} (hi : i < 6) : (y.sizes[i]!)[0]! < 2 ^ 30 ∧ (y.sizes[i]!)[1]! < 2 ^ 30 := by
    simp only [entries, Book.sizes, List.flatten_cons, List.flatten_nil, List.sum_append, List.sum_cons, List.sum_nil] at small
    interval_cases i <;> simp only [Book.sizes, List.getElem!_cons_zero, List.getElem!_cons_succ] <;> omega
  unfold firm.account.shape.Shape.of
  refine spec_bind c1 fun z hz => spec_bind c2 fun bl hbl => ?_
  have at' (i : Usize) (hi : i.val < 6) (k : Usize) (hk : k.val < 3) {β} {f : Usize → Result β} {post}
      (hf : ∀ x : Usize, x.val = (y.sizes[i.val]!)[k.val]! → f x ⦃ post ⦄) :
      (do let a ← Array.index_usize z i; let x ← Array.index_usize a k; f x) ⦃ post ⦄ :=
    spec_bind (Array.index_usize_spec _ i (by simpa using hi)) fun a ea => spec_bind (Array.index_usize_spec _ k (by simpa using hk)) fun x ex =>
      hf x (by simp [ex, ea, ← hz, nats, hi, hk])
  refine spec_bind (Pₘ := fun x => nats x.1.val = y.shorts :: y.sizes.map (·[2]!) ∧ nats x.2.1.val = ((List.range 6).filter fun i =>
    0 < (y.sizes[i]!)[0]!) ∧ x.2.2.val = (y.sizes.map fun s => s[0]! + s[1]!).sum) ?_ ?_
  · unfold firm.account.shape.counted firm.account.shape.counted_loop
    refine index_loop _ (fun k (x : Array Usize 7#usize × alloc.vec.Vec Usize × Usize) => (nats x.1.val).take (1 + k) =
      y.shorts :: (y.sizes.take k).map (·[2]!) ∧ nats x.2.1.val = ((List.range k).filter fun i => 0 < (y.sizes[i]!)[0]!) ∧
      x.2.2.val = ((y.sizes.take k).map fun s => s[0]! + s[1]!).sum ∧ x.2.2.val ≤ k * 2 ^ 31) _ _ _ _ (by simp)
      (by simp [nats, Array.repeat, hb.shorts.1]) ?_ ?_
    · rintro i it it' ⟨a, r, n⟩ hi c ⟨h1, h2, h3, h4⟩
      rw [count_val] at hi
      have := three hi
      have lr : r.val.length ≤ i.val := by simpa using (congrArg List.length h2).le.trans (List.length_filter_le ..)
      dsimp only at h1 h2 h3 h4
      simp only [firm.account.shape.counted_loop.body, c, bind_tc_ok]
      refine at' i hi _ (by simp) fun x0 e0 => at' i hi _ (by simp) fun x1 e1 => at' i hi _ (by simp) fun x2 e2 => ?_
      replace e0 : x0.val = (y.sizes[i.val]!)[0]! := e0
      replace e1 : x1.val = (y.sizes[i.val]!)[1]! := e1
      replace e2 : x2.val = (y.sizes[i.val]!)[2]! := e2
      step as ⟨j, hj⟩
      step as ⟨a', ha⟩
      refine spec_bind (Pₘ := fun u : alloc.vec.Vec Usize => nats u.val = (List.range (i.val + 1)).filter fun i => 0 < (y.sizes[i]!)[0]!) ?_ fun u hu => ?_
      · rw [List.range_succ, List.filter_append, ← h2, List.filter_singleton, ← e0]
        split
        · exact spec_mono (alloc.vec.Vec.push_spec r i (by omega)) fun u hu => by rw [hu, decide_eq_true (by scalar_tac)]; simp [nats]
        · exact (spec_ok _).2 (by rw [decide_eq_false (by scalar_tac)]; simp)
      step as ⟨p, hp⟩
      step as ⟨q, hq⟩
      refine ⟨_, rfl, ?_, hu, ?_, by dsimp only; omega⟩ <;> rw [List.take_succ_eq_append_getElem (six ▸ hi), List.map_append, ← get_eq, List.map_singleton]
      · rw [← List.cons_append, ← h1, ← e2, ← Nat.add_assoc, List.take_succ_eq_append_getElem (by simp; omega)]
        simp [ha, nats, hj, List.take_set_of_le]
      · rw [List.sum_append, List.sum_singleton]; dsimp only; omega
    · rintro it it' ⟨a, r, n⟩ c ⟨h1, h2, h3, -⟩
      simp only [firm.account.shape.counted_loop.body, c, bind_tc_ok]
      rw [count_val] at h1 h2 h3
      rw [List.take_of_length_le six.le] at h1 h3
      exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp)] at h1, h2, h3⟩
  rintro ⟨a, r, n⟩ ⟨h1, h2, h3⟩
  refine spec_bind (Pₘ := fun x => x.val = (y.blocks.map List.length).foldr max 0) ?_ fun d hd => ?_
  · unfold firm.account.shape.deepest firm.account.shape.deepest_loop
    refine spec_mono (fold_loop _ (·.val) (fun a i => max a y.blocks[i]!.length) (fun _ _ => True) _ _ _ (by simp) trivial ?_ ?_) fun x hx => ?_
    · intro i it it' x _ hi c _
      rw [count_val] at hi
      simp only [firm.account.shape.deepest_loop.body, c, bind_tc_ok]
      step as ⟨u, hu⟩
      step as ⟨w, hw⟩
      exact ⟨_, rfl, by simp [hw, hu, ← hbl, hi]⟩
    · intro it it' x c
      simp [firm.account.shape.deepest_loop.body, c]
    · obtain ⟨a, b, c, d, e, f, k⟩ : ∃ a b c d e f, y.blocks = [a, b, c, d, e, f] := ⟨_, _, _, _, _, _, rfl⟩
      rw [hx.1, count_val, k]
      simp [List.range']
  dsimp only at h1 h2 h3
  simp only [uncurry_apply_pair, shapeOf, ← h2, ← h3]
  step as ⟨e, he⟩
  split
  · rw [if_neg fun c => c.1 (by rw [List.isEmpty_iff.1 (he.symm.trans ‹e = true›)]; rfl)]; exact (spec_ok _).2 rfl
  refine spec_bind (Pₘ := fun m => m.val = 2 ^ 18) (most_spec W).1 fun m hm => ?_
  split
  · rw [if_neg (by scalar_tac)]; exact (spec_ok _).2 rfl
  rw [if_pos ⟨fun c => ‹¬ e = true› (by rw [he, List.isEmpty_iff]; simpa [nats] using c), by scalar_tac⟩]
  refine (spec_ok _).2 ⟨h1, hbl, hd, rfl, ?_, fun b hb => ?_, _, h2⟩
  · simp only [entries, Book.sizes, List.flatten_cons, List.flatten_nil, List.sum_append, List.sum_cons, List.sum_nil] at small
    simp only [Book.sizes, List.map_cons, List.map_nil, List.getElem!_cons_zero, List.getElem!_cons_succ, List.sum_cons, List.sum_nil]; omega
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
    rw [← get_eq, blocks_at y hi]
    split_ifs
    · simp
    · exact ⟨Full.least_length _ _ ▸ Full.depth_le_of (three hi).2 0, Full.least_small _ _⟩
theorem shape_blocks {y : Book} (h : shapeOf y = some s) : s.blocks = y.blocks ∧ s.inputs = y.shorts :: y.sizes.map (·[2]!) := by
  unfold shapeOf at h
  dsimp only at h
  split_ifs at h
  cases h
  exact ⟨rfl, rfl⟩

/-! ## Bytes -/
theorem part_sum {c : List ℕ} (h : c.length = 7) : partBytes c = ((List.range 7).map fun i => ringBytes inputRings[i]! (c)[i]!).sum := by
  match c, h with
  | [_, _, _, _, _, _, _], _ => rfl
theorem part_le {c : List ℕ} (h : c.length = 7) (hc : ∀ x ∈ c, x < 2 ^ 30) : partBytes c < 2 ^ 44 := by
  rw [part_sum h]
  refine (List.sum_le_card_nsmul _ (1312 * 2 ^ 30) fun x hx => ?_).trans_lt (by simp)
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
  have hi := List.mem_range.1 hi
  have := hc _ (get_mem (h ▸ hi))
  have := ringBytes_le (input_ok hi) (c)[i]!
  omega
theorem seven {β : Type} {f : Usize → Result β} {post} (hf : ∀ n : Usize, n.val = 7 → f n ⦃ post ⦄) :
    (do let i ← 1#usize + check.prove.COUNT; f i) ⦃ post ⦄ :=
  spec_bind (Usize.add_spec (by have := usize_big; simp [count_val]; omega)) fun n e => hf n (by simp [e, count_val])
theorem count_at (c : Array Usize 7#usize) (i : Usize) (hi : i.val < 7) : Array.index_usize c i ⦃ x => x.val = (nats c.val)[i.val]! ⦄ :=
  spec_mono (Array.index_usize_spec _ i (by simpa using hi)) fun b e => by simp [e, nats, hi]
theorem bytes_spec (W : Words64) (c : Array Usize 7#usize) (hc : ∀ x ∈ nats c.val, x < 2 ^ 30) :
    firm.account.shape.bytes c ⦃ r => r.val = partBytes (nats c.val) ⦄ := by
  have := umax W
  have := part_le (by simp) hc
  unfold firm.account.shape.bytes firm.account.shape.bytes_loop
  refine seven fun n hn => spec_mono (sum_loop _ (fun i => ringBytes inputRings[i]! (nats c.val)[i]!) n _ ?_ ?_) fun r hr => by
    rw [hr, hn, part_sum (by simp)]; simp
  · intro i it it' x hi e le
    rw [hn] at hi le
    rw [← part_sum (by simp)] at le
    simp only [firm.account.shape.bytes_loop.body, e, bind_tc_ok]
    refine inputs_at i hi (spec_bind (count_at c i hi) fun a ha => spec_bind (ringBytes_spec W _ a (input_ok hi) ?_) fun b hb => ?_)
    · have := hc _ (get_mem (l := nats c.val) (i := i.val) (by simpa using hi)); omega
    · exact spec_bind (Usize.add_spec (by rw [hb, ha]; rw [show (0#usize).val = 0 from rfl] at le; omega)) fun u hu => (spec_ok _).2 ⟨_, rfl, by rw [hu, hb, ha]⟩
  · intro it it' x e
    simp [firm.account.shape.bytes_loop.body, e]
theorem parts_le (h : IsShape v s) : (s.parts.map partBytes).sum < 2 ^ 50 := by
  have := h.deep
  refine (List.sum_le_card_nsmul _ (2 ^ 44) fun x hx => ?_).trans_lt (by simp [(parts_small h).1]; omega)
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx
  exact (part_le ((parts_small h).2 c hc).1 ((parts_small h).2 c hc).2).le
theorem all_bytes_spec (W : Words64) (h : IsShape v s) (parts : Slice (Array Usize 7#usize)) (e : parts.val.map (nats ·.val) = s.parts) (first : Usize)
    (hf : first.val < 2 ^ 50) : firm.account.shape.all_bytes parts first ⦃ r => r.val = first.val + (s.parts.map partBytes).sum ⦄ := by
  have := umax W
  have := parts_le h
  have l : parts.len.val = s.parts.length := by simp [← e]
  have q := range_get s.parts partBytes le_rfl
  rw [List.take_length, ← l] at q
  unfold firm.account.shape.all_bytes firm.account.shape.all_bytes_loop
  refine spec_mono (sum_loop _ (fun i => partBytes s.parts[i]!) _ _ ?_ ?_) fun r hr => by rw [hr, q]
  · intro i it it' x hi c le
    rw [q] at le
    simp only [firm.account.shape.all_bytes_loop.body, c, bind_tc_ok]
    step as ⟨a, ha⟩
    have ea : nats a.val = s.parts[i.val]! := by rw [get_eq (l ▸ hi)]; simp [← e, ha]
    refine spec_bind (bytes_spec W a (ea ▸ ((parts_small h).2 _ (get_mem (l ▸ hi))).2)) fun b hb => ?_
    exact spec_bind (Usize.add_spec (by rw [hb, ea]; omega)) fun u hu => (spec_ok _).2 ⟨_, rfl, by rw [hu, hb, ea]⟩
  · intro it it' x c
    simp [firm.account.shape.all_bytes_loop.body, c]

/-- The vectors d hold v, in the first rings and counts of l. -/
def Read (l : List (Ring × ℕ)) (d : List store.Data) (v : List Vec) : Prop :=
  d.length = v.length ∧ ∀ i < v.length, IsVec 2 1 l[i]!.1 l[i]!.2 d[i]! v[i]! ∧ v[i]!.There
/-- The first k vectors are read, up to byte a. -/
def Reading (l : List (Ring × ℕ)) (b : Bytes) (k a : ℕ) (d : List store.Data) : Prop :=
  ∃ v, v.length = k ∧ Read l d v ∧ vectorsIn l b = (vectorsIn (l.drop k) (b.drop a)).map (v ++ ·)
theorem Reading.start (l : List (Ring × ℕ)) (b : Bytes) : Reading l b 0 0 [] := ⟨[], rfl, ⟨rfl, nofun⟩, by simp⟩
theorem Reading.done {l b a d} (h : Reading l b l.length a d) : ∃ v, vectorsIn l b = some v ∧ v.length = l.length ∧ Read l d v := by
  obtain ⟨v, h1, h2, h3⟩ := h
  exact ⟨v, by simpa [vectorsIn] using h3, h1, h2⟩
/-- One more vector, from the next bytes. -/
theorem Reading.next (W : Words64) {l b k a d} (h : Reading l b k a d) (hk : k < l.length) {ring} (count : Usize) (e : l[k] = (ring, count.val))
    (ok : RingOk ring) (hc : count.val < 2 ^ 48) (x : Slice U8) (hx : bytes x.val = (b.drop a).take (ringBytes ring count.val)) :
    store.Data.decode ring count x ⦃ r => match r with
      | .Ok u => Reading l b (k + 1) (a + ringBytes ring count.val) (d ++ [u])
      | .Err c => c = .Malformed ∧ vectorsIn l b = none ⦄ := by
  obtain ⟨v, rfl, ⟨h1, h2⟩, h3⟩ := h
  rw [List.drop_eq_getElem_cons hk, e, vectorsIn, ← hx] at h3
  refine spec_mono (decode_spec W 2 ring count x ok hc) fun r hr => ?_
  rcases c : decode ring count.val (bytes x.val) with _ | y <;> rw [c] at hr h3 <;> rcases r with u | u
  · cases hr
  · exact ⟨hr, h3⟩
  · refine ⟨v ++ [y], by simp, ⟨by simp [h1], fun i hi => ?_⟩, by rw [h3, List.drop_drop]; simp [Function.comp_def]⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 (by simpa using hi) with c' | rfl
    · simpa [List.getElem?_append_left, c', h1 ▸ c'] using h2 i c'
    · rw [get_eq hk, e]
      have e1 : (d ++ [u])[v.length]! = u := by rw [← h1]; simp
      have e2 : (v ++ [y])[v.length]! = y := by simp
      rw [e1, e2]
      exact ⟨hr, (has_of_decode ok c).there⟩
  · cases hr
theorem range_bytes (b : Slice U8) (a n : Usize) (h : a.val + n.val ≤ b.val.length) {β} {f : Slice U8 → Result β} {post}
    (hf : ∀ x : Slice U8, bytes x.val = ((bytes b.val).drop a.val).take n.val → x.val.length = n.val → f x ⦃ post ⦄) : (do
      let i ← a + n
      let x ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) b ⟨a, i⟩
      f x) ⦃ post ⦄ := by
  have := b.property
  step as ⟨i, hi⟩
  step as ⟨x, hx, lx⟩
  exact hf x (by rw [hx, List.slice, bytes_take, bytes_drop, hi, Nat.add_sub_cancel_left]) (by simp [Slice.length] at lx; omega)
theorem take_spec (W : Words64) (c : Array Usize 7#usize) (hc : ∀ x ∈ nats c.val, x < 2 ^ 30) (b : Slice U8) (hb : b.val.length = partBytes (nats c.val)) :
    firm.account.shape.take c b ⦃ r => Matches (fun d v => v.length = 7 ∧ Read (inputRings.zip (nats c.val)) d.val v) r
      (orElse .Malformed (vectorsIn (inputRings.zip (nats c.val)) (bytes b.val))) ⦄ := by
  have := umax W
  have := part_le (by simp) hc
  have l : (inputRings.zip (nats c.val)).length = 7 := by simp [inputRings, accountRings]
  unfold firm.account.shape.take firm.account.shape.take_loop
  refine seven fun _ _ => seven fun n hn => span_loop stepsSize _ (fun k (x : alloc.vec.Vec store.Data × Usize) => x.1.val.length = k ∧
    x.2.val = ((List.range k).map fun i => ringBytes inputRings[i]! (nats c.val)[i]!).sum ∧
    Reading (inputRings.zip (nats c.val)) (bytes b.val) k x.2.val x.1.val) _ _ n _ ⟨rfl, rfl, .start ..⟩ ?_ ?_
  · rintro i it it' ⟨o, a⟩ - hi e ⟨h1, h2, h3⟩
    rw [hn] at hi
    have le := ((List.range_sublist.2 (show i.val + 1 ≤ 7 from hi)).map fun i => ringBytes inputRings[i]! (nats c.val)[i]!).sum_le_sum fun _ _ => Nat.zero_le _
    rw [← part_sum (by simp), List.range_succ, List.map_append, List.sum_append, ← h2, List.map_singleton, List.sum_singleton] at le
    have := hc _ (get_mem (l := nats c.val) (i := i.val) (by simpa using hi))
    dsimp only at h1 h2 h3 le
    simp only [firm.account.shape.take_loop.body, e, bind_tc_ok]
    refine inputs_at i hi (spec_bind (count_at c i hi) fun k hk => spec_bind (ringBytes_spec W _ k (input_ok hi) (by omega)) fun n hn => ?_)
    refine inputs_at i hi (spec_bind (count_at c i hi) fun k' hk' => range_bytes b a n (by rw [hn, hk]; omega) fun x hx _ => ?_)
    obtain rfl : k = k' := UScalar.eq_of_val_eq (hk.trans hk'.symm)
    refine spec_bind (h3.next W (by omega) k (by rw [List.getElem_zip, hk, get_eq, get_eq]) (input_ok hi) (by omega) x (hn ▸ hx)) fun r hr => ?_
    rcases r with u | u <;> simp only [branch_ok, branch_err, passed_on, bind_tc_ok]
    · step as ⟨o', ho⟩
      refine spec_bind (Usize.add_spec (by rw [hn, hk]; omega)) fun a' ha => (spec_ok _).2 (.inl ⟨_, rfl, by simp [ho, h1], ?_, ?_⟩)
      · rw [List.range_succ, List.map_append, List.sum_append, ← h2]; simp only [ha, hn, hk, List.map_singleton, List.sum_singleton]
      · simpa only [ho, ha, hn] using hr
    · exact (spec_ok _).2 (.inr ⟨_, rfl, by rw [hr.2]; exact hr.1⟩)
  · rintro it it' ⟨o, a⟩ e ⟨-, -, h3⟩
    simp only [firm.account.shape.take_loop.body, e, bind_tc_ok]
    rw [show max (0#usize).val n.val = (inputRings.zip (nats c.val)).length by rw [l, hn]; rfl] at h3
    obtain ⟨u, h1, h2, h3⟩ := h3.done
    exact (spec_ok _).2 ⟨_, rfl, by rw [h1]; exact ⟨h2.trans l, h3⟩⟩

/-! ## Digests -/
theorem labels : Label "seed-engine/firm-account-coins" ∧ Label "seed-engine/firm-summary" ∧ Label "seed-engine/firm-account" ∧
    Label "seed-engine/firm-statement" ∧ Label "seed-engine/firm-rows" := by unfold Label; decide +kernel
theorem coins_spec (h : Array U8 64#usize) : firm.account.shape.coins h ⦃ r => Gives r (coinsAfter (bytes h.val)) 0 ⦄ := by
  simp only [firm.account.shape.coins, lift, bind_tc_ok]
  exact spec_mono (oracle_spec _ _ labels.1) fun r e => by simpa [SeedEngine.joined, Rust.parts, Array.make, coinsAfter] using e
theorem step_spec (h : Array U8 64#usize) (x : Slice U8) : firm.account.shape.step h x ⦃ r => bytes r.val = nextDigest (bytes h.val) (bytes x.val) ⦄ := by
  simp only [firm.account.shape.step, lift, bind_tc_ok]
  exact spec_mono (digest_spec _ _ labels.2.2.1) fun r e => by simpa [SeedEngine.joined, Rust.parts, Array.make, nextDigest] using e
theorem summary_spec (kid : Array U8 64#usize) (case tail : Slice U8) :
    firm.account.shape.summary kid case tail ⦃ r => bytes r.val = summaryOf (bytes kid.val) (bytes case.val) (bytes tail.val) ⦄ := by
  simp only [firm.account.shape.summary, lift, bind_tc_ok]
  refine spec_mono (digest_spec _ _ labels.2.1) fun r e => e.trans ?_
  simp only [SeedEngine.joined, Rust.parts, Array.make, to_slice_val, Array.from_val, List.map_cons, List.map_nil, u32_to_le, Naming.le_four_cast]
  simp [summaryOf]
theorem form_spec {a p} (h : IsSheet a p) : firm.account.sheet.Sheet.form a ⦃ r => bytes r.val = rowsName p ⦄ := by
  simp only [firm.account.sheet.Sheet.form, lift, bind_tc_ok]
  exact spec_mono (digest_spec _ _ labels.2.2.2.2) fun r e => by simpa [SeedEngine.joined, Rust.parts, Array.make, h.fixed.2.2.2, rowsName] using e

end Refine.SeedEngineFirm.Proof.Account
