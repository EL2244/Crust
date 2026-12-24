import Refine.Ogive.Proof.Blocks.Tools
import Refine.Ogive.Statement.Blocks
/-! # The keeper's memory -/
noncomputable section
namespace Refine.Ogive
set_option linter.unusedSectionVars false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust ogive
open Common hiding fixed part
open Fips204 (part)
open Refine.Mldsa (read)
variable [X : ogive.Ext] {φ : Fns}
open Desk (vec_at vec_at_mut remove_at rel_get rel_set rel_erase rel_concat vec_part slice_part vec_index slice_index vec_index_mut nats_part part_get get_set)
open Blocks
variable {x : keeper.Keeper} {K : Keeper}

theorem head_spec (b : Slice U8) : keeper.head b ⦃ r =>
    if b.length < 16 then r = .Err .Malformed else ∃ a, r = .Ok a ∧ bytes a.val = (bytes b.val).take 16 ⦄ := by
  unfold keeper.head
  refine spec_bind (reader_new _) fun r hr => ?_
  by_cases c : b.length < 16
  · rw [array_err hr b _ (by omega) (by simpa using c), bind_tc_ok]; exact (spec_ok _).2 (by rw [if_pos c])
  · refine spec_bind (array_ok hr b _ (by simpa using c)) ?_
    rintro ⟨_, r'⟩ ⟨⟨v, rfl, hv⟩, -⟩
    exact (spec_ok _).2 (by rw [if_neg c]; exact ⟨v, rfl, by rw [hv, bytes_part]; rfl⟩)
omit X in
theorem Keeper.pool_ok {id : Bytes} {n : ℕ} (h : K.pool id = .ok n) : n < K.pools.length ∧ K.pools[n]!.id = id := by
  unfold Keeper.pool at h
  cases e : K.pools.findIdx? (·.id = id) with
  | none => rw [e] at h; cases h
  | some m =>
    rw [e] at h
    obtain rfl : m = n := by cases h; rfl
    obtain ⟨lt, p, -⟩ := List.findIdx?_eq_some_iff_getElem.1 e
    exact ⟨lt, by rw [getElem!_pos K.pools m lt]; simpa using p⟩
omit X in
theorem Keeper.pool_error {id : Bytes} {w : Why} (h : K.pool id = .error w) : w = .refused := by
  unfold Keeper.pool at h
  cases e : K.pools.findIdx? (·.id = id) with
  | none => rw [e] at h; cases h; rfl
  | some m => rw [e] at h; cases h
/-- The place of a pool, from the pools alone. -/
theorem pool_place {τ} (h : List.Forall₂ (IsPool τ) x.pools.val K.pools) (id : Array U8 16#usize) :
    keeper.Keeper.pool x id ⦃ r => Gave (fun n m => n.val = m) r (K.pool (bytes id.val)) ⦄ := by
  have hl := h.length_eq
  unfold keeper.Keeper.pool keeper.Keeper.pool_loop
  refine spec_bind (search _ K.pools.length (Meets K.pools (·.id = bytes id.val)) (fun i => (x.pools, i)) fun i hi => ?_) ?_
  · unfold keeper.Keeper.pool_loop.body
    dsimp only
    by_cases c : i.val < K.pools.length
    · rw [if_pos (by scalar_tac)]
      refine spec_bind (vec_at _ i (by omega)) fun p hp => spec_bind (pool_name_spec p) fun a ha => ?_
      obtain ⟨y, ey, ry⟩ := rel_at h hp
      have e : bytes a.val = y.id := by rw [ha, ry.names.2.1]; rfl
      have m : Meets K.pools (·.id = bytes id.val) i.val ↔ y.id = bytes id.val := by simp [Meets, ey]
      rw [name_ne, bind_tc_ok, e]
      by_cases d : y.id = bytes id.val
      · rw [if_neg (by simpa using d)]; exact (spec_ok _).2 (.inr ⟨by simp [m, d], rfl⟩)
      · rw [if_pos (by simpa using d)]
        have := x.pools.property
        step as ⟨j, hj⟩
        exact .inl ⟨c, mt m.1 d, j, rfl, hj⟩
    · rw [if_neg (by scalar_tac)]; exact (spec_ok _).2 (.inr ⟨by simp [c], rfl⟩)
  rintro _ ⟨i, rfl, h1, h2, h3⟩
  simp only [uncurry_apply_pair]
  unfold Keeper.pool
  by_cases c : i.val < K.pools.length
  · rw [if_pos (by scalar_tac), (first_found _ _ _ h2 (h3 c)).1]; exact (spec_ok _).2 rfl
  · rw [if_neg (by scalar_tac), (none_found _ _ fun j hj => h2 j (by omega)).1]; exact (spec_ok _).2 rfl
theorem pool_spec (h : IsKeeper x K) (id : Array U8 16#usize) :
    keeper.Keeper.pool x id ⦃ r => Gave (fun n m => n.val = m) r (K.pool (bytes id.val)) ⦄ := pool_place h.pools.1 id
/-- The pool at a place. -/
theorem IsKeeper.poolAt (h : IsKeeper x K) {n : ℕ} (hn : n < K.pools.length) :
    ∃ hx : n < x.pools.val.length, IsPool K.s.g.τ x.pools.val[n] K.pools[n]! ∧ K.pools[n]!.i = K.s.i := by
  have hx : n < x.pools.val.length := h.pools.1.length_eq ▸ hn
  refine ⟨hx, rel_get h.pools.1 (List.getElem?_eq_getElem hx), h.pools.2.2 _ ?_⟩
  rw [getElem!_pos K.pools n hn]; exact List.getElem_mem hn
theorem pools_index (h : IsKeeper x K) (n : Usize) (hn : n.val < K.pools.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice pool.Pool) x.pools n ⦃ p =>
      IsPool K.s.g.τ p K.pools[n.val]! ∧ K.pools[n.val]!.i = K.s.i ⦄ := by
  obtain ⟨hx, h1, h2⟩ := h.poolAt hn
  refine spec_mono (vec_at _ n hx) fun p hp => ?_
  rw [List.getElem?_eq_getElem hx] at hp
  cases hp; exact ⟨h1, h2⟩
theorem pools_index_mut (h : IsKeeper x K) (n : Usize) (hn : n.val < K.pools.length) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice pool.Pool) x.pools n ⦃ p back =>
      IsPool K.s.g.τ p K.pools[n.val]! ∧ K.pools[n.val]!.i = K.s.i ∧ ∀ p', (back p').val = x.pools.val.set n.val p' ⦄ := by
  obtain ⟨hx, h1, h2⟩ := h.poolAt hn
  refine spec_mono (vec_at_mut _ n hx) ?_
  rintro ⟨p, back⟩ ⟨hp, hb⟩
  rw [List.getElem?_eq_getElem hx] at hp
  cases hp; exact ⟨h1, h2, hb⟩
/-- A pool changes in place. -/
theorem IsKeeper.setPool (h : IsKeeper x K) (n : ℕ) {p : pool.Pool} {a : Pool} (hp : IsPool K.s.g.τ p a) (hi : a.i = K.s.i)
    {v : alloc.vec.Vec pool.Pool} (hv : v.val = x.pools.val.set n p) :
    IsKeeper { x with pools := v } { K with pools := K.pools.set n a } := by
  refine { h with pools := ⟨hv ▸ rel_set h.pools.1 n hp, by simpa using h.pools.2.1, fun b hb => ?_⟩ }
  rcases List.mem_or_eq_of_mem_set hb with c | rfl
  exacts [h.pools.2.2 b c, hi]
/-- A list goes back, or opens. -/
theorem IsKeeper.pushList (h : IsKeeper x K) {y : list.List} {l : Listing} (hy : IsListing K.s.g.τ y l) (room : K.lists.length < 16)
    (load : K.load + l.attempts.length ≤ 1024) {v : alloc.vec.Vec list.List} (hv : v.val = x.lists.val ++ [y]) :
    IsKeeper { x with lists := v } { K with lists := K.lists ++ [l] } :=
  { h with lists := ⟨hv ▸ rel_concat h.lists.1 hy, by simp; omega⟩, load := by simp [Keeper.load] at load ⊢; omega }
/-- The stock changes. -/
theorem IsKeeper.setFree (h : IsKeeper x K) {v : alloc.vec.Vec keeper.Attempt} {f : List Attempt}
    (hv : List.Forall₂ (IsAttempt K.s.g.τ) v.val f) (load : K.load + f.length ≤ 1024 + K.free.length) :
    IsKeeper { x with free := v } { K with free := f } :=
  { h with free := hv, load := by simp only [Keeper.load] at load ⊢; omega }
theorem take_list_spec (h : IsKeeper x K) (id : Array U8 16#usize) : keeper.Keeper.take_list x id ⦃ r x' =>
    match takeOut K.lists (·.id = bytes id.val) with
    | none => r = .Err .Refused ∧ x' = x
    | some (l, rest) => ∃ y, r = .Ok y ∧ IsListing K.s.g.τ y l ∧ IsKeeper x' { K with lists := rest } ∧ rest.length < 16 ∧
        ({ K with lists := rest } : Keeper).load + l.attempts.length ≤ 1024 ⦄ := by
  have hl := h.lists.1.length_eq
  unfold keeper.Keeper.take_list keeper.Keeper.take_list_loop
  refine spec_bind (search _ K.lists.length (Meets K.lists (·.id = bytes id.val))
    (fun i => (x.s, x.pools, x.blocks, x.free, x.lists, x.named, i)) fun i hi => ?_) ?_
  · unfold keeper.Keeper.take_list_loop.body
    dsimp only
    by_cases c : i.val < K.lists.length
    · rw [if_pos (by scalar_tac)]
      refine spec_bind (vec_at _ i (by omega)) fun p hp => ?_
      obtain ⟨y, ey, ry⟩ := rel_at h.lists.1 hp
      have m : Meets K.lists (·.id = bytes id.val) i.val ↔ y.id = bytes id.val := by simp [Meets, ey]
      rw [name_ne, bind_tc_ok, ry.names.1]
      by_cases d : y.id = bytes id.val
      · rw [if_neg (by simpa using d)]; exact (spec_ok _).2 (.inr ⟨by simp [m, d], rfl⟩)
      · rw [if_pos (by simpa using d)]
        have := x.lists.property
        step as ⟨j, hj⟩
        exact .inl ⟨c, mt m.1 d, j, rfl, hj⟩
    · rw [if_neg (by scalar_tac)]; exact (spec_ok _).2 (.inr ⟨by simp [c], rfl⟩)
  rintro _ ⟨i, rfl, h1, h2, h3⟩
  simp only [uncurry_apply_pair]
  by_cases c : i.val < K.lists.length
  · obtain ⟨l, e1, -, e2⟩ := takeOut_found _ _ _ h2 (h3 c)
    rw [if_pos (by scalar_tac), e2]
    refine spec_bind (remove_at _ i (by omega)) ?_
    rintro ⟨y, v⟩ ⟨hy, hv⟩
    obtain ⟨l', e', ry⟩ := rel_at h.lists.1 hy
    obtain rfl : l = l' := by rw [e1] at e'; cases e'; rfl
    have s1 := sum_eraseIdx K.lists (·.attempts.length) e1
    have s2 := length_eraseIdx K.lists e1
    have := h.load; have := h.lists.2
    simp only [Keeper.load] at *
    refine (spec_ok _).2 ⟨y, rfl, ry, { h with lists := ⟨hv ▸ rel_erase h.lists.1 _, by dsimp only; omega⟩, load := ?_ }, by omega, by omega⟩
    simp only [Keeper.load]; omega
  · rw [if_neg (by scalar_tac), takeOut_none _ _ fun j hj => h2 j (by omega)]; exact (spec_ok _).2 ⟨rfl, rfl⟩
theorem room_for_list_spec (h : IsKeeper x K) (id : Array U8 16#usize) : keeper.Keeper.room_for_list x id ⦃ r =>
    (r = true ↔ K.lists.length < 16 ∧ ∀ l ∈ K.lists, l.id ≠ bytes id.val) ⦄ := by
  have hl := h.lists.1.length_eq
  unfold keeper.Keeper.room_for_list keeper.Keeper.room_for_list_loop
  refine spec_mono (all_loop _ (fun j => ¬ Meets K.lists (·.id = bytes id.val) j) _ _ _ (by simp) ?_ ?_) fun r hr => ?_
  · intro i it it' z _ hi e
    simp only [keeper.Keeper.room_for_list_loop.body, e, bind_tc_ok]
    refine spec_bind (vec_at _ i (by simpa using hi)) fun p hp => ?_
    obtain ⟨y, ey, ry⟩ := rel_at h.lists.1 hp
    rw [name_ne, bind_tc_ok, ry.names.1]
    exact (spec_ok _).2 ⟨_, rfl, by simp [Meets, ey]⟩
  · intro it it' z e
    simp [keeper.Keeper.room_for_list_loop.body, e]
  · have s : keeper.STATES.val = 16 := by unfold keeper.STATES; rfl
    rw [hr]
    refine and_congr (by simp [← hl, s, UScalar.lt_equiv]) ⟨fun k l hm c => ?_, fun k j _ hj ⟨y, e, c⟩ => k y (List.mem_of_getElem? e) c⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hm
    exact k j (by simp) (by simpa [hl] using hj) ⟨_, List.getElem?_eq_getElem hj, c⟩
omit X in
theorem sum_take_succ {α : Type} (l : List α) (f : α → ℕ) {i : ℕ} {y : α} (h : l[i]? = some y) :
    ((l.take (i + 1)).map f).sum = ((l.take i).map f).sum + f y ∧ ((l.take (i + 1)).map f).sum ≤ (l.map f).sum :=
  ⟨by rw [List.take_add_one, h]; simp, ((List.take_sublist ..).map f).sum_le_sum (by simp)⟩
theorem room_for_block_spec (h : IsKeeper x K) (k : Usize) (hk : k.val ≤ 64) : keeper.Keeper.room_for_block x k ⦃ r =>
    (r = true ↔ K.blocks.length < 16 ∧ K.load + k.val ≤ 1024) ⦄ := by
  have l1 := h.lists.1.length_eq; have l2 := h.blocks.1.length_eq; have l3 := h.free.length_eq
  have ld := h.load; have big := usize_big
  unfold Keeper.load at ld ⊢
  unfold keeper.Keeper.room_for_block keeper.Keeper.room_for_block_loop0 keeper.Keeper.room_for_block_loop1
  step as ⟨a, ha⟩
  refine spec_bind (index_loop _ (fun i (z : Usize) => z.val = a.val + ((K.blocks.take i).map (·.count)).sum)
    (fun z => z.val = a.val + (K.blocks.map (·.count)).sum) _ _ _ (by simp) (by simp) ?_ ?_) fun b hb => ?_
  · intro i it it' z hi e hz
    simp only [keeper.Keeper.room_for_block_loop0.body, e, bind_tc_ok]
    refine spec_bind (vec_at _ i (by simpa using hi)) fun p hp => ?_
    obtain ⟨y, ey, ry⟩ := rel_at h.blocks.1 hp
    have := sum_take_succ K.blocks (·.count) ey
    have := ry.names.2.2.1
    step as ⟨w, hw⟩
    exact ⟨w, rfl, by scalar_tac⟩
  · intro it it' z e hz
    simp only [keeper.Keeper.room_for_block_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨z, rfl, by simpa [l2] using hz⟩
  refine spec_bind (index_loop _ (fun i (z : Usize) => z.val = b.val + ((K.lists.take i).map (·.attempts.length)).sum)
    (fun z => z.val = b.val + (K.lists.map (·.attempts.length)).sum) _ _ _ (by simp) (by simp) ?_ ?_) fun c hc => ?_
  · intro i it it' z hi e hz
    simp only [keeper.Keeper.room_for_block_loop1.body, e, bind_tc_ok]
    refine spec_bind (vec_at _ i (by simpa using hi)) fun p hp => ?_
    obtain ⟨y, ey, ry⟩ := rel_at h.lists.1 hp
    have := sum_take_succ K.lists (·.attempts.length) ey
    have := ry.attempts.1.length_eq
    step as ⟨w, hw⟩
    exact ⟨w, rfl, by scalar_tac⟩
  · intro it it' z e hz
    simp only [keeper.Keeper.room_for_block_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨z, rfl, by simpa [l1] using hz⟩
  have s : keeper.STATES.val = 16 := by unfold keeper.STATES; rfl
  have t : keeper.ATTEMPTS.val = 1024 := by unfold keeper.ATTEMPTS; rfl
  split
  · refine (spec_ok _).2 ?_
    simp only [decide_eq_true_eq]
    constructor <;> intro <;> scalar_tac
  · refine (spec_ok _).2 ?_
    constructor <;> intro <;> scalar_tac
/-- The test of a list in forget, on the code's values. -/
def ReadsIt (y : list.List) (id : Bytes) : Prop := bytes y.pool.val = id ∨ ∃ a ∈ y.attempts.val, bytes a.pool.val = id
theorem reads_spec (y : list.List) (id : Array U8 16#usize) : list.List.reads y id ⦃ r => (r = true ↔ ReadsIt y (bytes id.val)) ⦄ := by
  unfold list.List.reads list.List.reads_loop
  rw [name_eq, bind_tc_ok]
  refine index_loop _ (fun i (z : Bool) => z = true ↔ bytes y.pool.val = bytes id.val ∨ ∃ a ∈ y.attempts.val.take i, bytes a.pool.val = bytes id.val)
    _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' z hi e hz
    simp only [list.List.reads_loop.body, e, bind_tc_ok]
    refine spec_bind (vec_at _ i (by simpa using hi)) fun p hp => ?_
    rw [name_eq, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [List.take_add_one, hp, Bool.or_eq_true, hz]
    simp only [Option.toList_some, List.mem_append, List.mem_singleton, decide_eq_true_eq, or_and_right, exists_or, exists_eq_left, or_assoc]
  · intro it it' z e hz
    simp only [list.List.reads_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨z, rfl, by simpa [ReadsIt] using hz⟩
theorem IsListing.reads {τ y l} (h : IsListing τ y l) (id : Bytes) : ReadsIt y id ↔ l.Reads id := by
  unfold ReadsIt Listing.Reads
  rw [h.names.2.1]
  refine or_congr_right ⟨fun ⟨a, ha, e⟩ => ?_, fun ⟨a, ha, e⟩ => ?_⟩
  · obtain ⟨j, hj⟩ := List.getElem?_of_mem ha
    obtain ⟨b, eb, r⟩ := rel_at h.attempts.1 hj
    exact ⟨b, List.mem_of_getElem? eb, r.names.1 ▸ e⟩
  · obtain ⟨j, hj⟩ := List.getElem?_of_mem ha
    obtain ⟨b, eb, r⟩ := rel_at h.attempts.1.flip hj
    exact ⟨b, List.mem_of_getElem? eb, r.names.1.trans e⟩
theorem forget_spec (h : IsKeeper x K) (id : Array U8 16#usize) :
    keeper.Keeper.forget x id ⦃ x' => IsKeeper x' (K.forget (bytes id.val)) ⦄ := by
  unfold keeper.Keeper.forget keeper.Keeper.forget_loop0 keeper.Keeper.forget_loop1 keeper.Keeper.forget_loop2
  refine spec_bind (sweep _ (ReadsIt · (bytes id.val)) _ _ (by simp) ?_ ?_) fun v hv => ?_
  · intro v i y hi hy
    simp only [keeper.Keeper.forget_loop0.body]
    rw [if_pos (by scalar_tac)]
    step as ⟨j, hj⟩
    have lt := (List.getElem?_eq_some_iff.1 hy).1
    refine spec_bind (vec_at _ j (by omega)) fun p hp => ?_
    obtain rfl : y = p := by rw [hj, hy] at hp; cases hp; rfl
    refine spec_bind (reads_spec y id) fun b hb => ?_
    split
    · refine spec_bind (remove_at _ j (by omega)) ?_
      rintro ⟨_, w⟩ ⟨-, hw⟩
      exact (spec_ok _).2 ⟨w, j, rfl, hj, by rw [if_pos (hb.1 ‹_›), hw, hj]⟩
    · exact (spec_ok _).2 ⟨v, j, rfl, hj, by rw [if_neg (mt hb.2 ‹_›)]⟩
  · intro v i hi
    simp only [keeper.Keeper.forget_loop0.body]
    rw [if_neg (by scalar_tac)]
  refine spec_bind (sweep _ (fun y => bytes y.pool.val = bytes id.val) _ _ (by simp) ?_ ?_) fun v1 hv1 => ?_
  · intro v i y hi hy
    simp only [keeper.Keeper.forget_loop1.body]
    rw [if_pos (by scalar_tac)]
    step as ⟨j, hj⟩
    have lt := (List.getElem?_eq_some_iff.1 hy).1
    refine spec_bind (vec_at _ j (by omega)) fun p hp => ?_
    obtain rfl : y = p := by rw [hj, hy] at hp; cases hp; rfl
    rw [name_eq, bind_tc_ok]
    split
    · refine spec_bind (remove_at _ j (by omega)) ?_
      rintro ⟨_, w⟩ ⟨-, hw⟩
      exact (spec_ok _).2 ⟨w, j, rfl, hj, by rw [if_pos (of_decide_eq_true ‹_›), hw, hj]⟩
    · exact (spec_ok _).2 ⟨v, j, rfl, hj, by rw [if_neg (mt decide_eq_true ‹_›)]⟩
  · intro v i hi
    simp only [keeper.Keeper.forget_loop1.body]
    rw [if_neg (by scalar_tac)]
  refine spec_bind (sweep _ (fun y => bytes y.pool.val = bytes id.val) _ _ (by simp) ?_ ?_) fun v2 hv2 => ?_
  · intro v i y hi hy
    simp only [keeper.Keeper.forget_loop2.body]
    rw [if_pos (by scalar_tac)]
    step as ⟨j, hj⟩
    have lt := (List.getElem?_eq_some_iff.1 hy).1
    refine spec_bind (vec_at _ j (by omega)) fun p hp => ?_
    obtain rfl : y = p := by rw [hj, hy] at hp; cases hp; rfl
    rw [name_eq, bind_tc_ok]
    split
    · refine spec_bind (remove_at _ j (by omega)) ?_
      rintro ⟨_, w⟩ ⟨-, hw⟩
      exact (spec_ok _).2 ⟨w, j, rfl, hj, by rw [if_pos (of_decide_eq_true ‹_›), hw, hj]⟩
    · exact (spec_ok _).2 ⟨v, j, rfl, hj, by rw [if_neg (mt decide_eq_true ‹_›)]⟩
  · intro v i hi
    simp only [keeper.Keeper.forget_loop2.body]
    rw [if_neg (by scalar_tac)]
  have swept : IsKeeper { x with blocks := v1, free := v2, lists := v } { K.forget (bytes id.val) with pools := K.pools } := by
    have a1 := sum_filter_le K.blocks (·.pool ≠ bytes id.val) (·.count)
    have a2 := sum_filter_le K.lists (¬ ·.Reads (bytes id.val)) (·.attempts.length)
    have a3 := List.length_filter_le (fun y : Attempt => decide (y.pool ≠ bytes id.val)) K.free
    refine { h with
      blocks := ⟨by rw [hv1]; exact rel_filter h.blocks.1 _ _ fun a b r => by simp [r.names.1], (List.length_filter_le ..).trans h.blocks.2⟩
      free := by rw [hv2]; exact rel_filter h.free _ _ fun a b r => by simp [r.names.1]
      lists := ⟨by rw [hv]; exact rel_filter h.lists.1 _ _ fun a b r => by simp [r.reads], (List.length_filter_le ..).trans h.lists.2⟩
      load := ?_ }
    have := h.load
    simp only [Keeper.load, Keeper.forget] at *
    omega
  refine spec_bind (pool_spec swept id) fun r hr => ?_
  have e : Keeper.pool { K.forget (bytes id.val) with pools := K.pools } (bytes id.val) = K.pool (bytes id.val) := rfl
  rw [e] at hr
  rcases hr.cases with ⟨i, n, rfl, en, rfl⟩ | ⟨w, rfl, en⟩
  · have lt := (Keeper.pool_ok en).1
    have e2 : K.pools.eraseP (·.id = bytes id.val) = K.pools.eraseIdx i.val := by
      unfold Keeper.pool at en
      cases c : K.pools.findIdx? (·.id = bytes id.val) with
      | none => rw [c] at en; cases en
      | some m => rw [c] at en; cases en; rw [List.eraseP_eq_eraseIdx, c]
    refine spec_bind (remove_at _ i (h.pools.1.length_eq ▸ lt)) ?_
    rintro ⟨_, w⟩ ⟨-, hw⟩
    refine (spec_ok _).2 { swept with pools := ⟨?_, ?_, fun a ha => h.pools.2.2 a (List.mem_of_mem_eraseP ha)⟩ }
    · show List.Forall₂ _ w.val (K.pools.eraseP _)
      rw [hw, e2]; exact rel_erase h.pools.1 _
    · exact List.length_eraseP_le.trans h.pools.2.1
  · have e2 : K.pools.eraseP (·.id = bytes id.val) = K.pools := by
      unfold Keeper.pool at en
      cases c : K.pools.findIdx? (·.id = bytes id.val) with
      | none => rw [List.eraseP_eq_eraseIdx, c]
      | some m => rw [c] at en; cases en
    refine (spec_ok _).2 ?_
    have : K.forget (bytes id.val) = { K.forget (bytes id.val) with pools := K.pools } := by simp only [Keeper.forget, e2]
    rw [this]; exact swept
end Refine.Ogive
