import Refine.RimeEarned.Proof.Groups.Class
import Refine.RimeEarned.Proof.Groups.Tools
/-! # The body of a store -/
noncomputable section
namespace Refine.RimeEarned.Groups
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust rime_earned rime_earned.capped RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly Red AllRed Under rq ri si vq vi)
open Fips204.Keccak (cshake256 encodeString)
open Rime (ascii xorBytes)
open RimeCappedAny (subsets)
open Basics
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns} {ρ : Row}
variable {c : groups.class.Class}
/-- The place among the N - 1 pair keys of party i at which that of party l stands. -/
def spot (i l : ℕ) : ℕ := if l < i then l else l - 1
/-- v holds the parts of the bytes b of a store of party i, up to its tag. -/
structure IsBody (v : groups.store.Body) (ρ : Row) (i : ℕ) (b : Bytes) : Prop where
  (len : storeLen ρ - 48 ≤ b.length)
  (pairs : v.pairs.val.map (bytes ·.val) = (List.range ρ.N).map fun l => if l = i then zeros 32 else part b (32 * spot i l) 32)
  (own : bytes v.seeds.own.val = part b (32 * (ρ.N - 1)) 32)
  (shared : v.seeds.shared.val.map (bytes ·.val) = (List.range (seeds ρ)).map fun a => part b (32 * (ρ.N + a)) 32)
  (share : Words 7 v.share.val (unpacked 20 (b.drop (32 * (ρ.N + seeds ρ)))))
  (drawn : bytes v.drawn.val = part b (storeLen ρ - 112) 64)
/-- The last test of a store. -/
def Fit (ρ : Row) (b : Bytes) : Prop := let share := unpacked 20 (b.drop (32 * (ρ.N + seeds ρ)))
  (∀ l < ρ.l, (∀ c < 256, share (256 * l + c) < prime) ∧ ∃ c < 256, share (256 * l + c) ≠ 0) ∧
    ∀ a < ρ.N - 1, part b (32 * a) 32 ≠ zeros 32 ∧ ∀ a' < a, part b (32 * a) 32 ≠ part b (32 * a') 32
theorem size_spec (h : IsClass c ρ) : groups.store.size c ⦃ r => r.val = storeLen ρ ∧ storeLen ρ ≤ 2 ^ 19 ⦄ := by
  have := @usize_big
  have b : ρ.N ≤ 25 ∧ seeds ρ ≤ 10626 ∧ ρ.l = 7 := by have := h.three.nums; omega
  have t : groups.store.TAG.val = 32 := by unfold groups.store.TAG; rfl
  have n : groups.store.NAME.val = 16 := by unfold groups.store.NAME; rfl
  unfold groups.store.size storeLen
  refine spec_bind (class_n h) fun i e0 => spec_bind (class_seeds h) fun i1 e1 => ?_
  step as ⟨i2, e2⟩
  step as ⟨i3, e3⟩
  refine spec_bind (class_l h) fun i4 e4 => ?_
  step as ⟨i5, e5⟩
  step as ⟨i6, e6⟩
  step as ⟨i7, e7⟩
  step as ⟨i8, e8⟩
  step as ⟨i9, e9⟩
  omega
theorem copies_of {T : Type} (i : core.clone.Clone T) (h : ∀ x, i.clone x = ok x) {N : Usize} (a : Array T N) (n : Usize) :
    alloc.vec.from_elem (core.clone.CloneArray N i) a n ⦃ v => v.val = List.replicate n.val a ⦄ := by
  obtain ⟨a', e, e'⟩ := spec_imp_exists (core.array.CloneArray.clone_spec i a fun x _ => h x)
  exact spec_mono (alloc.vec.from_elem_spec _ _ n (e.trans (by rw [e']))) fun _ hv => hv.1
theorem blank_spec (h : IsClass c ρ) : groups.store.Body.blank c ⦃ v => v.pairs.val = List.replicate ρ.N (Array.repeat 32#usize 0#u8) ∧
    v.seeds.shared.val.length = seeds ρ ∧ v.share.val.length = 7 ⦄ := by
  unfold groups.store.Body.blank groups.copies.Seeds.blank
  simp only [wipe.Wiped.new, bind_tc_ok, bind_assoc]
  refine spec_bind (class_n h) fun n hn => spec_bind (copies_of _ (fun _ => rfl) _ n) fun v hv => spec_bind (class_seeds h) fun s hs =>
    spec_bind (copies_of _ (fun _ => rfl) _ s) fun w hw => spec_bind (class_l h) fun l hl => spec_bind (copies_of _ (fun _ => rfl) _ l) fun u hu =>
      (spec_ok _).2 ⟨hn ▸ hv, by simp [hw, hs], by simp [hu, hl]⟩
omit [rime_earned.Ext] in
theorem map_of {α β : Type} [Inhabited α] {v : List α} {n : ℕ} {f : α → β} {g : ℕ → β} (hl : v.length = n) (h : ∀ j < n, f v[j]! = g j) :
    v.map f = (List.range n).map g :=
  List.ext_getElem (by simp [hl]) fun j a _ => by
    have hj : j < v.length := by simpa using a
    simpa [getElem!_pos v j hj] using h j (hl ▸ hj)
omit [rime_earned.Ext] in
theorem of_map {α β : Type} [Inhabited α] {v : List α} {n : ℕ} {f : α → β} {g : ℕ → β} (h : v.map f = (List.range n).map g) :
    v.length = n ∧ ∀ j < n, f v[j]! = g j := by
  have hl : v.length = n := by simpa using congrArg List.length h
  refine ⟨hl, fun j hj => ?_⟩
  have := congrArg (·[j]?) h
  simpa [hj, hl, getElem!_pos v j (hl ▸ hj)] using this
theorem read_pairs {N : ℕ} (hN : N ≤ 25) (i e : Usize) (hi : i.val < N) (he : e.val = N - 1) (b : Slice U8) (hb : 32 * N ≤ b.length)
    (x : groups.store.Body) (hx : x.pairs.val = List.replicate N (Array.repeat 32#usize 0#u8)) :
    groups.store.Body.read_loop0 ⟨0#usize, e⟩ i b x ⦃ r => r.seeds = x.seeds ∧ r.share = x.share ∧ r.pairs.val.map (bytes ·.val) =
      (List.range N).map fun l => if l = i.val then zeros 32 else part (bytes b.val) (32 * spot i.val l) 32 ⦄ := by
  have := @usize_big
  have hb : 32 * N ≤ (bytes b.val).length := by simpa using hb
  unfold groups.store.Body.read_loop0
  refine index_loop _ (fun k (r : groups.store.Body) => r.seeds = x.seeds ∧ r.share = x.share ∧ r.pairs.val.length = N ∧ ∀ l < N,
    bytes (r.pairs.val[l]!).val = if l ≠ i.val ∧ spot i.val l < k then part (bytes b.val) (32 * spot i.val l) 32 else zeros 32) _ _ _ _
    (by simp) ⟨rfl, rfl, by simp [hx], fun l hl => ?_⟩ ?_ ?_
  · rw [hx, getElem!_pos _ _ (by simpa using hl), List.getElem_replicate, if_neg (by simp)]; exact zeros_bytes _
  · rintro j it it' r hj en ⟨h1, h2, h3, h4⟩
    simp only [groups.store.Body.read_loop0.body, en, bind_tc_ok, uncurry_apply_pair, lift, Array.to_slice_mut]
    have u := bool_size (decide (j >= i))
    have u' : (decide (j >= i)).toNat = if i.val ≤ j.val then 1 else 0 := by
      by_cases q : i.val ≤ j.val <;> simp [q, show j >= i ↔ i.val ≤ j.val from Iff.rfl]
    rw [u'] at u
    step as ⟨a, ha⟩
    · rw [u]; split_ifs <;> omega
    rw [u] at ha
    have la : a.val < N := by split_ifs at ha <;> omega
    refine spec_bind (vec_mut r.pairs a (by omega)) fun ⟨key, back⟩ ⟨_, hback⟩ => ?_
    simp only [uncurry_apply_pair]
    step as ⟨i3, e3⟩
    step as ⟨i4, e4⟩
    step as ⟨i5, e5⟩
    refine spec_bind (slice_part rfl i3 i5 (n := 32) (by omega) (by omega)) fun s hs =>
      spec_bind (copy_into key hs (part_length _ (by omega))) fun s2 h5 => (spec_ok _).2 ⟨_, rfl, h1, h2, by simp [hback, h3], fun l hl => ?_⟩
    dsimp only
    rw [hback, get_set _ _ _ _ (by omega)]
    by_cases q : l = a.val
    · have : spot i.val l = j.val ∧ l ≠ i.val := by unfold spot; split_ifs at ha ⊢ <;> omega
      rw [if_pos q, h5, if_pos ⟨this.2, by omega⟩, this.1, e3]
    · rw [if_neg q, h4 l hl]
      refine if_congr ?_ rfl rfl
      unfold spot; split_ifs at ha ⊢ <;> omega
  · rintro it it' r en ⟨h1, h2, h3, h4⟩
    simp only [groups.store.Body.read_loop0.body, en, bind_tc_ok, uncurry_apply_pair]
    refine (spec_ok _).2 ⟨_, rfl, h1, h2, map_of h3 fun l hl => ?_⟩
    rw [h4 l hl]
    by_cases q : l = i.val
    · rw [if_pos q, if_neg fun z => z.1 q]
    · rw [if_neg q, if_pos ⟨q, by unfold spot; split_ifs <;> omega⟩]
theorem read_seeds (n e : Usize) (hn : n.val + e.val ≤ 2 ^ 14) (b : Slice U8) (hb : 32 * (n.val + e.val) ≤ b.length)
    (w : alloc.vec.Vec (Array U8 32#usize)) (hw : w.val.length = e.val) : groups.store.Body.read_loop1 ⟨0#usize, e⟩ b w n
      ⦃ r => r.val.map (bytes ·.val) = (List.range e.val).map fun a => part (bytes b.val) (32 * (n.val + a)) 32 ⦄ := by
  have := @usize_big
  have hb : 32 * (n.val + e.val) ≤ (bytes b.val).length := by simpa using hb
  unfold groups.store.Body.read_loop1
  refine spec_mono (fill_list (·.val) _ (fun j (a : Array U8 32#usize) => bytes a.val = part (bytes b.val) (32 * (n.val + j)) 32) _ _ w
    (by simp) hw.ge ?_ ?_) fun r ⟨h1, h2, _⟩ => map_of (h1.trans hw) fun j hj => h2 j (by simp) hj
  · intro j it it' r _ hj en hl _ _
    simp only [groups.store.Body.read_loop1.body, en, bind_tc_ok, uncurry_apply_pair, lift, Array.to_slice_mut]
    refine spec_bind (Signed.vec_write r j (by omega)) fun ⟨key, back⟩ ⟨_, hback⟩ => ?_
    simp only [uncurry_apply_pair]
    step as ⟨i0, e0⟩
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    step as ⟨i4, e4⟩
    exact spec_bind (slice_part rfl i1 i4 (n := 32) (by omega) (by omega)) fun s hs =>
      spec_bind (copy_into key hs (part_length _ (by omega))) fun s2 h5 => (spec_ok _).2 ⟨_, _, by rw [h5, e1, e0], hback _, rfl⟩
  · intro it it' r en
    simp [groups.store.Body.read_loop1.body, en]
theorem read_share (a e : Usize) (he : e.val = 7) (b : Slice U8) (hb : a.val + 4480 ≤ b.length) (w : alloc.vec.Vec Poly) (hw : w.val.length = 7) :
    groups.store.Body.read_loop2 ⟨0#usize, e⟩ b w a ⦃ r => Words 7 r.val (unpacked 20 ((bytes b.val).drop a.val)) ⦄ := by
  have := b.property
  have hb : a.val + 4480 ≤ b.val.length := hb
  unfold groups.store.Body.read_loop2
  refine spec_mono (fill_list (·.val) _ (fun l (u : Poly) => ∀ c < 256, ((u.val[c]!).val : ℤ) = unpacked 20 ((bytes b.val).drop a.val) (256 * l + c))
    _ _ w (by simp) (by omega) ?_ ?_) fun r ⟨h1, h2, _⟩ => .of_at (h1.trans hw) fun l hl => h2 l (by simp) (by omega)
  · intro l it it' r _ hl en lr _ _
    simp only [groups.store.Body.read_loop2.body, en, bind_tc_ok, uncurry_apply_pair]
    step as ⟨i0, e0⟩
    step as ⟨i1, e1⟩
    refine spec_bind (unpack_at rfl i1 20#u32 (by decide) (a := a.val) (l := l.val) (by simp; omega) (by simp; omega)) fun u hu => ?_
    exact spec_bind (vec_mut r l (by omega)) fun ⟨_, back⟩ ⟨_, hback⟩ => (spec_ok _).2 ⟨_, u, hu.2, hback _, rfl⟩
  · intro it it' r en
    simp [groups.store.Body.read_loop2.body, en]
theorem body_read (h : IsClass c ρ) (i : Usize) (hi : i.val < ρ.N) (b : Slice U8) (hb : b.length = storeLen ρ) :
    groups.store.Body.read c i b ⦃ v => IsBody v ρ i.val (bytes b.val) ⦄ := by
  have := @usize_big
  have g : ρ.N ≤ 25 ∧ seeds ρ ≤ 10626 ∧ ρ.l = 7 := by have := h.three.nums; omega
  have len : storeLen ρ = 32 * (ρ.N + seeds ρ) + 4592 := by unfold storeLen; omega
  have hb' : (bytes b.val).length = storeLen ρ := by simpa using hb
  unfold groups.store.Body.read
  refine spec_bind (blank_spec h) fun x ⟨x1, x2, x3⟩ => spec_bind (class_n h) fun n hn => ?_
  step as ⟨i1, e1⟩
  refine spec_bind (read_pairs g.1 i i1 hi (by omega) b (by omega) x x1) fun y ⟨y1, y2, y3⟩ => ?_
  simp only [lift, Array.to_slice_mut, bind_tc_ok, uncurry_apply_pair]
  step as ⟨i2, e2⟩
  step as ⟨i3, e3⟩
  step as ⟨i4, e4⟩
  refine spec_bind (slice_part rfl i3 i4 (n := 32) (by omega) (by omega)) fun s hs => spec_bind (copy_into _ hs (part_length _ (by omega)))
    fun s2 h2 => spec_bind (class_seeds h) fun i5 e5 => spec_bind (read_seeds n i5 (by omega) b (by omega) _ (by rw [y1, x2, e5])) fun w hw =>
    spec_bind (class_seeds h) fun i6 e6 => ?_
  step as ⟨i7, e7⟩
  step as ⟨a, ea⟩
  refine spec_bind (class_l h) fun i8 e8 => spec_bind (read_share a i8 e8 b (by omega) _ (by rw [y2, x3])) fun w1 h1 =>
    spec_bind (class_l h) fun i9 e9 => ?_
  step as ⟨i10, e10⟩
  step as ⟨i11, e11⟩
  refine spec_bind (class_l h) fun i12 e12 => ?_
  step as ⟨i13, e13⟩
  step as ⟨i14, e14⟩
  step as ⟨i15, e15⟩
  refine spec_bind (slice_part rfl i11 i15 (n := 64) (by omega) (by omega)) fun s4 h4 => spec_bind (copy_into _ h4 (part_length _ (by omega)))
    fun s5 h5 => (spec_ok _).2 ⟨by omega, y3, by rw [h2, e3, e2, hn], by rw [hw, e5, hn], by rwa [ea, e7, e6, hn] at h1, ?_⟩
  rw [h5]; congr 1; omega
omit [rime_earned.Ext] in
theorem take_part (b : Bytes) (a n : ℕ) : b.take a ++ part b a n = b.take (a + n) := (List.take_add ..).symm
theorem body_keys (h3 : Three ρ) {v b} (i room : Usize) (hi : i.val < ρ.N) (h : IsBody v ρ i.val b) :
    groups.store.Body.keys v i room ⦃ r => bytes r.val = b.take (32 * (ρ.N - 1)) ⦄ := by
  have g : ρ.N ≤ 25 := by have := h3.nums; omega
  obtain ⟨p1, p2⟩ := of_map h.pairs
  unfold groups.store.Body.keys groups.store.Body.keys_loop
  simp only [wipe.Wiped.new, bind_tc_ok]
  refine index_loop _ (fun k (r : alloc.vec.Vec U8) => bytes r.val = b.take (32 * if k ≤ i.val then k else k - 1)) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro j it it' r hj en e
    have hj : j.val < ρ.N := by simpa [p1] using hj
    simp only [groups.store.Body.keys_loop.body, en, bind_tc_ok, uncurry_apply_pair, lift]
    by_cases q : j.val = i.val
    · rw [if_neg (by scalar_tac)]
      exact (spec_ok _).2 ⟨_, rfl, by rw [e]; congr 2; split_ifs <;> omega⟩
    · rw [if_pos (by scalar_tac)]
      refine spec_bind (vec_index _ j (by omega)) fun a ha => ?_
      have ea := p2 j.val hj
      rw [if_neg q, ← ha] at ea
      refine spec_bind (extend_bytes e (arr_bytes ea) (by simp [part]; split_ifs <;> omega)) fun r' hr => (spec_ok _).2 ⟨_, rfl, ?_⟩
      rw [hr, show (if j.val ≤ i.val then j.val else j.val - 1) = spot i.val j.val by unfold spot; split_ifs <;> omega, take_part]
      congr 1; unfold spot; split_ifs <;> omega
  · intro it it' r en e
    simp only [groups.store.Body.keys_loop.body, en, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by rw [e, if_neg (by simp [p1]; omega)]; simp [p1]⟩
theorem join_seeds {N n : ℕ} (hn : N + n ≤ 2 ^ 14) {b : Bytes} (w : alloc.vec.Vec (Array U8 32#usize))
    (hw : w.val.map (bytes ·.val) = (List.range n).map fun a => part b (32 * (N + a)) 32) (out : alloc.vec.Vec U8)
    (ho : bytes out.val = b.take (32 * N)) : groups.store.Body.bytes_loop0 ⟨0#usize, w.len⟩ w out ⦃ r => bytes r.val = b.take (32 * (N + n)) ⦄ := by
  obtain ⟨p1, p2⟩ := of_map hw
  unfold groups.store.Body.bytes_loop0
  refine index_loop _ (fun k (r : alloc.vec.Vec U8) => bytes r.val = b.take (32 * (N + k))) _ _ _ _ (by simp) ho ?_ ?_
  · intro j it it' r hj en e
    have hj : j.val < n := by simpa [p1] using hj
    simp only [groups.store.Body.bytes_loop0.body, en, bind_tc_ok, uncurry_apply_pair, lift]
    refine spec_bind (vec_index _ j (by omega)) fun a ha => ?_
    exact spec_bind (extend_bytes e (arr_bytes (ha ▸ p2 j.val hj)) (by simp [part]; omega)) fun r' hr =>
      (spec_ok _).2 ⟨_, rfl, by rw [hr, take_part]; rfl⟩
  · intro it it' r en e
    simp only [groups.store.Body.bytes_loop0.body, en, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by simpa [p1] using e⟩
theorem pack_share (a e : Usize) (he : e.val = 7) (w : alloc.vec.Vec Poly) {X} (hw : Words 7 w.val X) (hX : ∀ p < 1792, X p < 2 ^ 20)
    (v : alloc.vec.Vec U8) (hv : v.val.length = a.val + 4480) :
    groups.store.Body.bytes_loop1 ⟨0#usize, e⟩ w v a ⦃ r => Mldsa.Written r.val v.val a.val (packed 20 7 X) ⦄ := by
  have := v.property
  have lw : w.val.length = 7 := hw.1
  unfold groups.store.Body.bytes_loop1
  refine index_loop _ (fun k (y : alloc.vec.Vec Poly × alloc.vec.Vec U8) => y.1 = w ∧ Mldsa.Written y.2.val v.val a.val (packed 20 k X))
    _ _ _ _ (by simp) ⟨rfl, (show packed 20 0 X = [] by simp [packed, polys]) ▸ ⟨by simp, by simp; omega⟩⟩ ?_ ?_
  · rintro l it it' ⟨w', r⟩ hl en ⟨ew, g⟩
    obtain rfl : w = w' := ew.symm
    simp only [groups.store.Body.bytes_loop1.body, en, bind_tc_ok, uncurry_apply_pair, lift, alloc.vec.Vec.deref_mut]
    refine spec_bind (vec_index _ l (by omega)) fun u hu => ?_
    step as ⟨i0, e0⟩
    step as ⟨i1, e1⟩
    refine spec_bind (pack_next (z := r.slice) 20#u32 (by decide) g u (fun c hc => ?_) (fun c hc => hu ▸ hw.at (by omega) hc) i1
      (by simp; omega) (by simp; omega)) fun s hs => (spec_ok _).2 ⟨_, rfl, rfl, hs⟩
    have := hX (256 * l.val + c) (by omega)
    rw [← hw.at (by omega) hc, ← hu] at this
    exact_mod_cast this
  · rintro it it' ⟨_, r⟩ en ⟨_, g⟩
    simp only [groups.store.Body.bytes_loop1.body, en, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, he ▸ g⟩
theorem body_bytes (hc : IsClass c ρ) {v b} (i : Usize) (hi : i.val < ρ.N) (h : IsBody v ρ i.val b) :
    groups.store.Body.bytes v c i ⦃ r => bytes r.val = b.take (storeLen ρ - 48) ⦄ := by
  have := @usize_big
  have g : ρ.N ≤ 25 ∧ seeds ρ ≤ 10626 ∧ ρ.l = 7 := by have := hc.three.nums; omega
  have len : storeLen ρ = 32 * (ρ.N + seeds ρ) + 4592 := by unfold storeLen; omega
  have hb := h.len
  unfold groups.store.Body.bytes
  refine spec_bind (size_spec hc) fun n _ => spec_bind (body_keys hc.three i n hi h) fun o ho => ?_
  simp only [whole_index, bind_tc_ok]
  refine spec_bind (extend_bytes ho (arr_bytes h.own) (by simp [part]; omega)) fun o1 h1 => ?_
  rw [take_part, show 32 * (ρ.N - 1) + 32 = 32 * ρ.N by omega] at h1
  refine spec_bind (join_seeds (by omega) _ h.shared o1 h1) fun o2 h2 => spec_bind (class_l hc) fun l hl => ?_
  have l2 : o2.len.val = 32 * (ρ.N + seeds ρ) := by rw [vec_len_val, length_of h2, List.length_take]; omega
  step as ⟨i4, e4⟩
  step as ⟨i5, e5⟩
  step as ⟨o3, h3⟩
  have l2' : o2.val.length = 32 * (ρ.N + seeds ρ) := by simpa using l2
  obtain ⟨z, h3, lz⟩ : ∃ z, o3.val = o2.val ++ z ∧ z.length = 4480 :=
    ⟨List.replicate (i5.val - o2.val.length) 0#u8, by rw [h3, List.resize, if_pos (by omega), List.take_of_length_le (by omega)],
      by rw [List.length_replicate]; omega⟩
  refine spec_bind (class_l hc) fun l' hl' => spec_bind (pack_share _ l' hl' _ h.share (fun p _ => (unpacked_range 20 _ p).2) o3
    (by rw [h3, l2, List.length_append, l2', lz])) fun o4 h4 => ?_
  have h4 : bytes o4.val = b.take (storeLen ρ - 112) := by
    rw [h4.1, packed_unpacked (by norm_num) _ _ (by simp; omega), h3, bytes_append, h2, l2, List.take_append_of_le_length (by simp; omega),
      List.take_take, min_self, List.drop_of_length_le (l := _ ++ _) (by simp; omega), List.append_nil, ← List.take_add]
    congr 1; omega
  refine spec_bind (extend_bytes h4 (arr_bytes h.drawn) (by simp [part]; omega)) fun o5 h5 => (spec_ok _).2 ?_
  rw [h5, take_part, show storeLen ρ - 112 + 64 = storeLen ρ - 48 by omega]
theorem tag_spec (n : Array U8 64#usize) (i : Usize) (hi : i.val < 32) (b : Slice U8) (hb : b.length ≤ 2 ^ 20) :
    groups.store.tag n i b ⦃ r => bytes r.val = first (Hx "store" [bytes n.val, le 2 i.val, bytes b.val]) 32 ⦄ := by
  unfold groups.store.tag
  simp only [lift, bind_tc_ok]
  refine spec_bind (hx_spec _ "store" (by rw [Array.val_to_slice]; decide) (by simp)) fun x0 a0 => spec_bind (a0.part _ (by simp)) fun x1 a1 =>
    spec_bind (a1.part _ (by simp)) fun x2 a2 => spec_bind (a2.part b (by omega)) fun x3 a3 => spec_mono (a3.secret _) fun r hr => ?_
  simpa [le_two i (by omega)] using hr
theorem zero_spec (x : U32) (h : x.val < 2 ^ 31) : groups.store.zero x ⦃ r => (r.val = 0 ↔ x.val ≠ 0) ⦄ := by
  unfold groups.store.zero
  simp only [lift, bind_tc_ok]
  step as ⟨r, hr, _⟩
  rw [hr, show core.num.U32.wrapping_sub x 1#u32 = UScalar.wrapping_sub x 1#u32 from rfl, Scalar.top_of_sub (k := 31) rfl h (by decide)]
  split_ifs with c <;> simp at c ⊢ <;> omega
theorem unfit_spec (x : Poly) (h : Under (2 ^ 20) x) :
    groups.store.unfit x ⦃ r => r.val = 0 ↔ (∀ c < 256, (x.val[c]!).val < prime) ∧ ∃ c < 256, (x.val[c]!).val ≠ 0 ⦄ := by
  have e : prime = 1048573 := rfl
  unfold groups.store.unfit groups.store.unfit_loop
  refine spec_bind (index_loop _ (fun k (y : U32 × U32) => (y.1.val = 0 ↔ ∀ c < k, (x.val[c]!).val < prime) ∧
    (y.2.val = 0 ↔ ∀ c < k, (x.val[c]!).val = 0) ∧ y.2.val < 2 ^ 20) (fun y : U32 × U32 => (y.1.val = 0 ↔ ∀ c < 256, (x.val[c]!).val < prime) ∧
    (y.2.val = 0 ↔ ∀ c < 256, (x.val[c]!).val = 0) ∧ y.2.val < 2 ^ 20) _ _ _ (by simp) (by simp) ?_ ?_) fun ⟨o, a⟩ ⟨h1, h2, h3⟩ => ?_
  · rintro c it it' ⟨o, a⟩ hc en ⟨h1, h2, h3⟩
    have hc : c.val < 256 := hc
    have u := h c.val hc
    simp only [groups.store.unfit_loop.body, en, bind_tc_ok, uncurry_apply_pair, lift]
    refine spec_bind (array_index x c hc) fun i hi => ?_
    step as ⟨i1, e1, _⟩
    refine spec_bind (array_index x c hc) fun i2 e2 => ?_
    step as ⟨i4, e4, _⟩
    refine spec_bind (array_index x c hc) fun i6 e6 => (spec_ok _).2 ⟨_, rfl, ?_, ?_, ?_⟩
    · rw [core.num.U32.wrapping_add_val_eq, Scalar.size_eq, e2, show (3#u32).val = 3 from rfl, show UScalarTy.U32.numBits = 32 from rfl,
        Nat.mod_eq_of_lt (by omega)] at e4
      rw [hi] at e1
      simp only [UScalar.val_or, Nat.or_eq_zero_iff, h1, Nat.forall_lt_succ_right, e1, e4, Nat.shiftRight_eq_div_pow]
      exact and_congr_right fun _ => by simp; omega
    · simp only [UScalar.val_or, Nat.or_eq_zero_iff, h2, Nat.forall_lt_succ_right, e6]
    · rw [UScalar.val_or]; exact Nat.or_lt_two_pow h3 (e6 ▸ u)
  · rintro it it' ⟨o, a⟩ en g
    simp only [groups.store.unfit_loop.body, en, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, g⟩
  refine spec_bind (zero_spec a (by dsimp only at h3; omega)) fun z hz => (spec_ok _).2 ?_
  rw [UScalar.val_or, Nat.or_eq_zero_iff, h1, hz, Ne, h2]; simp
theorem equal_spec (a b : Array U8 32#usize) : groups.store.equal a b ⦃ r => (r.val = 0 ↔ a.val ≠ b.val) ⦄ := by
  unfold groups.store.equal groups.store.equal_loop
  refine spec_bind (index_loop _ (fun k (d : U8) => d.val = 0 ↔ ∀ j < k, a.val[j]! = b.val[j]!)
    (fun d : U8 => d.val = 0 ↔ ∀ j < 32, a.val[j]! = b.val[j]!) _ _ _ (by simp) (by simp) ?_ ?_) fun d hd => ?_
  · intro i it it' d hi en h
    simp only [groups.store.equal_loop.body, en, bind_tc_ok, uncurry_apply_pair, lift]
    refine spec_bind (array_index a i hi) fun x hx => spec_bind (array_index b i hi) fun y hy => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [UScalar.val_or, UScalar.val_xor, Nat.or_eq_zero_iff, Nat.xor_eq_zero_iff, h, Nat.forall_lt_succ_right, ← hx, ← hy]
    exact and_congr_right fun _ => ⟨fun e => UScalar.eq_of_val_eq e, fun e => e ▸ rfl⟩
  · intro it it' d en h
    simp only [groups.store.equal_loop.body, en, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
  simp only [lift, bind_tc_ok]
  have : d.val < 256 := (byte d).isLt
  refine spec_mono (zero_spec _ (show d.val < _ by omega)) fun r hr => hr.trans (not_congr (hd.trans ⟨fun q => ext_get (by simp) (by simpa using q),
    fun q j _ => by rw [q]⟩))
theorem repeated_spec (keys : Slice (Array U8 32#usize)) (j : Usize) (hj : j.val < keys.val.length) :
    groups.store.repeated keys j ⦃ r => (r.val = 0 ↔ ∀ l < j.val, (keys.val[j.val]!).val ≠ (keys.val[l]!).val) ⦄ := by
  unfold groups.store.repeated groups.store.repeated_loop
  refine index_loop _ (fun k (r : U32) => r.val = 0 ↔ ∀ l < k, (keys.val[j.val]!).val ≠ (keys.val[l]!).val) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro l it it' r hl en h
    simp only [groups.store.repeated_loop.body, en, bind_tc_ok, uncurry_apply_pair, lift]
    refine spec_bind (slice_index keys j hj) fun a ha => spec_bind (slice_index keys l (by omega)) fun b hb =>
      spec_bind (equal_spec a b) fun z hz => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [UScalar.val_or, Nat.or_eq_zero_iff, h, hz, Nat.forall_lt_succ_right, ha, hb]
  · intro it it' r en h
    simp only [groups.store.repeated_loop.body, en, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
omit [rime_earned.Ext] in
theorem apart_iff {N i : ℕ} (hi : i < N) (P : ℕ → Bytes) (z : Bytes) :
    (∀ j < N, ∀ l < j, (if j = i then z else P (spot i j)) ≠ if l = i then z else P (spot i l)) ↔ ∀ a < N - 1, P a ≠ z ∧ ∀ a' < a, P a ≠ P a' := by
  have up (a : ℕ) : ∃ j, j ≠ i ∧ spot i j = a ∧ j = if a < i then a else a + 1 := ⟨_, by split_ifs <;> omega, by unfold spot; split_ifs <;> omega, rfl⟩
  refine ⟨fun h a ha => ?_, fun h j hj l hl => ?_⟩
  · obtain ⟨j, j1, j2, j3⟩ := up a
    refine ⟨?_, fun a' ha' => ?_⟩
    · by_cases c : j < i
      · simpa [j1, j2] using (h i hi j c).symm
      · simpa [j1, j2] using h j (by split_ifs at j3 <;> omega) i (by omega)
    · obtain ⟨l, l1, l2, l3⟩ := up a'
      simpa [j1, j2, l1, l2] using h j (by split_ifs at j3 <;> omega) l (by split_ifs at j3 l3 <;> omega)
  · split_ifs with c d d
    · omega
    · exact (h _ (by unfold spot; split_ifs <;> omega)).1.symm
    · exact (h _ (by unfold spot; split_ifs <;> omega)).1
    · exact (h _ (by unfold spot; split_ifs <;> omega)).2 _ (by unfold spot; split_ifs <;> omega)
theorem fit_spec (h3 : Three ρ) {v i b} (hi : i < ρ.N) (h : IsBody v ρ i b) : groups.store.fit v ⦃ r => r = true ↔ Fit ρ b ⦄ := by
  have g : ρ.l = 7 := h3.nums.2.1
  obtain ⟨p1, p2⟩ := of_map h.pairs
  have ls : v.share.val.length = 7 := h.share.1
  unfold groups.store.fit groups.store.fit_loop0 groups.store.fit_loop1 Fit
  rw [g, ← apart_iff hi (fun a => part b (32 * a) 32)]
  generalize hX : unpacked 20 (b.drop (32 * (ρ.N + seeds ρ))) = X
  have hs : Words 7 v.share.val X := hX ▸ h.share
  refine spec_bind (index_loop _ (fun k (r : U32) => r.val = 0 ↔ ∀ l < k, (∀ c < 256, X (256 * l + c) < prime) ∧ ∃ c < 256, X (256 * l + c) ≠ 0)
    (fun r : U32 => r.val = 0 ↔ ∀ l < 7, (∀ c < 256, X (256 * l + c) < prime) ∧ ∃ c < 256, X (256 * l + c) ≠ 0) _ _ _ (by simp) (by simp) ?_ ?_)
    fun bad hb => spec_bind (index_loop _ (fun k (r : U32) => r.val = 0 ↔ bad.val = 0 ∧ ∀ j < k, ∀ l < j, (v.pairs.val[j]!).val ≠ (v.pairs.val[l]!).val)
    (fun r : U32 => r.val = 0 ↔ bad.val = 0 ∧ ∀ j < ρ.N, ∀ l < j, (v.pairs.val[j]!).val ≠ (v.pairs.val[l]!).val) _ _ _ (by simp) (by simp) ?_ ?_)
    fun bad' hb' => ?_
  · intro l it it' r hl en e
    have hl : l.val < 7 := by simpa [ls] using hl
    simp only [groups.store.fit_loop0.body, en, bind_tc_ok, uncurry_apply_pair, lift]
    refine spec_bind (vec_index _ l (by omega)) fun a ha => spec_bind (unfit_spec a fun c hc => ?_) fun z hz => (spec_ok _).2 ⟨_, rfl, ?_⟩
    · have := (unpacked_range 20 (b.drop (32 * (ρ.N + seeds ρ))) (256 * l.val + c)).2
      rw [hX, ← hs.at hl hc, ← ha] at this
      exact_mod_cast this
    · rw [UScalar.val_or, Nat.or_eq_zero_iff, e, hz, Nat.forall_lt_succ_right (n := l.val), ha]
      refine and_congr_right fun _ => and_congr (forall₂_congr fun c hc => ?_) (exists_congr fun c => and_congr_right fun hc => ?_) <;>
        rw [← hs.at hl hc] <;> norm_cast
  · intro it it' r en e
    simp only [groups.store.fit_loop0.body, en, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by simpa [ls] using e⟩
  · intro j it it' r hj en e
    simp only [groups.store.fit_loop1.body, en, bind_tc_ok, uncurry_apply_pair, lift]
    refine spec_bind (repeated_spec _ j (by simpa using hj)) fun z hz => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [UScalar.val_or, Nat.or_eq_zero_iff, e, hz, Nat.forall_lt_succ_right, deref_val, and_assoc]
  · intro it it' r en e
    simp only [groups.store.fit_loop1.body, en, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by simpa only [vec_len_val, p1] using e⟩
  simp only [core.hint.black_box, ct.open, bind_tc_ok, spec_ok, decide_eq_true_iff, UScalar.eq_equiv]
  refine hb'.trans (and_congr hb (forall₂_congr fun j hj => forall₂_congr fun l hl => ?_))
  rw [← p2 j hj, ← p2 l (by omega), Ne, Ne, bytes_inj]
end Refine.RimeEarned.Groups
