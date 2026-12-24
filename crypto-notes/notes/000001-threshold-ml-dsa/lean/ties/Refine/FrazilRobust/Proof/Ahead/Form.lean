import Refine.FrazilRobust.Proof.Ahead.Draw
/-! # Descriptions and planes of all nonces -/
noncomputable section
namespace Refine.FrazilRobust.Proof.Ahead
open Aeneas Aeneas.Std Aeneas.Std.WP Result frazil_robust Refine.SeedEngine Refine.Frazil Classical
open Rust hiding vec
open frazil.profile (Profile)
open frazil.key (Group Share)
open seed_engine (Abort)
open seed_engine.keys (Keys Terms)
open seed_engine.run (Run)
open seed_engine.run.firm (Phase)
open Common (Bytes)
open Refine.SeedEngine.Large (P)
open frazil_robust.holder (Holder)
open frazil_robust.ahead (Ahead Nonce)
open frazil_robust.batch (Layout Opening)
open Refine.Frazil.Script (word vec)
open Refine.Frazil.Batch (at_vec at_slice numbers wide_spec passed_on planes_length planes_lt)

/-- The m planes of len lanes from lane a on. -/
def cutOut (m : ℕ) (v : List U64) (a len : ℕ) : List U64 := (List.range m).flatMap fun c => (v.drop (v.length / m * c + a)).take len
theorem cutOut_length {m c a len} {v : List U64} (hm : 0 < m) (hv : v.length = m * c) (h : a + len ≤ c) : (cutOut m v a len).length = m * len := by
  rw [cutOut, List.length_flatMap, List.map_congr_left (g := fun _ => len) fun i hi => ?_]
  · simp
  · have := Nat.mul_le_mul_right c (Nat.succ_le_of_lt (List.mem_range.1 hi))
    rw [Nat.succ_mul] at this
    rw [List.length_take, List.length_drop, hv, Nat.mul_div_cancel_left _ hm, Nat.mul_comm c]; omega
theorem lanes_spec (x : Slice U64) (m a len : Usize) {c} (hm : 0 < m.val ∧ m.val ≤ 8) (hx : x.val.length = m.val * c) (h : a.val + len.val ≤ c)
    (hc : c ≤ 2 ^ 20) : ahead.lanes x m a len ⦃ v => v.val = cutOut m.val x.val a.val len.val ⦄ := by
  have := usize_big
  have : m.val * len.val ≤ 8 * 2 ^ 20 := Nat.mul_le_mul hm.2 (by omega)
  have : m.val * c ≤ 8 * 2 ^ 20 := Nat.mul_le_mul hm.2 hc
  have e : x.val.length / m.val = c := by rw [hx, Nat.mul_div_cancel_left _ hm.1]
  unfold ahead.lanes ahead.lanes_loop
  step as ⟨n, hn⟩
  refine index_loop _ (fun k (v : alloc.vec.Vec U64) => v.val = (List.range k).flatMap (fun i => (x.val.drop (c * i + a.val)).take len.val) ∧
    v.val.length ≤ k * 2 ^ 20) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' v hi en ⟨hv, l⟩
    have : c * i.val + c ≤ m.val * c := by rw [← Nat.mul_succ, Nat.mul_comm]; exact Nat.mul_le_mul_right _ hi
    simp only [ahead.lanes_loop.body, en, bind_tc_ok, uncurry_apply_pair]
    step as ⟨i1, h1⟩
    have h1 : i1.val = c := by rw [h1, ← e]; simp
    step as ⟨i2, h2⟩
    rw [h1] at h2
    step as ⟨i3, h3⟩
    step as ⟨s, hs, ls⟩
    have ls : s.val.length = x.val.length - i3.val := ls
    have hl : len.val ≤ s.val.length := by omega
    step as ⟨s1, hs1, ls1⟩
    have ls1 : s1.val.length = len.val := ls1
    refine spec_bind (extend_spec' core.clone.CloneU64 (fun _ => rfl) v s1 (by omega)) fun o ho => (spec_ok _).2 ⟨_, rfl, ?_, ?_⟩
    · rw [ho, hv, List.range_succ, List.flatMap_append, List.flatMap_singleton, hs1, hs, h3, h2]; simp [List.slice]
    · rw [ho, List.length_append]; omega
  · rintro it it' v en ⟨hv, -⟩
    simp only [ahead.lanes_loop.body, en, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, by rw [hv, cutOut, e]⟩

variable [X : Ext] [L : Laws]
omit X L in
theorem read_spec (r : Run) (reads : Slice (Usize × Usize × Usize)) (m : Usize) (hm : 0 < m.val ∧ m.val ≤ 8) (hl : reads.val.length ≤ 64)
    (h : ∀ w ∈ reads.val, ∃ c ≤ 2 ^ 20, HasWide r m.val c w.1 ∧ w.2.1.val + w.2.2.val ≤ c) :
    ahead.read r reads m ⦃ ρ => ρ.val.map (·.val) = reads.val.map fun w => cutOut m.val (numbers r.store.points w.1) w.2.1.val w.2.2.val ⦄ := by
  unfold ahead.read ahead.read_loop
  refine index_loop _ (fun k (v : alloc.vec.Vec (alloc.vec.Vec U64)) => v.val.map (·.val) =
    (reads.val.take k).map fun w => cutOut m.val (numbers r.store.points w.1) w.2.1.val w.2.2.val) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' v hi en hv
    have hi : i.val < reads.val.length := by simpa using hi
    have l : v.val.length < 2 ^ 31 := by have := congrArg List.length hv; simp at this; omega
    obtain ⟨c, hc, w, fit⟩ := h _ (List.getElem_mem hi)
    simp only [ahead.read_loop.body, en, bind_tc_ok, uncurry_apply_pair, at_slice reads i hi]
    refine spec_bind (wide_spec r _ w.1) fun s hs => spec_bind (lanes_spec s m _ _ hm (hs ▸ w.2) fit hc) fun u hu => ?_
    rw [push_eq v u l, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [toVec_val (by simp; omega), Batch.take_next _ hi, List.map_append, List.map_append, hv]; simp [hu, hs]⟩
  · rintro it it' v en hv
    simp only [ahead.read_loop.body, en, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, by simpa using hv⟩

/-- Nonce y with its description and its planes. -/
def describedAs (r : Run) (Y : Layout) (s : items.Source) (m : ℕ) (n : Nonce) (y : ℕ) : Nonce :=
  let text := description (heardIn r.store.publics) s Y y
  { n with described := bytesOf text
           x := ⟨wordsOf (nonceFrom m text ((drawnFor s Y y).map fun w => cutOut m (numbers r.store.points (word w.1)) w.2.1 w.2.2))⟩ }
/-- The replies and the drawn wires that descriptions and nonces read are in. -/
def Lifts (r : Run) (Y : Layout) (s : items.Source) (m : ℕ) : Prop := Replied s Y r.store.publics.val.length (heardIn r.store.publics) ∧
  ∀ k < Y.nonces.val.length, ∀ a < 2, ∀ l ∈ liftsOf Y k a, HasWide r m (places a * inSlotOf s.order.attempts.val s.slots.val k) l.drawn
def Full (m : ℕ) (n : Nonce) : Prop := Sized (m * 2816) (2 ^ 17) n.x.val.val ∧ n.described.val.length = 30752

omit X L in
theorem drawn_fits {r Y s m p} (N : Counts p s) (S : Shaped s Y) (D : Lifts r Y s m) {y} (hy : y < s.order.attempts.val) :
    (drawnFor s Y y).length = 11 ∧ ∀ w ∈ (drawnFor s Y y).zipIdx, (w.1.2.2 = if w.2 < 5 then 1280 else 1536) ∧
      ∃ c ≤ 2 ^ 20, HasWide r m c (word w.1.1) ∧ w.1.2.1 + w.1.2.2 ≤ c := by
  have := N.attempts
  have k : slotOf s y < Y.nonces.val.length := S.slots.1 ▸ lt_min (Nat.mod_lt _ N.slots.1) ((Nat.mod_le ..).trans_lt hy)
  have l0 := (S.nonces _ k 0 (by omega)).1
  have l1 := (S.nonces _ k 1 (by omega)).1
  have fit (a) (ha : a < 2) (l) (hl : l ∈ liftsOf Y (slotOf s y) a) :
      ∃ c ≤ 2 ^ 20, HasWide r m c (word l.drawn.val) ∧ places a * (y / s.slots.val) + places a ≤ c := by
    have := slot_le s.order.attempts.val s.slots.val (slotOf s y) N.slots.1
    have := Nat.mul_le_mul (Frazil.Proof.places_le a).2 (this.trans N.attempts)
    exact ⟨_, this.trans (by norm_num), by rw [word_self]; exact D.2 _ k a ha l hl, Nat.mul_le_mul_left _ (in_slot N.slots.1 hy)⟩
  simp only [drawnFor, List.range_succ, List.range_zero, List.nil_append, List.flatMap_append, List.flatMap_singleton]
  refine ⟨by simp [l0, l1], fun w hw => ?_⟩
  rw [List.zipIdx_append, List.mem_append, List.zipIdx_map, List.zipIdx_map] at hw
  obtain hw | hw := hw <;> obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hw <;> have c := List.mem_zipIdx hl
  · exact ⟨by simp [places]; omega, fit 0 (by omega) _ (List.fst_mem_of_mem_zipIdx hl)⟩
  · exact ⟨by simp [places] at c ⊢; omega, fit 1 (by omega) _ (List.fst_mem_of_mem_zipIdx hl)⟩

theorem form_one_spec (W : Words64) {g t} {A : Ahead} (R : Row g.profile t) (S : IsSource g A.source) (m : Usize) (hm : m.val = deg g.profile) (r : Run) {Y}
    (H : Shaped A.source Y) (D : Lifts r Y A.source m.val) (a : Usize) (ha : a.val < A.source.order.attempts.val) {n} (hn : A.nonces.val[a.val]? = some (some n)) :
    Ahead.form_one A m (r, Y) a ⦃ res A' => res = .Ok () ∧ A' = { A with nonces := A.nonces.set a (some (describedAs r Y A.source m.val n a.val)) } ∧
      Full m.val (describedAs r Y A.source m.val n a.val) ⦄ := by
  have N := counts_of W R.robust S
  have := R.m
  obtain ⟨hi, hn⟩ := List.getElem?_eq_some_iff.1 hn
  obtain ⟨len, fit⟩ := drawn_fits N H D ha
  obtain ⟨reads, told⟩ := ((L.describes W _ _ r _ _ g _ (L.hearing.1 r) R.robust S a).1 Y H).1 ha
  unfold Ahead.form_one ahead.describe
  simp only [uncurry_apply_pair, at_mut _ a hi, hn, bind_tc_ok]
  refine spec_bind reads fun v hv => ?_
  have lv : v.val.length = 11 := by simpa [len] using congrArg List.length hv
  refine spec_bind (read_spec r v.deref m (by omega) (by simp [lv]) fun w hw => ?_) fun ρ hρ => ?_
  · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 (show (w.1.val, w.2.1.val, w.2.2.val) ∈ _ from hv ▸ List.mem_map_of_mem (by simpa using hw))
    simpa using (fit (_, i) (List.mk_mem_zipIdx_iff_getElem?.2 hi)).2
  have eρ : ρ.val.map (·.val) = (drawnFor A.source Y a.val).map fun w => cutOut m.val (numbers r.store.points (word w.1)) w.2.1 w.2.2 := by
    rw [hρ, ← hv]; simp
  rw [bind_assoc]
  refine spec_bind (told D.1) fun text ⟨et, lt⟩ => ?_
  rw [bind_assoc]
  refine spec_bind ((L.nonces W).2 m text.deref ρ.deref (hm ▸ R.degree) fun u hu => ?_) fun x hx => ?_
  · have hu : ρ.val[u.2]? = some u.1 := by simpa using List.mk_mem_zipIdx_iff_getElem?.1 hu
    have := congrArg (·[u.2]?) eρ
    simp only [List.getElem?_map, hu, Option.map_some] at this
    obtain ⟨w, hw, e⟩ := Option.map_eq_some_iff.1 this.symm
    obtain ⟨e', c, -, h1, h2⟩ := fit (w, u.2) (List.mk_mem_zipIdx_iff_getElem?.2 hw)
    rw [← e, cutOut_length (by omega) h1.2 h2, e']
  rw [if_pos ⟨by simpa using lt, by simpa [len] using congrArg List.length eρ⟩] at hx
  obtain ⟨x, rfl, hx⟩ := hx
  rw [deref_val, deref_val, eρ, et] at hx
  simp only [go_on, bind_tc_ok, uncurry_apply_pair, wipe_eq (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes))
    fun v => ⟨_, wipe_eq (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes) (fun _ => ⟨_, rfl⟩) v⟩]
  have e : describedAs r Y A.source m.val n a.val = { n with x := x, described := text } := by
    simp only [describedAs, nonceFrom, wordsOf_of hx, bytesOf_of et]
  rw [e]
  exact (spec_ok _).2 ⟨rfl, rfl, sized_of (hx ▸ ⟨planes_length .., planes_lt (hm ▸ R.degree) (by omega) _⟩), lt⟩

theorem form_spec (W : Words64) {g t} {A : Ahead} (R : Row g.profile t) (S : IsSource g A.source) (m : Usize) (hm : m.val = deg g.profile) (r : Run) {Y}
    (H : Shaped A.source Y) (D : Lifts r Y A.source m.val) {l : List Nonce} (hl : A.nonces.val = l.map some) (ll : l.length = A.source.order.attempts.val) :
    Ahead.form A m r Y ⦃ res A' => res = .Ok () ∧ A' = { A with nonces := vec (l.zipIdx.map fun x => some (describedAs r Y A.source m.val x.1 x.2)) } ∧
      ∀ x ∈ l.zipIdx, Full m.val (describedAs r Y A.source m.val x.1 x.2) ⦄ := by
  have len : A.nonces.val.length = l.length := by simp [hl]
  unfold Ahead.form Ahead.form_loop
  refine write_loop _ (fun x : Ahead × Res Unit => x.1.nonces.val) (fun _ x => x.2 = .Ok () ∧ x.1 = { A with nonces := x.1.nonces })
    (fun j v => ∀ n ∈ l[j]?, v = some (describedAs r Y A.source m.val n j) ∧ Full m.val (describedAs r Y A.source m.val n j)) _ _ _ (by simp) ⟨rfl, rfl⟩ ?_ ?_
  · rintro i it it' ⟨A', _⟩ hi en ⟨rfl, e⟩ l' at'
    have hi : i.val < l.length := by simpa [len] using hi
    dsimp only at e l' at'
    have s : A'.source = A.source := by rw [e]
    simp only [Ahead.form_loop.body, en, bind_tc_ok, uncurry_apply_pair, core.result.Result.is_ok, if_true]
    refine spec_bind (form_one_spec W R (s ▸ S) m hm r (s ▸ H) (s ▸ D) i (by rw [s]; omega) (n := l[i.val]) ?_) fun ⟨_, _⟩ ⟨h1, h2, h3⟩ => ?_
    · rw [List.getElem?_eq_getElem (by omega), ← getElem!_pos, at', hl]; simp [hi]
    · rw [s] at h2 h3
      exact (spec_ok _).2 ⟨_, _, rfl, ⟨h1, by rw [h2, e]⟩, by rw [h2]; exact alloc.vec.Vec.set_val_eq .., by simpa [hi] using h3⟩
  · rintro it it' ⟨A', _⟩ en ⟨rfl, e⟩ l' p
    dsimp only at e l' p
    simp only [alloc.vec.Vec.len_val, alloc.vec.Vec.length, len] at p
    simp only [Ahead.form_loop.body, en, bind_tc_ok, uncurry_apply_pair]
    refine (spec_ok _).2 ⟨_, rfl, rfl, ?_, fun x hx => ?_⟩
    · rw [e]; congr 1
      refine toVec_of (List.ext_getElem (by simp [l', len]) fun j h1 h2 => ?_)
      rw [← getElem!_pos, (p j (by omega) l[j] (by simp)).1]; simp
    · have := List.mk_mem_zipIdx_iff_getElem?.1 hx
      exact (p _ (List.getElem?_eq_some_iff.1 this).1 _ this).2

end Refine.FrazilRobust.Proof.Ahead
