import Refine.RimeEarned.Proof.Groups.Record
import Refine.RimeEarned.Proof.Groups.Body
import Refine.RimeEarned.Proof.Groups.Rests
import Refine.RimeEarned.Proof.Groups.Shamir
import Refine.RimeEarned.Proof.Groups.Tools
import Refine.RimeEarned.Proof.Test
import Refine.RimeEarned.Statement.Signer
/-! # The tests and the load of a store -/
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
variable {x : groups.record.Record} {y : Record}
theorem tag_val : groups.store.TAG.val = 32 := by unfold groups.store.TAG; rfl
theorem name_val : groups.store.NAME.val = 16 := by unfold groups.store.NAME; rfl
theorem seal_val : groups.store.SEAL.val = 32 := by unfold groups.store.SEAL; rfl
theorem gate_last {γ : Type} {Q : γ → Unit → Prop} {c p : Prop} [Decidable c] {e : Abort} {w : Why} {a : γ} (hc : c ↔ p) (hw : why e = w)
    (hk : p → Q a ()) : (if c then ok (.Ok a) else ok (.Err e) : Result (Res γ)) ⦃ (Gives Q · (need p w)) ⦄ := by
  split_ifs with h
  · rw [need_pos (hc.1 h)]; exact (spec_ok _).2 (hk (hc.1 h))
  · rw [need_neg fun q => h (hc.2 q)]; exact (spec_ok _).2 hw
theorem label_spec (n : Array U8 64#usize) (i : Usize) (hi : i.val < 32) :
    groups.store.label n i ⦃ r => bytes r.val = (bytes n.val).take 14 ++ le 2 i.val ⦄ := by
  have := name_val
  unfold groups.store.label
  step as ⟨e, he⟩
  refine spec_bind (slice_to (s := n.to_slice) (arr_bytes rfl) e (by simp; omega)) fun s hs => ?_
  simp only [lift, bind_tc_ok]
  rw [show e.val = 14 by omega] at hs
  exact join_bytes hs (arr_bytes (le_two i (by omega))) (by simp)
omit [rime_earned.Ext] in
theorem storeLen_ge (ρ : Row) : 32 * (ρ.N + seeds ρ) + 640 * ρ.l + 112 = storeLen ρ := by rw [storeLen]
theorem store_read (h : IsRecord x y) (i : Usize) (b : Slice U8) : groups.store.read x i b
    ⦃ (Gives (fun v _ => IsBody v y.d.ρ i.val (bytes b.val)) · (y.test i.val (bytes b.val))) ⦄ := by
  have := tag_val; have := name_val; have := h.cls.three.nums; have := storeLen_ge y.d.ρ; have := usize_big
  unfold groups.store.read Record.test
  refine spec_bind (record_name h) fun n hn => spec_bind (class_n h.cls) fun n1 h1 => ?_
  split_ifs with c
  · have c : n1.val ≤ i.val := c
    dsimp only; rw [need_neg fun q => by omega]; exact (spec_ok _).2 rfl
  have c : ¬ n1.val ≤ i.val := c
  refine spec_bind (size_spec h.cls) fun z ⟨hz, hz'⟩ => gate (by rw [ne_len, hz]; simp; omega) rfl fun ⟨hi, hl⟩ => ?_
  have hl' : b.val.length = storeLen y.d.ρ := by simpa using hl
  step as ⟨i5, h5⟩
  step as ⟨e, he⟩
  step as ⟨i6, h6⟩
  have he : e.val = storeLen y.d.ρ - 48 := by simp at h5; omega
  rw [← he]
  refine spec_bind (slice_from rfl i6 (by omega)) fun s hs => spec_bind (label_spec n i (by omega)) fun v hv =>
    spec_bind (same_bytes hs (deref_bytes hv)) fun b1 g1 => gate' (by rw [g1, h6, hn, tag_val]; rfl) rfl fun _ => ?_
  refine spec_bind (slice_to rfl e (by omega)) fun s2 h2 => ?_
  refine spec_bind (tag_spec n i (by omega) s2 (by rw [Slice.length, length_of h2]; simp; omega)) fun w hw => ?_
  simp only [whole_index, bind_tc_ok]
  step as ⟨i7, h7⟩
  refine spec_bind (slice_part rfl e i7 (n := 32) (by omega) (by omega)) fun s4 h4 => spec_bind (same_bytes (arr_bytes hw) h4) fun b2 g2 =>
    gate' (by rw [g2, h2, hn, eq_comm]; rfl) rfl fun _ => ?_
  exact spec_bind (body_read h.cls i hi b hl') fun v hv => spec_bind (fit_spec h.cls.three hi hv) fun b3 g3 => gate_last g3 rfl fun _ => hv
omit [rime_earned.Ext] in
theorem need_ok {α : Type} {p : Prop} {w : Why} {g : Unit → Except Why α} {a : α} (h : (need p w >>= g) = .ok a) : p ∧ g () = .ok a := by
  by_cases c : p
  · rw [need_pos c] at h; exact ⟨c, h⟩
  · rw [need_neg c] at h; cases h
omit [rime_earned.Ext] in
theorem test_ok {i b u} (h : y.test i b = .ok u) : (i < y.d.ρ.N ∧ b.length = storeLen y.d.ρ) ∧
    part b (storeLen y.d.ρ - 48) 32 = y.tag i (b.take (storeLen y.d.ρ - 48)) ∧ Fit y.d.ρ b := by
  obtain ⟨h1, h⟩ := need_ok h
  obtain ⟨-, h⟩ := need_ok h
  obtain ⟨h3, h⟩ := need_ok h
  exact ⟨h1, h3, by by_contra c; cases (need_neg c).symm.trans h⟩
theorem knows_of {s v} {i : Usize} {b} (hs : IsSource s y.d.ρ y.sid y.salt) (hi : i.val < y.d.ρ.N) (hv : IsBody v y.d.ρ i.val b) :
    Knows s i v.seeds (y.held i.val b) := by
  have h3 := hs.cls.three
  have sz : ∀ n ∈ [19, 25], ∀ i < n, size (all n ^^^ 2 ^ i) = n - 1 := by decide +kernel
  have nd : (holding y.d.ρ (2 ^ i.val)).Nodup := (ordered_nodup ..).filter _
  have ln : (holding y.d.ρ (2 ^ i.val)).length = seeds y.d.ρ := by
    rw [(holding_one h3 hi).1, List.length_map, ordered_length, sz _ (by have := h3.nums; simp; omega) _ hi, seeds]
  refine ⟨hs, ⟨rfl, hi⟩, hv.own, hv.shared.trans (List.ext_getElem (by simp [Record.held, ln]) fun a _ _ => ?_)⟩
  simp only [Record.held, List.getElem_map, List.getElem_range, nd.idxOf_getElem]
/-- All alpha and all weights of a class in memory. -/
def listedOf (c : groups.class.Class) : Bytes := (List.range 9).flatMap (fun z => le 8 (c.alpha.val[z]!).val) ++
  (List.range 54).flatMap fun z => le 8 ((((c.weights.val[z / 27]!).val[z / 3 % 9]!).val[z % 3]!).val % 2 ^ 64).toNat
theorem numbers_spec (c : groups.class.Class) {r} (hr : params.Row.record c.row = ok r) (lr : r.length ≤ 2 ^ 10) :
    groups.class.Class.numbers c ⦃ o => bytes o.val = bytes r.val ++ listedOf c ∧ o.length ≤ 2 ^ 11 ⦄ := by
  unfold groups.class.Class.numbers groups.class.MOST
  rw [hr, bind_tc_ok]
  refine spec_bind (Pₘ := fun o : alloc.vec.Vec U8 => o.length = r.length + 72 ∧
    bytes o.val = bytes r.val ++ (List.range 9).flatMap fun z => le 8 (c.alpha.val[z]!).val) ?_ fun o1 ⟨l1, b1⟩ => ?_
  · unfold groups.class.Class.numbers_loop0
    refine index_loop _ (fun k (o : alloc.vec.Vec U8) => o.length = r.length + 8 * k ∧
      bytes o.val = bytes r.val ++ (List.range k).flatMap fun z => le 8 (c.alpha.val[z]!).val) _ _ _ _ (by simp) ⟨by simp, by simp⟩ ?_ ?_
    · rintro z it it' o hz en ⟨h1, h2⟩
      have hz : z.val < 9 := hz
      simp only [groups.class.Class.numbers_loop0.body, en, bind_tc_ok]
      refine spec_bind (array_index _ z (by simpa)) fun u hu => spec_bind (put_spec o u (by omega)) fun o' ⟨c1, c2⟩ =>
        (spec_ok _).2 ⟨_, rfl, by omega, ?_⟩
      rw [c1, h2, hu, List.range_succ, List.flatMap_append, List.append_assoc, List.flatMap_singleton]
    · rintro it it' o en ⟨h1, h2⟩
      simp only [groups.class.Class.numbers_loop0.body, en, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, h1, h2⟩
  step as ⟨e, he⟩
  unfold groups.class.Class.numbers_loop1
  refine index_loop _ (fun k (o : alloc.vec.Vec U8) => o.length = o1.length + 8 * k ∧ bytes o.val = bytes o1.val ++ (List.range k).flatMap
    fun z => le 8 ((((c.weights.val[z / 27]!).val[z / 3 % 9]!).val[z % 3]!).val % 2 ^ 64).toNat) _ _ _ _ (by simp) ⟨by simp, by simp⟩ ?_ ?_
  · rintro z it it' o hz en ⟨h1, h2⟩
    have hz : z.val < 54 := by omega
    simp only [groups.class.Class.numbers_loop1.body, groups.class.MOST, en, bind_tc_ok, lift]
    step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    step as ⟨i3, hi3⟩
    have e1 : i1.val = z.val / 27 := by rw [hi1, hi]
    refine spec_bind (array_index _ i1 (by simp; omega)) fun _ _ => ?_
    step as ⟨i4, hi4⟩
    refine spec_bind (array_index _ i1 (by simp; omega)) fun w _ => spec_bind (array_index w i3 (by simp; omega)) fun _ _ => ?_
    refine spec_bind (array_index _ i1 (by simp; omega)) fun w1 ew => entry_read w1 i3 i4 (by omega) (by omega) _ fun u eu => ?_
    rw [entry, ew, e1, hi3, hi2, hi4] at eu
    refine spec_bind (put_spec o _ (by omega)) fun o' ⟨c1, c2⟩ => (spec_ok _).2 ⟨_, rfl, by omega, ?_⟩
    rw [c1, h2, List.range_succ, List.flatMap_append, List.append_assoc, IScalar.hcast_val_eq, eu, List.flatMap_singleton]
    rfl
  · rintro it it' o en ⟨h1, h2⟩
    simp only [groups.class.Class.numbers_loop1.body, en, bind_tc_ok]
    rw [show e.val = 54 by omega] at h1 h2
    exact (spec_ok _).2 ⟨_, rfl, by rw [h2, b1, listedOf, List.append_assoc], by omega⟩
/-- Held, where c and r are the records of the row of the class and of the row that the call is given. -/
theorem held_any (C : Laws φ) (st : groups.store.Store) (row) {c r : alloc.vec.Vec U8} (hi : st.i.val < 32)
    (hc : params.Row.record st.source.class.row = ok c) (hr : params.Row.record row = ok r) (lc : c.length ≤ 2 ^ 10) (lr : r.length ≤ 2 ^ 10) :
    groups.store.Store.held st row ⦃ k => bytes k.val = φ.H "held" [bytes st.gid.val, le 2 st.i.val, bytes st.source.sid.val,
      bytes st.source.salt.val, bytes st.own.val, bytes c.val ++ listedOf st.source.class, bytes r.val] 32 ⦄ := by
  have := usize_big
  have lr : r.val.length ≤ 2 ^ 10 := lr
  unfold groups.store.Store.held
  simp only [lift, whole_index, bind_tc_ok]
  refine spec_bind (h_spec _ "held" (by rw [Array.val_to_slice]; decide) (by simp)) fun f0 ⟨h0, l0⟩ => ?_
  refine spec_bind (part_spec h0 _ (by simp [l0]; omega)) fun f1 ⟨h1, l1⟩ => ?_
  refine spec_bind (word_spec h1 _ (by simp [l1, l0]; omega)) fun f2 ⟨h2, l2⟩ => ?_
  refine spec_bind (part_spec h2 _ (by simp [l2, l1, l0]; omega)) fun f3 ⟨h3, l3⟩ => ?_
  refine spec_bind (part_spec h3 _ (by simp [l3, l2, l1, l0]; omega)) fun f4 ⟨h4, l4⟩ => ?_
  refine spec_bind (part_spec h4 _ (by simp [l4, l3, l2, l1, l0]; omega)) fun f5 ⟨h5, l5⟩ => ?_
  refine spec_bind (numbers_spec _ hc lc) fun v ⟨ev, lv⟩ => ?_
  have lv : v.val.length ≤ 2 ^ 11 := lv
  refine spec_bind (part_spec h5 _ (by simp [l5, l4, l3, l2, l1, l0]; omega)) fun f6 ⟨h6, l6⟩ => ?_
  rw [hr, bind_tc_ok]
  refine spec_bind (part_spec h6 _ (by simp [l6, l5, l4, l3, l2, l1, l0]; omega)) fun f7 ⟨h7, _⟩ => ?_
  exact spec_mono (secret_spec C h7 _) fun a e => by rw [e, cast16 _ (by omega), ← ev]; simp [Head.hash]
theorem held_spec (C : Laws φ) (st : groups.store.Store) {row} (hi : st.i.val < 32) (hc : IsRow st.source.class.row ρ) (hr : IsRow row ρ) :
    groups.store.Store.held st row ⦃ k => bytes k.val = φ.H "held" [bytes st.gid.val, le 2 st.i.val, bytes st.source.sid.val,
      bytes st.source.salt.val, bytes st.own.val, ρ.record ++ listedOf st.source.class, ρ.record] 32 ⦄ := by
  obtain ⟨c, ec, bc, lc⟩ := spec_imp_exists (RimeEarned.record_spec hc)
  obtain ⟨r, er, br, lr⟩ := spec_imp_exists (RimeEarned.record_spec hr)
  exact spec_mono (held_any C st row hi ec er lc lr) fun k hk => by rw [hk, bc, br]
/-- What a load leaves in memory, for the store b. -/
structure IsStore (φ : Fns) (st : groups.store.Store) (y : Record) (b : Bytes) : Prop where
  (source : IsSource st.source y.d.ρ y.sid y.salt) (party : st.i.val < y.d.ρ.N) (body : IsBody st.body y.d.ρ st.i.val b)
  (title : bytes st.name.val = y.name) (tag : bytes st.tag.val = y.tag st.i.val (b.take (storeLen y.d.ρ - 48))) (fit : Fit y.d.ρ b)
  (small : storeLen y.d.ρ ≤ 2 ^ 19) (guard : bytes st.seal.val =
    φ.H "held" [bytes st.gid.val, le 2 st.i.val, bytes st.source.sid.val, bytes st.source.salt.val, bytes st.own.val,
      y.d.ρ.record ++ listedOf st.source.class, y.d.ρ.record] 32)
  (owned : bytes st.own.val = φ.H "own" [bytes st.gid.val, le 2 st.i.val, b.take (32 * (y.d.ρ.N - 1))] 32)
variable {st : groups.store.Store} {b : Bytes}
theorem own_key_spec (C : Laws φ) (h3 : Three ρ) (gid) (i : Usize) (hi : i.val < ρ.N) {v} (hv : IsBody v ρ i.val b) :
    groups.store.own_key gid i v ⦃ k => bytes k.val = φ.H "own" [bytes gid.val, le 2 i.val, b.take (32 * (ρ.N - 1))] 32 ⦄ := by
  have nums := h3.nums; have := usize_big
  have lp : v.pairs.val.length = ρ.N := by simpa using congrArg List.length hv.pairs
  unfold groups.store.own_key
  simp only [lift, bind_tc_ok]
  refine spec_bind (h_spec _ "own" (by rw [Array.val_to_slice]; decide) (by simp)) fun f0 ⟨h0, l0⟩ => ?_
  refine spec_bind (part_spec h0 _ (by simp [l0]; omega)) fun f1 ⟨h1, l1⟩ => ?_
  refine spec_bind (word_spec h1 _ (by simp [l1, l0]; omega)) fun f2 ⟨h2, l2⟩ => ?_
  refine spec_bind (Usize.mul_spec (by simp; omega)) fun room _ => ?_
  refine spec_bind (body_keys h3 i room hi hv) fun ks hks => ?_
  have := length_of hks
  refine spec_bind (part_spec h2 _ (by simp [l2, l1, l0] at *; omega)) fun f3 ⟨h3, _⟩ => spec_mono (secret_spec C h3 _) fun own hown => ?_
  rw [hown, cast16 i (by omega), deref_val, hks]; simp [Head.hash]
theorem store_paired (C : Laws φ) (h : IsStore φ st y b) {gx : group.Group} (hg : IsRow gx.row y.d.ρ) (j : U16) (hj : j.val = st.i.val)
    (hn : gx.gid = st.gid) : groups.store.Store.paired st gx j = ok true := by
  have := h.source.cls.three.nums; have := h.party
  suffices k : groups.store.Store.paired st gx j ⦃ r => r = true ⦄ by obtain ⟨_, e, rfl⟩ := spec_imp_exists k; exact e
  obtain ⟨t, et, ht⟩ := spec_imp_exists (same_spec (Array.to_slice st.gid) (Array.to_slice st.gid))
  unfold groups.store.Store.paired groups.store.Store.owns
  simp only [lift, bind_tc_ok, whole_index]
  rw [if_pos ((UScalar.eq_equiv _ _).2 (by simpa using hj)), hn, et]
  simp only [bind_tc_ok, ht.2 rfl, if_true, bind_assoc]
  refine spec_bind (own_key_spec C h.source.cls.three _ _ h.party h.body) fun o ho => ?_
  refine spec_bind (same_bytes (arr_bytes ho) (arr_bytes h.owned)) fun r hr => ?_
  rw [if_pos (hr.2 rfl)]
  exact spec_bind (held_spec C st (by omega) h.source.cls.row hg) fun w1 h1 => spec_mono (same_bytes (arr_bytes h1) (arr_bytes h.guard)) fun r hr => hr.2 rfl
theorem sound_spec (C : Laws φ) (h : IsStore φ st y b) {row} (hg : IsRow row y.d.ρ) : groups.store.Store.sound st row ⦃ r => r = true ⦄ := by
  have := h.source.cls.three.nums; have := h.party; have := h.small
  unfold groups.store.Store.sound
  refine spec_bind (body_bytes h.source.cls _ h.party h.body) fun v hv => ?_
  refine spec_bind (tag_spec st.name st.i (by omega) _ (by rw [Slice.length, deref_val, length_of hv]; simp; omega)) fun w hw => ?_
  simp only [whole_index, bind_tc_ok]
  refine spec_bind (same_bytes (arr_bytes hw) (arr_bytes h.tag)) fun t ht => spec_bind (fit_spec h.source.cls.three h.party h.body) fun f hf => ?_
  rw [if_pos (hf.2 h.fit), if_pos (ht.2 (by rw [deref_val, hv, h.title]; rfl))]
  exact spec_bind (held_spec C st (by omega) h.source.cls.row hg) fun w1 h1 => spec_mono (same_bytes (arr_bytes h1) (arr_bytes h.guard)) fun r hr => hr.2 rfl
theorem store_serves (C : Laws φ) (h : IsStore φ st y b) {gx : group.Group} (hg : IsRow gx.row y.d.ρ) (j : U16) (hj : j.val = st.i.val)
    (hn : gx.gid = st.gid) : groups.store.Store.serves st gx j ⦃ r => r = true ⦄ := by
  unfold groups.store.Store.serves
  simp only [lift, bind_tc_ok]
  rw [if_pos ((UScalar.eq_equiv _ _).2 (by simpa using hj)), hn]
  exact spec_bind (same_spec _ _) fun t ht => by rw [if_pos (ht.2 rfl)]; exact sound_spec C h hg
theorem pair_spec (C : Laws φ) (h : IsStore φ st y b) (l : U16) (hl : l.val < y.d.ρ.N) (hn : l.val ≠ st.i.val) :
    groups.store.Store.pair st l ⦃ k => bytes k.val = φ.H "pair" [bytes st.gid.val, le 2 (min st.i.val l.val), le 2 (max st.i.val l.val),
      part b (32 * if l.val < st.i.val then l.val else l.val - 1) 32] 32 ⦄ := by
  have := usize_big; have := h.source.cls.three.nums; have := h.party
  have ei := cast16 st.i (by omega)
  have lp : st.body.pairs.val.length = y.d.ρ.N := by simpa using congrArg List.length h.body.pairs
  unfold groups.store.Store.pair
  simp only [lift, bind_tc_ok]
  refine spec_bind (vec_index _ _ (by simp; omega)) fun key hk => ?_
  have ek : bytes key.val = part b (32 * if l.val < st.i.val then l.val else l.val - 1) 32 := by
    have := congrArg (·[l.val]?) h.body.pairs
    simp only [List.getElem?_map, List.getElem?_eq_getElem (lp ▸ hl), List.getElem?_range hl, Option.map_some, if_neg hn,
      Option.some.injEq] at this
    rw [hk, show (core.convert.num.FromUsizeU16.from l).val = l.val by simp, getElem!_pos _ _ (lp ▸ hl)]; exact this
  refine spec_bind (Pₘ := fun z : U16 × U16 => z.1.val = min st.i.val l.val ∧ z.2.val = max st.i.val l.val) ?_ fun ⟨lo, hi⟩ ⟨e1, e2⟩ => ?_
  · split_ifs with c
    · have c : (UScalar.cast .U16 st.i).val < l.val := c
      exact (spec_ok _).2 ⟨by dsimp only; omega, by dsimp only; omega⟩
    · have c : ¬ (UScalar.cast .U16 st.i).val < l.val := c
      exact (spec_ok _).2 ⟨by dsimp only; omega, by dsimp only; omega⟩
  refine spec_bind (h_spec _ "pair" (by rw [Array.val_to_slice]; decide) (by simp)) fun f0 ⟨h0, l0⟩ => ?_
  refine spec_bind (part_spec h0 _ (by simp [l0]; omega)) fun f1 ⟨h1, l1⟩ => ?_
  refine spec_bind (word_spec h1 _ (by simp [l1, l0]; omega)) fun f2 ⟨h2, l2⟩ => ?_
  refine spec_bind (word_spec h2 _ (by simp [l2, l1, l0]; omega)) fun f3 ⟨h3, l3⟩ => ?_
  refine spec_bind (part_spec h3 _ (by simp [l3, l2, l1, l0]; omega)) fun f4 ⟨h4, _⟩ => ?_
  exact spec_mono (secret_spec C h4 _) fun a e => by rw [e, ← ek, ← e1, ← e2]; simp [Head.hash]
omit [rime_earned.Ext] in
theorem members_row (h3 : Three ρ) {S : ℕ} (h : S < 2 ^ ρ.N) : ρ.members S = members S := by
  have := h3.nums
  rw [Row.members, this.2.2.2.2.2.2.2.1, members, show List.range 64 = List.range 32 ++ List.range' 32 32 from rfl, List.filter_append,
    (List.filter_eq_nil_iff (l := List.range' 32 32)).2 fun u hu => ?_]
  · simp
  · rw [Nat.testBit_lt_two_pow (h.trans_le (Nat.pow_le_pow_right (by norm_num) (by have := List.mem_range'_1.1 hu; omega)))]; simp
omit [rime_earned.Ext] in
theorem centre_le (z : ZMod prime) : |z.valMinAbs| ≤ 2 ^ 24 := by
  haveI : NeZero prime := ⟨by decide⟩
  have : z.valMinAbs.natAbs ≤ 2 ^ 24 := (ZMod.natAbs_valMinAbs_le z).trans (by decide)
  rw [Int.abs_eq_natAbs]; exact_mod_cast this
theorem form_spec (C : Laws φ) (h : IsStore φ st y b) {gx : group.Group} (hg : IsRow gx.row y.d.ρ) (j : U16) (hj : j.val = st.i.val)
    (hn : gx.gid = st.gid) (set : U64) (hq : y.d.ρ.Quorum set.val) (hm : st.i.val ∈ y.d.ρ.members set.val) :
    groups.store.Store.form st gx j set ⦃ (Forms y.d.ρ · ((y.held st.i.val b).form (y.share b) set.val)) ⦄ := by
  have h3 := h.source.cls.three
  have nums := h3.nums; have := h.party
  have K := knows_of h.source h.party h.body
  have lt : set.val < 2 ^ 32 := hq.1.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))
  have es : (UScalar.cast .U32 set).val = set.val := cast_val _ _ lt
  rw [members_row h3 hq.1] at hm
  have sv : Serves (y.held st.i.val b) set.val := ⟨hq.1, (mem_members.1 hm).2, .inl (by rw [size, ← members_row h3 hq.1]; exact hq.2)⟩
  unfold groups.store.Store.form Seeds.form Seeds.rest
  rw [show (y.held st.i.val b).ρ = y.d.ρ from rfl, show (y.held st.i.val b).i = st.i.val from rfl]
  refine spec_bind (store_serves C h hg j hj hn) fun s hs => ?_
  simp only [hs, if_true, lift, bind_tc_ok]
  have en : nats (Array.make 1#usize [UScalar.cast .U32 set]).to_slice.val = [set.val] := by simp [nats, es]
  refine spec_bind (sums_spec K _ (by simp) (by rw [en]; simpa using sv)) fun o ho => ?_
  rw [en] at ho
  rcases q : (y.held st.i.val b).total set.val with _ | X <;> simp only [List.mapM_cons, List.mapM_nil, q] at ho <;> cases ho
  · exact (spec_ok _).2 trivial
  next v hv =>
  have hv : Holds 15 v.val X := Holds.congr (by simpa using hv) fun p hp => by
    simp [show p / 3840 = 0 by omega, Nat.mod_eq_of_lt (show p < 3840 by omega)]
  have bd := fun p => total_le (k := y.held st.i.val b) h3 h.party sv q p
  simp only [alloc.vec.Vec.deref_mut, bind_tc_ok]
  refine spec_bind (Pₘ := fun e : U32 => e.val = 19) (by
    unfold groups.rests.FINE groups.rests.WHOLE groups.class.BITS groups.class.GRID; step*) fun e he => ?_
  refine spec_bind (round_spec h.source _ hv (fun p _ => bd p) e (.inl he)) fun r hr => ?_
  rw [he] at hr
  have e15 : y.d.ρ.l + y.d.ρ.k = 15 := by omega
  refine spec_bind (in_range_spec hg _ (by rw [e15]; simpa using hr) fun p _ => ?_) fun f hf => ?_
  · have := bd p
    rw [abs_le] at this ⊢
    rcases (by omega : bar y.d.ρ = 3 ∨ bar y.d.ρ = 5) with z | z <;> rw [z] <;> push_cast <;> omega
  simp only [ct.open, bind_tc_ok, Option.map_some, Option.filter_some]
  split_ifs with c c' c'
  · refine spec_bind (members_spec _) fun l hl => ?_
    rw [es] at hl
    refine spec_bind (weight_spec _ st.i 0#usize (by
      rw [deref_val, hl]; exact ⟨(members_sorted _).imp ne_of_lt, fun u hu => (mem_members.1 hu).1⟩) (by omega) (by simp)) fun w ⟨_, hw⟩ => ?_
    refine spec_bind (scaled_spec _ (by simpa using h.body.share) (by norm_num) w) fun z hz => (spec_ok _).2
      ⟨by rw [e15]; simpa using hr, ?_, InRange.small h3.mem (hf.1 c), fun p _ => ?_⟩
    · rw [nums.2.1]
      rw [hw, deref_val, hl] at hz
      simpa [Record.share] using hz
    · exact centre_le _
  · exact absurd (by simpa using hf.1 c) c'
  · exact absurd (hf.2 (by simpa using c')) c
  · exact (spec_ok _).2 trivial
/-- A failed test that names nobody counts as a fault. -/
theorem fault_spec {β : Type} {P : groups.store.Body → β → Prop} {r s} (h : Gives P r s) : groups.store.fault r
    ⦃ (Gives (fun a b => P a b ∧ s = .ok b) · (s.mapError fun w => if w = .nobody then .fault else w)) ⦄ := by
  unfold groups.store.fault
  rcases cases_of h with ⟨a, b, rfl, rfl, hp⟩ | ⟨e, rfl, rfl⟩
  · exact (spec_ok _).2 ⟨hp, rfl⟩
  · cases e <;> exact (spec_ok _).2 (by simp [Gives, Except.mapError, why])
/-- The store that a load forms, with any seal. -/
theorem formed_spec (C : Laws φ) (h : IsRecord x y) (gid) (i : Usize) (hi : i.val < y.d.ρ.N) (b : Slice U8)
    (hl' : b.val.length = storeLen y.d.ρ) {v} (hv : IsBody v y.d.ρ i.val (bytes b.val)) {s} (es : groups.record.Record.source x = ok s) :
    groups.store.formed x gid i v b ⦃ st => st.gid = gid ∧ st.i = i ∧ st.source = s ∧ st.body = v ∧ bytes st.name.val = y.name ∧
      bytes st.tag.val = part (bytes b.val) (storeLen y.d.ρ - 48) 32 ∧
      bytes st.own.val = φ.H "own" [bytes gid.val, le 2 i.val, (bytes b.val).take (32 * (y.d.ρ.N - 1))] 32 ⦄ := by
  have := tag_val; have := name_val; have nums := h.cls.three.nums; have := storeLen_ge y.d.ρ; have := usize_big
  unfold groups.store.formed
  refine spec_bind (own_key_spec C h.cls.three gid i hi hv) fun own hown => ?_
  refine spec_bind (record_name h) fun n1 hn1 => ?_
  step as ⟨i5, h5⟩
  step as ⟨i6, h6⟩
  have h6 : i6.val = storeLen y.d.ρ - 48 := by simp at h5; omega
  step as ⟨tag, etag⟩
  rw [es, bind_tc_ok]
  step as ⟨w1, _⟩
  exact ⟨hn1, by rw [etag, bytes_part, h6], hown⟩
theorem draws_spec (h : IsStore φ st y b) : groups.store.Store.draws st ⦃ r => r = true ↔ (y.held st.i.val b).drawn = some (y.stored b) ⦄ := by
  unfold groups.store.Store.draws
  refine spec_bind (drawn_spec (knows_of h.source h.party h.body)) fun o ho => ?_
  rcases o with _ | w
  · exact (spec_ok _).2 (by rw [← ho]; simp)
  simp only [whole_index, bind_tc_ok]
  exact spec_mono (same_bytes (arr_bytes rfl) (arr_bytes h.body.drawn)) fun r hr => by rw [hr, ← ho]; simp [Record.stored]
omit [rime_earned.Ext] in
theorem group_gid {y : Record} {gid g} (h : y.group gid = .ok g) : g.gid = gid := by
  unfold Record.group at h
  dsimp only at h
  generalize expandA _ _ _ _ = o at h
  cases o <;> cases h
  rfl
theorem store_load (C : Laws φ) (h : IsRecord x y) (gid) (i : Usize) (b : Slice U8) :
    groups.store.load x gid i b ⦃ (Gives IsSigner · (y.load φ (bytes gid.val) i.val (bytes b.val))) ⦄ := by
  have nums := h.cls.three.nums; have := storeLen_ge y.d.ρ
  unfold groups.store.load Record.load groups.store.again
  refine spec_bind (store_read h i b) fun r hr => spec_bind (fault_spec hr) fun r hr => try_then hr residual_err fun v _ _ ⟨hv, ht⟩ => ?_
  obtain ⟨⟨hi, hl⟩, htag, hfit⟩ := test_ok ht
  have hl' : b.val.length = storeLen y.d.ρ := by simpa using hl
  obtain ⟨s, es, hs⟩ := spec_imp_exists (record_source h)
  refine spec_bind (formed_spec C h gid i hi b hl' hv es) fun st ⟨e1, e2, e3, e4, hn1, etag, hown⟩ => ?_
  simp only [core.hint.black_box, bind_tc_ok, bind_assoc]
  refine spec_bind (body_read h.cls i hi b hl') fun v' hv' => spec_bind (formed_spec C h gid i hi b hl' hv' es)
    fun st' ⟨f1, f2, f3, _, _, _, hown'⟩ => spec_bind (held_spec C st' (by rw [f2]; omega) (f3 ▸ hs.cls.row) h.cls.row) fun w2 hw2 => ?_
  rw [f1, f2, f3, hown', ← hown] at hw2
  obtain ⟨g0, i0, n1, tag, s0, v0, own, w0⟩ := st
  dsimp only at e1 e2 e3 e4 hn1 etag hown hw2 ⊢
  obtain rfl : gid = g0 := e1.symm
  obtain rfl : i = i0 := e2.symm
  obtain rfl : s = s0 := e3.symm
  obtain rfl : v = v0 := e4.symm
  have S : IsStore φ ⟨gid, i, n1, tag, s, v, own, w2⟩ y (bytes b.val) := ⟨hs, hi, hv, hn1, by rw [← htag, etag], hfit,
    by have := nums.2.2.2.2.2.2.1; omega, hw2, hown⟩
  refine spec_bind (draws_spec S) fun z' hz' => gate' hz' rfl fun _ => spec_bind (record_group h gid) fun r1 g1 => ?_
  refine try_then g1 residual_err fun gx g q ⟨hg, eg⟩ => ?_
  have en : gx.gid = gid := Aeneas.Std.Array.ext _ _ (bytes_inj.1 (hg.names.2.1.trans (group_gid q)))
  have ei := cast16 i (by omega)
  simp only [lift, bind_tc_ok]
  refine spec_bind (store_serves C S (eg ▸ hg.row) _ ei en) fun z hz => ?_
  rw [if_pos hz]
  refine (spec_ok _).2 ⟨hg, ⟨ei, by dsimp only; rw [eg]; omega, by dsimp only; rw [eg]; omega⟩, (spec_ok _).2 ?_, fun _ l _ h2 h3 => ?_,
    fun set hq hm => ?_, store_paired C S (eg ▸ hg.row) _ ei en⟩
  · rw [hown]
  · exact pair_spec C S l (by dsimp only at h2; rw [eg] at h2; omega) h3
  · dsimp only at hq hm ⊢
    rw [eg] at hq hm ⊢
    exact form_spec C S (eg ▸ hg.row) _ ei en set hq hm
theorem keyed_spec (C : Laws φ) (host) (kind : U8) (b : Slice U8) (hb : b.length ≤ 2 ^ 20) :
    groups.store.keyed host kind b ⦃ r => bytes r.val = φ.H "sealed" [bytes host.val, le 1 kind.val, bytes b.val] 32 ⦄ := by
  have := usize_big
  unfold groups.store.keyed
  simp only [lift, bind_tc_ok]
  refine spec_bind (h_spec _ "sealed" (by rw [Array.val_to_slice]; decide) (by simp)) fun f0 ⟨h0, l0⟩ => ?_
  refine spec_bind (part_spec h0 _ (by simp [l0]; omega)) fun f1 ⟨h1, l1⟩ => ?_
  refine spec_bind (part_spec h1 _ (by simp [l1, l0]; omega)) fun f2 ⟨h2, l2⟩ => ?_
  refine spec_bind (part_spec h2 _ (by simp [l2, l1, l0] at *; omega)) fun f3 ⟨h3, _⟩ => ?_
  exact spec_mono (secret_spec C h3 _) fun a e => by rw [e, le_one]; simp [Head.hash]
theorem unseal_spec (C : Laws φ) (host) (kind : U8) (b : Slice U8) (hb : 32 ≤ b.length ∧ b.length ≤ 2 ^ 20) : groups.store.unseal host kind b
    ⦃ (Gives (fun r _ => r.val = b.length - 32) · (sealed φ (bytes host.val) kind.val (bytes b.val))) ⦄ := by
  have := seal_val
  have hb : 32 ≤ b.val.length ∧ b.val.length ≤ 2 ^ 20 := hb
  unfold groups.store.unseal sealed keyed
  rw [if_neg (by simp [UScalar.lt_equiv]; omega)]
  step as ⟨e, he⟩
  have he : e.val = b.val.length - 32 := by simp at he; omega
  simp only [lift, bind_tc_ok]
  refine spec_bind (same_bytes (arr_bytes rfl) (arr_bytes (zeros_bytes _))) fun b1 h1 => ?_
  split_ifs with c
  · rw [need_neg fun q => q.1 (h1.1 c)]; exact (spec_ok _).2 rfl
  refine spec_bind (slice_to rfl e (by simp; omega)) fun s2 h2 => ?_
  refine spec_bind (keyed_spec C host kind s2 (by rw [Slice.length, length_of h2]; simp; omega)) fun w hw => ?_
  simp only [whole_index, bind_tc_ok]
  refine spec_bind (slice_from rfl e (by simp; omega)) fun s4 h4 => spec_bind (same_bytes (arr_bytes hw) h4) fun b2 g2 =>
    gate_last ?_ rfl fun _ => he
  rw [g2, h2, bytes_length, ← he]
  refine ⟨fun q => ⟨fun z => c (h1.2 z), by rw [q, List.take_append_drop]⟩, fun q => ?_⟩
  exact (List.append_cancel_left ((List.take_append_drop e.val _).trans q.2)).symm
end Refine.RimeEarned.Groups
