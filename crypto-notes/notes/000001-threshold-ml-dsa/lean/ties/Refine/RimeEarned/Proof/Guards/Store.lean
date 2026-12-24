import Refine.RimeEarned.Proof.Groups.Store
import Refine.RimeEarned.Statement.Guards
/-! # The tests of a store in memory -/
noncomputable section
namespace Refine.RimeEarned.Guards
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust rime_earned rime_earned.capped RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly Under)
open RimeCappedAny (Parties holding whole)
open Basics
set_option linter.unusedSectionVars false
open Groups
theorem all_get {T : Type} [Inhabited T] (L : List T) (P : T → Prop) : (∀ l < L.length, P L[l]!) ↔ ∀ x ∈ L, P x :=
  ⟨fun h x hx => by
    obtain ⟨l, hl, rfl⟩ := List.getElem_of_mem hx
    have := h l hl; rwa [getElem!_pos L l hl] at this, fun h _ hl => h _ (get_mem hl)⟩
theorem any_get {T : Type} [Inhabited T] (L : List T) (P : T → Prop) : (∃ l < L.length, P L[l]!) ↔ ∃ x ∈ L, P x := by
  have := not_congr (all_get L fun x => ¬ P x)
  simpa only [not_forall, not_not, exists_prop] using this
theorem apart_get (L : List (Array U8 32#usize)) : (∀ j < L.length, ∀ l < j, (L[j]!).val ≠ (L[l]!).val) ↔ L.Nodup := by
  rw [List.Nodup, List.pairwise_iff_getElem]
  refine ⟨fun h l j hl hj c e => h j hj l c ?_, fun h j hj l c e => h l j (by omega) hj c (Aeneas.Std.Array.ext _ _ ?_)⟩
  · rw [getElem!_pos L j hj, getElem!_pos L l hl, e]
  · rw [getElem!_pos L j hj, getElem!_pos L l (by omega)] at e; exact e.symm
theorem erase_next {T : Type} [Inhabited T] (L : List T) (i : ℕ) {k : ℕ} (h : k < L.length) :
    (L.take (k + 1)).eraseIdx i = (L.take k).eraseIdx i ++ if k = i then [] else [L[k]!] := by
  have n : (L.take k).length = k := by simp; omega
  rw [take_succ_get L k h]
  rcases lt_trichotomy i k with c | rfl | c
  · rw [List.eraseIdx_append_of_lt_length (by omega), if_neg (by omega)]
  · rw [List.eraseIdx_append_of_length_le (by omega), n, List.eraseIdx_of_length_le (l := L.take i) (by omega)]; simp
  · rw [List.eraseIdx_of_length_le (by simp; omega), List.eraseIdx_of_length_le (by omega), if_neg (by omega)]
theorem keys_length (L : List (Array U8 32#usize)) : (L.flatMap (bytes ·.val)).length = 32 * L.length := by
  induction L with
  | nil => rfl
  | cons a L ih => rw [List.flatMap_cons, List.length_append, ih, bytes_length, show a.val.length = 32 from a.property]; simp; omega
variable [rime_earned.Ext] {φ : Fns}
theorem zero_any (x : U32) : groups.store.zero x ⦃ r => x.val < 2 ^ 31 → (r.val = 0 ↔ x.val ≠ 0) ⦄ := by
  by_cases c : x.val < 2 ^ 31
  · exact spec_mono (zero_spec x c) fun _ h _ => h
  · unfold groups.store.zero
    simp only [lift, bind_tc_ok]
    step as ⟨r, hr, _⟩
    omega
theorem unfit_any (x : Poly) :
    groups.store.unfit x ⦃ r => r.val = 0 ↔ (∀ c ∈ x.val, c.val < prime) ∧ ∃ c ∈ x.val, c.val ≠ 0 ⦄ := by
  have e : prime = 1048573 := rfl
  rw [← all_get, ← any_get, show x.val.length = 256 from x.property]
  unfold groups.store.unfit groups.store.unfit_loop
  refine spec_bind (index_loop _ (fun k (y : U32 × U32) => (y.1.val = 0 ↔ ∀ c < k, (x.val[c]!).val < prime) ∧
    (y.2.val = 0 ↔ ∀ c < k, (x.val[c]!).val = 0) ∧ ((∀ c < k, (x.val[c]!).val < prime) → y.2.val < 2 ^ 20))
    (fun y : U32 × U32 => (y.1.val = 0 ↔ ∀ c < 256, (x.val[c]!).val < prime) ∧ (y.2.val = 0 ↔ ∀ c < 256, (x.val[c]!).val = 0) ∧
      ((∀ c < 256, (x.val[c]!).val < prime) → y.2.val < 2 ^ 20)) _ _ _ (by simp) (by simp) ?_ ?_) fun ⟨o, a⟩ ⟨h1, h2, h3⟩ => ?_
  · rintro c it it' ⟨o, a⟩ hc en ⟨h1, h2, h3⟩
    have hc : c.val < 256 := hc
    have u : (x.val[c.val]!).val < 2 ^ 32 := (x.val[c.val]!).hBounds
    simp only [groups.store.unfit_loop.body, en, bind_tc_ok, uncurry_apply_pair, lift]
    refine spec_bind (array_index x c hc) fun i hi => ?_
    step as ⟨i1, e1, _⟩
    refine spec_bind (array_index x c hc) fun i2 e2 => ?_
    step as ⟨i4, e4, _⟩
    refine spec_bind (array_index x c hc) fun i6 e6 => (spec_ok _).2 ⟨_, rfl, ?_, ?_, fun h => ?_⟩
    · rw [core.num.U32.wrapping_add_val_eq, Scalar.size_eq, e2, show (3#u32).val = 3 from rfl, show UScalarTy.U32.numBits = 32 from rfl] at e4
      rw [hi] at e1
      simp only [UScalar.val_or, Nat.or_eq_zero_iff, h1, Nat.forall_lt_succ_right, e1, e4, Nat.shiftRight_eq_div_pow]
      exact and_congr_right fun _ => by omega
    · simp only [UScalar.val_or, Nat.or_eq_zero_iff, h2, Nat.forall_lt_succ_right, e6]
    · rw [UScalar.val_or]
      exact Nat.or_lt_two_pow (h3 fun d hd => h d (by omega)) (by have := h c.val (by omega); rw [e6]; omega)
  · rintro it it' ⟨o, a⟩ en g
    simp only [groups.store.unfit_loop.body, en, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, g⟩
  refine spec_bind (zero_any a) fun z hz => (spec_ok _).2 ?_
  rw [UScalar.val_or, Nat.or_eq_zero_iff, h1]
  refine and_congr_right fun h => ?_
  rw [hz (by have := h3 h; dsimp only at this; omega), Ne, h2]; simp
theorem fit_any (v : groups.store.Body) : groups.store.fit v ⦃ r => r = true ↔ BodyFit v ⦄ := by
  unfold groups.store.fit groups.store.fit_loop0 groups.store.fit_loop1 BodyFit
  rw [← apart_get, ← all_get]
  refine spec_bind (index_loop _ (fun k (r : U32) => r.val = 0 ↔ ∀ l < k,
      (∀ c ∈ (v.share.val[l]!).val, c.val < prime) ∧ ∃ c ∈ (v.share.val[l]!).val, c.val ≠ 0)
    (fun r : U32 => r.val = 0 ↔ ∀ l < v.share.val.length,
      (∀ c ∈ (v.share.val[l]!).val, c.val < prime) ∧ ∃ c ∈ (v.share.val[l]!).val, c.val ≠ 0) _ _ _ (by simp) (by simp) ?_ ?_)
    fun bad hb => spec_bind (index_loop _
      (fun k (r : U32) => r.val = 0 ↔ bad.val = 0 ∧ ∀ j < k, ∀ l < j, (v.pairs.val[j]!).val ≠ (v.pairs.val[l]!).val)
      (fun r : U32 => r.val = 0 ↔ bad.val = 0 ∧ ∀ j < v.pairs.val.length, ∀ l < j, (v.pairs.val[j]!).val ≠ (v.pairs.val[l]!).val)
      _ _ _ (by simp) (by simp) ?_ ?_) fun bad' hb' => ?_
  · intro l it it' r hl en e
    have hl : l.val < v.share.val.length := by simpa using hl
    simp only [groups.store.fit_loop0.body, en, bind_tc_ok, uncurry_apply_pair, lift]
    refine spec_bind (vec_index _ l hl) fun a ha => spec_bind (unfit_any a) fun z hz => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [UScalar.val_or, Nat.or_eq_zero_iff, e, hz, Nat.forall_lt_succ_right (n := l.val), ha]
  · intro it it' r en e
    simp only [groups.store.fit_loop0.body, en, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by simpa only [vec_len_val] using e⟩
  · intro j it it' r hj en e
    simp only [groups.store.fit_loop1.body, en, bind_tc_ok, uncurry_apply_pair, lift]
    refine spec_bind (repeated_spec _ j (by simpa using hj)) fun z hz => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [UScalar.val_or, Nat.or_eq_zero_iff, e, hz, Nat.forall_lt_succ_right, deref_val, and_assoc]
  · intro it it' r en e
    simp only [groups.store.fit_loop1.body, en, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by simpa only [vec_len_val] using e⟩
  simp only [core.hint.black_box, ct.open, bind_tc_ok, spec_ok, decide_eq_true_iff, UScalar.eq_equiv]
  exact hb'.trans (and_congr_left' hb)
theorem groups_refuse (x : groups.store.Store) (g : group.Group) (j set b t k) (hb : groups.store.Body.bytes x.body x.source.class x.i = ok b)
    (ht : groups.store.tag x.name x.i (alloc.vec.Vec.deref b) = ok t) (hk : groups.store.Store.held x g.row = ok k)
    (h : t ≠ x.tag ∨ k ≠ x.seal ∨ ¬ BodyFit x.body) : groups.store.Store.form x g j set = ok (.Err .Nobody) := by
  obtain ⟨b1, e1, h1⟩ := spec_imp_exists (same_spec (Array.to_slice t) (Array.to_slice x.tag))
  obtain ⟨b2, e2, h2⟩ := spec_imp_exists (same_spec (Array.to_slice k) (Array.to_slice x.seal))
  obtain ⟨f, e3, h3⟩ := spec_imp_exists (fit_any x.body)
  have s : groups.store.Store.sound x g.row = ok false := by
    unfold groups.store.Store.sound
    simp only [hb, ht, hk, whole_index, bind_tc_ok, e1, e2, e3]
    split_ifs with c d
    · rcases h with h | h | h
      · exact absurd (Aeneas.Std.Array.ext _ _ (by simpa using h1.1 d)) h
      · cases b2
        · rfl
        · exact absurd (Aeneas.Std.Array.ext _ _ (by simpa using h2.1 rfl)) h
      · exact absurd (h3.1 c) h
    · rfl
    · rfl
  obtain ⟨b4, e4, -⟩ := spec_imp_exists (same_spec (Array.to_slice g.gid) (Array.to_slice x.gid))
  have s' : groups.store.Store.serves x g j = ok false := by
    unfold groups.store.Store.serves
    simp only [lift, bind_tc_ok, e4, s, ite_self]
  unfold groups.store.Store.form
  simp [s']
theorem groups_named (x : groups.store.Store) (g : group.Group) (j : U16) (set) (h : j.val ≠ x.i.val ∨ g.gid ≠ x.gid) :
    groups.store.Store.form x g j set = ok (.Err .Nobody) := by
  obtain ⟨b, e, hb⟩ := spec_imp_exists (same_spec (Array.to_slice g.gid) (Array.to_slice x.gid))
  have s : groups.store.Store.serves x g j = ok false := by
    unfold groups.store.Store.serves
    simp only [lift, bind_tc_ok, e]
    split_ifs with c d
    · rcases h with h | h
      · exact absurd (by simpa using (UScalar.eq_equiv _ _).1 c) h
      · exact absurd (Aeneas.Std.Array.ext _ _ (by simpa using hb.1 d)) h
    · rfl
    · rfl
  unfold groups.store.Store.form
  simp [s]
theorem run_refuses (x : groups.run.KeyGen) (b k) (hk : x.waiting = ok k) (h : k ≠ x.guard) :
    x.reply b = ok (.Err .Fault) := by
  obtain ⟨b1, e1, h1⟩ := spec_imp_exists (same_spec (Array.to_slice k) (Array.to_slice x.guard))
  obtain rfl : b1 = false := by
    cases b1
    · rfl
    · exact absurd (Aeneas.Std.Array.ext _ _ (by simpa using h1.1 rfl)) h
  unfold groups.run.KeyGen.reply groups.run.KeyGen.guarded
  simp only [hk, whole_index, bind_tc_ok, e1, Bool.false_eq_true, if_false]
theorem keys_any (v : groups.store.Body) (i room : Usize) (h : v.pairs.val.length ≤ 2 ^ 14) :
    groups.store.Body.keys v i room ⦃ r => bytes r.val = (v.pairs.val.eraseIdx i.val).flatMap (bytes ·.val) ⦄ := by
  unfold groups.store.Body.keys groups.store.Body.keys_loop
  simp only [wipe.Wiped.new, bind_tc_ok]
  refine index_loop _ (fun k (r : alloc.vec.Vec U8) => bytes r.val = ((v.pairs.val.take k).eraseIdx i.val).flatMap (bytes ·.val))
    _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro j it it' r hj en e
    have hj : j.val < v.pairs.val.length := by simpa using hj
    simp only [groups.store.Body.keys_loop.body, en, bind_tc_ok, uncurry_apply_pair, lift]
    by_cases q : j.val = i.val
    · rw [if_neg (by scalar_tac)]
      exact (spec_ok _).2 ⟨_, rfl, by rw [e, erase_next _ _ hj, if_pos q, List.append_nil]⟩
    · rw [if_pos (by scalar_tac)]
      refine spec_bind (vec_index _ j hj) fun a ha => spec_bind (extend_bytes e (arr_bytes rfl) ?_) fun r' hr => (spec_ok _).2 ⟨_, rfl, ?_⟩
      · have := List.length_eraseIdx_le (v.pairs.val.take j.val) i.val
        rw [keys_length, bytes_length, show a.val.length = 32 from a.property]; simp at this; omega
      · rw [hr, erase_next _ _ hj, if_neg q, List.flatMap_append, List.flatMap_singleton, ha]
  · intro it it' r en e
    simp only [groups.store.Body.keys_loop.body, en, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using e⟩
theorem seeds_any (w : alloc.vec.Vec (Array U8 32#usize)) (hw : w.val.length ≤ 2 ^ 14) (out : alloc.vec.Vec U8) {b : Bytes}
    (ho : bytes out.val = b) (hb : b.length ≤ 2 ^ 20) :
    groups.store.Body.bytes_loop0 ⟨0#usize, w.len⟩ w out ⦃ r => bytes r.val = b ++ w.val.flatMap (bytes ·.val) ⦄ := by
  unfold groups.store.Body.bytes_loop0
  refine index_loop _ (fun k (r : alloc.vec.Vec U8) => bytes r.val = b ++ (w.val.take k).flatMap (bytes ·.val)) _ _ _ _ (by simp)
    (by simpa using ho) ?_ ?_
  · intro j it it' r hj en e
    have hj : j.val < w.val.length := by simpa using hj
    simp only [groups.store.Body.bytes_loop0.body, en, bind_tc_ok, uncurry_apply_pair, lift]
    refine spec_bind (vec_index _ j hj) fun a ha => spec_bind (extend_bytes e (arr_bytes rfl) ?_) fun r' hr => (spec_ok _).2 ⟨_, rfl, ?_⟩
    · rw [List.length_append, keys_length, bytes_length, show a.val.length = 32 from a.property, List.length_take]; omega
    · rw [hr, take_succ_get _ _ hj, List.flatMap_append, List.flatMap_singleton, ha, List.append_assoc]
  · intro it it' r en e
    simp only [groups.store.Body.bytes_loop0.body, en, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using e⟩
theorem pack_bytes_any (z : Slice U8) (k : Usize) (acc : U64) (n : U32) (h : k.val + n.val / 8 ≤ z.val.length) :
    mldsa.encode.pack_loop0_loop0 z k acc n
      ⦃ r => r.1.val.length = z.val.length ∧ r.2.2.2.val < 8 ∧ 8 * r.2.1.val + r.2.2.2.val = 8 * k.val + n.val ⦄ := by
  unfold mldsa.encode.pack_loop0_loop0
  apply loop.spec_decr_nat (fun x => x.2.2.2.val)
    (fun x => x.1.val.length = z.val.length ∧ 8 * x.2.1.val + x.2.2.2.val = 8 * k.val + n.val) _ _ _ _ ⟨rfl, rfl⟩
  rintro ⟨z', k', acc', n'⟩ ⟨h1, h2⟩
  dsimp only at h1 h2 ⊢
  unfold mldsa.encode.pack_loop0_loop0.body
  split
  · have c : 8 ≤ n'.val := by scalar_tac
    have := z.property
    step as ⟨x, ex⟩
    step as ⟨z1, ez⟩
    step as ⟨k1, ek⟩
    step as ⟨acc1, ea⟩
    step as ⟨n1, en⟩
    have hz : z1.val.length = z.val.length := by rw [ez, Slice.set_val_eq, List.length_set, h1]
    omega
  · exact (spec_ok _).2 ⟨h1, by scalar_tac, h2⟩
/-- Packing returns on values of any size. -/
theorem pack_any (w : Poly) (y : Slice U8) (i : Usize) (hy : i.val + 640 ≤ y.val.length) :
    mldsa.encode.pack w 20#u32 y i ⦃ r => r.val.length = y.val.length ⦄ := by
  unfold mldsa.encode.pack mldsa.encode.pack_loop0
  refine range_loop _ 256 (fun m (s : Slice U8 × Usize × U64 × U32) => s.1.val.length = y.val.length ∧ s.2.2.2.val < 8 ∧
    8 * s.2.1.val + s.2.2.2.val = 8 * i.val + 20 * m) _ _ _ rfl (by simp) (by simp) ?_ ?_
  · rintro j it it' ⟨z, k, acc, n⟩ hj e ⟨a1, a2, a3⟩
    dsimp only at a1 a2 a3 ⊢
    unfold mldsa.encode.pack_loop0.body
    simp only [e, bind_tc_ok]
    refine spec_bind (array_index w j hj) fun x _ => ?_
    step as ⟨x1, e1⟩
    step as ⟨x2, e2⟩
    step as ⟨acc1, ea⟩
    step as ⟨n1, en⟩
    apply spec_bind (pack_bytes_any z k acc1 n1 (by omega))
    rintro ⟨z1, k1, acc2, n2⟩ ⟨b1, b2, b3⟩
    exact (spec_ok _).2 ⟨_, rfl, b1.trans a1, b2, by dsimp only at b3 ⊢; omega⟩
  · rintro it ⟨z, k, acc, n⟩ e ⟨a1, -⟩
    dsimp only at a1 ⊢
    unfold mldsa.encode.pack_loop0.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨z, rfl, a1⟩
theorem share_any (a : Usize) (w : alloc.vec.Vec Poly) (lw : w.val.length = 7) (v : alloc.vec.Vec U8) (hv : v.val.length = a.val + 4480) :
    groups.store.Body.bytes_loop1 ⟨0#usize, 7#usize⟩ w v a ⦃ r => r.val.length = v.val.length ∧
      ((∀ p < 1792, valueAt w.val p < 2 ^ 20) → Mldsa.Written r.val v.val a.val (packed 20 7 fun p => valueAt w.val p)) ⦄ := by
  by_cases c : ∀ p < 1792, valueAt w.val p < 2 ^ 20
  · exact spec_mono (pack_share a 7#usize rfl w ⟨lw, fun _ _ => rfl⟩ (fun p hp => by exact_mod_cast c p hp) v hv) fun _ h => ⟨h.length, fun _ => h⟩
  have := v.property
  unfold groups.store.Body.bytes_loop1
  refine index_loop _ (fun k (y : alloc.vec.Vec Poly × alloc.vec.Vec U8) => y.1 = w ∧ y.2.val.length = v.val.length)
    _ _ _ _ (by simp) ⟨rfl, rfl⟩ ?_ ?_
  · rintro l it it' ⟨w', r⟩ hl en ⟨ew, g⟩
    obtain rfl : w = w' := ew.symm
    have hl : l.val < 7 := hl
    simp only [groups.store.Body.bytes_loop1.body, en, bind_tc_ok, uncurry_apply_pair, lift, alloc.vec.Vec.deref_mut]
    refine spec_bind (vec_index _ l (by omega)) fun u hu => ?_
    step as ⟨i0, e0⟩
    step as ⟨i1, e1⟩
    exact spec_bind (pack_any u r.slice i1 (by show _ ≤ r.val.length; dsimp only at g; omega)) fun s hs => (spec_ok _).2 ⟨_, rfl, rfl, hs.trans g⟩
  · rintro it it' ⟨_, r⟩ en ⟨_, g⟩
    simp only [groups.store.Body.bytes_loop1.body, en, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, g, fun d => absurd d c⟩
theorem body_any (v : groups.store.Body) (c) (i n : Usize) (hn : groups.store.size c = ok n) (hl : groups.class.Class.l c = ok 7#usize)
    (ls : v.share.val.length = 7) (hs : v.pairs.val.length + v.seeds.shared.val.length ≤ 2 ^ 14) : groups.store.Body.bytes v c i
    ⦃ r => r.length ≤ 2 ^ 20 ∧ ((∀ p < 1792, valueAt v.share.val p < 2 ^ 20) → Same r (bodyBytes v i.val)) ⦄ := by
  have := @usize_big
  have le := List.length_eraseIdx_le v.pairs.val i.val
  have lo : (bytes v.seeds.own.val).length = 32 := by rw [bytes_length]; exact v.seeds.own.property
  have ld : (bytes v.drawn.val).length = 64 := by rw [bytes_length]; exact v.drawn.property
  unfold groups.store.Body.bytes bodyBytes Same
  simp only [hn, hl, whole_index, bind_tc_ok]
  refine spec_bind (keys_any v i n (by omega)) fun o ho => ?_
  refine spec_bind (extend_bytes ho (arr_bytes rfl) (by rw [keys_length]; omega)) fun o1 h1 => ?_
  refine spec_bind (seeds_any _ (by omega) o1 h1 (by rw [List.length_append, keys_length]; omega)) fun o2 h2 => ?_
  have l2 : o2.val.length ≤ 2 ^ 19 + 32 := by rw [length_of h2, List.length_append, List.length_append, keys_length, keys_length]; omega
  generalize (v.pairs.val.eraseIdx i.val).flatMap (bytes ·.val) ++ bytes v.seeds.own.val ++ v.seeds.shared.val.flatMap (bytes ·.val) = B at h2 ⊢
  have l3 : o2.len.val = o2.val.length := vec_len_val _
  step as ⟨i4, e4⟩
  step as ⟨i5, e5⟩
  step as ⟨o3, h3⟩
  obtain ⟨z, h3, lz⟩ : ∃ z, o3.val = o2.val ++ z ∧ z.length = 4480 :=
    ⟨List.replicate (i5.val - o2.val.length) 0#u8, by rw [h3, List.resize, if_pos (by omega), List.take_of_length_le (by omega)],
      by rw [List.length_replicate]; omega⟩
  have l4 : o3.val.length = o2.val.length + 4480 := by rw [h3, List.length_append, lz]
  refine spec_bind (share_any _ _ ls o3 (by rw [l4, l3])) fun o4 ⟨l5, h4⟩ => ?_
  refine spec_bind (extend_bytes rfl (arr_bytes rfl) (by rw [bytes_length]; omega)) fun o5 h5 => (spec_ok _).2 ⟨?_, fun c => ?_⟩
  · show o5.val.length ≤ _
    rw [length_of h5, List.length_append, bytes_length]; omega
  replace h4 := h4 c
  rw [h5]
  unfold valueAt at h4
  generalize hP : packed 20 7 (fun p => (((v.share.val[p / 256]!).val[p % 256]!).val : ℤ)) = Q at h4 ⊢
  have lq : Q.length = 4480 := by rw [← hP, packed_length _ _ _ (by norm_num)]
  rw [h4.1, h3, bytes_append, h2, l3, length_of h2, List.take_left' rfl, List.drop_of_length_le (by simp; omega), List.append_nil]
end Refine.RimeEarned.Guards
