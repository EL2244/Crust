import Refine.Frazil.Proof.List.Base
/-! # Weights, pads and padded terms -/
noncomputable section
namespace Refine.Frazil.Proof.Lists
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil Refine.SeedEngine Refine.SeedEngine.Proof Classical
open frazil.profile (Profile)
open frazil.list (Signer Seeds Pass)
open seed_engine (Abort)
open Common (Bytes Vec)
open Refine.Mldsa (read Gives)
open Refine.SeedEngine.Large (P Fp Six inSix sixFrom sixBytes pBytes pointP unpackP RedP RedSix IsP IsSix resP elSix elsSix)
open _root_.MoulinCores (Chal)
attribute [-step] Proof.late_spec Proof.signs_spec Proof.all_spec Proof.folds_spec Proof.small_spec Proof.slot_spec
attribute [-step] Proof.held_spec Proof.primes_spec Proof.modulus_spec Proof.lanes_spec Proof.stored_lanes_spec Proof.bundles_spec
attribute [-step] Proof.first_cell_spec Proof.arc_spec Proof.piece_spec Proof.panel_spec Proof.garblers_spec Proof.row_panel_spec
attribute [-step] Proof.in_slot_spec Proof.order_fits_spec
attribute [local step] Proof.all_served Proof.folds_served Proof.small_served Proof.slot_served Proof.held_served Proof.primes_served Proof.modulus_served
attribute [local step] Proof.lanes_served Proof.bundles_served Proof.first_cell_served Proof.arc_served Proof.piece_served Proof.in_slot_served Proof.order_fits_served
set_option linter.unusedSectionVars false
variable [X : Ext]

theorem _root_.Refine.Frazil.SignerOn.row {R K} {s : Signer} (h : SignerOn R K s) : R s.share.group.profile := h.share.group.row
theorem _root_.Refine.Frazil.ServedSigner.me {s : Signer} (h : ServedSigner s) : s.share.me.val < 32 := by
  have := wide_sizes h.row; have := h.share.me; omega
theorem _root_.Refine.Frazil.FitSigner.me {s : Signer} (h : FitSigner s) : s.share.me.val < 32 := ServedSigner.me h

theorem push_at {T : Type} (W : Words64) (v : alloc.vec.Vec T) (x : T) (h : v.val.length < 2 ^ 60) :
    alloc.vec.Vec.push v x ⦃ r => r.val = v.val ++ [x] ⦄ := alloc.vec.Vec.push_spec v x (by have := umax W; omega)

theorem deref_mut_spec {T : Type} (v : alloc.vec.Vec T) : lift (alloc.vec.Vec.deref_mut v) ⦃ t _ => t.val = v.val ⦄ := by
  simp only [lift, spec_ok]; rfl

theorem weight_spec (W : Words64) (s : Signer) (hs : ServedSigner s) (l : list.List) (slot : Usize)
    (hS : l.signers.val < 2 ^ s.share.group.profile.n.val) (h : slot.val < s.share.group.profile.slots.val) :
    Signer.weight s l.signers slot ⦃ r => elK r = (opened l).weightK s slot.val ⦄ := by
  have small := small_served hs.row
  have slots := fun s => slot_served s hs.row
  have := wide_sizes hs.row
  unfold Signer.weight
  refine spec_bind small fun e he => spec_bind small fun e' he' => spec_bind (slots slot h) fun a ha => ?_
  refine spec_bind (lagrange_atE_spec _ e' l.signers s.share.me a he' ha.2 (by omega) hS hs.share.me hs.me) fun w hw => ?_
  exact embedK_spec e w he hw

theorem filter_lt_get {l : List ℕ} (hl : l.Pairwise (· < ·)) {j : ℕ} (hj : j ∈ l) : l[(l.filter (· < j)).length]? = some j := by
  induction l with
  | nil => simp at hj
  | cons a l ih =>
    obtain ⟨h1, h2⟩ := List.pairwise_cons.1 hl
    rcases List.mem_cons.1 hj with rfl | hj
    · rw [List.filter_cons_of_neg (by simp), List.filter_eq_nil_iff.2 fun x hx => by have := h1 x hx; simp; omega]; rfl
    · rw [List.filter_cons_of_pos (by simpa using h1 j hj)]; simpa using ih h2 hj
theorem rank_spec (s : Signer) (hs : ServedSigner s) (S : U32) (hS : Signs s.share.group.profile s.share.me.val S.val) :
    Signer.rank s S ⦃ r => (rising S.val)[r.val]? = some s.share.me.val ⦄ := by
  unfold Signer.rank
  refine spec_bind (shl_one _ hs.me) fun a ha => ?_
  have := Nat.two_pow_pos s.share.me.val
  step as ⟨b, hb⟩
  step as ⟨c, hc⟩
  step as ⟨n, hn⟩
  have le := Naming.members_le c.val
  rw [← filter_lt_get (rising_sorted _) (signs_mem hs.row hS), UScalar.cast_val_eq, Nat.mod_eq_of_lt (by scalar_tac), hn, Naming.members_card]
  congr 2
  rw [rising, List.filter_filter]
  refine List.filter_congr fun u _ => ?_
  rw [hc, UScalar.val_and, hb, ha, Nat.testBit_and]
  simp [Nat.testBit_two_pow_sub_one, Bool.and_comm]

theorem pad_spec (s : Signer) (hs : ServedSigner s) (d : Digest) (use i : U8) (l : Usize) (hl : l.val < s.share.group.profile.n.val) :
    Signer.pad s d (use, i) l ⦃ r => Gives r.1 (prf (layerKeys s.keys (bytes s.share.group.kid.val))[l.val]! "frazil/pad"
      (bytes s.share.group.kid.val ++ bytes d.val ++ le 1 use.val ++ le 1 i.val ++ le 1 (min s.share.me.val l.val) ++
        le 1 (max s.share.me.val l.val))) 0 ∧ r.2 = decide (s.share.me.val < l.val) ⦄ := by
  have len : l.val < s.layer.val.val.length := by
    have := congrArg List.length hs.layer
    simp only [keyList, layerKeys, List.length_map, List.length_range, hs.keys.2.1.1] at this
    omega
  unfold Signer.pad
  refine spec_bind (Pₘ := fun t => bytes t.val = le 1 use.val ++ le 1 i.val ++ le 1 (min s.share.me.val l.val) ++
    le 1 (max s.share.me.val l.val)) ?_ fun t ht => ?_
  · split <;> rename_i c <;> simp only [lift, bind_tc_ok, spec_ok]
    · rw [min_eq_left (by scalar_tac), max_eq_right (by scalar_tac), ← low_byte, ← low_byte, le_one, le_one]; rfl
    · rw [min_eq_right (by scalar_tac), max_eq_left (by scalar_tac), ← low_byte, ← low_byte, le_one, le_one]; rfl
  step as ⟨v, hv⟩
  subst hv
  step as ⟨a, ha⟩
  simp only [lift, bind_tc_ok]
  refine spec_bind (prf_spec a _ _ (by constructor <;> decide +kernel)) fun r hr => (spec_ok _).2 ⟨?_, by simp⟩
  convert hr using 2
  · rw [← hs.layer, ha, keyList, getElem!_pos _ _ (by simpa using len)]; simp
  · simp [joined, Rust.parts, ht]

theorem pads_spec (W : Words64) (s : Signer) (hs : ServedSigner s) (l : list.List) (use : U8) (i : Usize)
    (hS : Signs s.share.group.profile s.share.me.val l.signers.val) :
    list.List.pads l s (use, i) ⦃ r => Reading r.val ((opened l).pads s use.val i.val) 0 ⦄ := by
  unfold list.List.pads
  have := hs.me
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  step as ⟨c, hc⟩
  step as ⟨others, ho⟩
  rw [rising_without this ha hb hc, (rising_nodup _).erase_eq_filter] at ho
  unfold rule.DIGEST rule.POSITION
  step as ⟨_, _⟩
  simp only [holds_eq, bind_tc_ok, if_true, lift]
  step as ⟨_, _⟩
  have one : (UScalar.cast_fromBool .U8 true).val = 1 := by simp
  step as ⟨place, hp⟩
  have hp : le 1 place.val = le 1 i.val := by rw [hp, one, mul_one, ← low_byte, le_one]
  have e : (opened l).pads s use.val i.val = others.val.map fun x => (prf (layerKeys s.keys (bytes s.share.group.kid.val))[x.val]! "frazil/pad"
      (bytes s.share.group.kid.val ++ bytes l.d.val ++ le 1 use.val ++ le 1 place.val ++ le 1 (min s.share.me.val x.val) ++
        le 1 (max s.share.me.val x.val)), decide (s.share.me.val < x.val)) := by
    have : (rising l.signers.val).filter (· ≠ s.share.me.val) = nats others.val := by rw [ho]; exact List.filter_congr fun x _ => by by_cases c : x = s.share.me.val <;> simp [c]
    simp only [Opened.pads, opened, this, nats, List.map_map, hp]; rfl
  have small : others.val.length ≤ 32 := by
    rw [← nats_length, ho]; exact (List.length_filter_le ..).trans ((List.length_filter_le ..).trans (by simp))
  simp only [e, Reading, List.forall₂_map_right_iff]
  unfold list.List.pads_loop
  refine index_loop _ (fun k (v : alloc.vec.Vec (mldsa.keccak.Stream × Bool)) => List.Forall₂ (fun r (x : Usize) =>
    Gives r.1 (prf (layerKeys s.keys (bytes s.share.group.kid.val))[x.val]! "frazil/pad"
      (bytes s.share.group.kid.val ++ bytes l.d.val ++ le 1 use.val ++ le 1 place.val ++ le 1 (min s.share.me.val x.val) ++
        le 1 (max s.share.me.val x.val))) 0 ∧ r.2 = decide (s.share.me.val < x.val)) v.val (others.val.take k)) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro j it it' v hj e hv
    have hj : j.val < others.val.length := by simpa using hj
    have lv : v.val.length = j.val := by rw [hv.length_eq, List.length_take]; omega
    simp only [list.List.pads_loop.body, e, bind_tc_ok]
    step as ⟨x, hx⟩
    have : x.val ∈ rising l.signers.val := by
      have : x.val ∈ nats others.val := List.mem_map_of_mem (hx ▸ List.getElem_mem _)
      exact List.mem_of_mem_filter (ho ▸ this)
    refine spec_bind (pad_spec s hs l.d use place x (signs_lt hS this)) fun y hy => ?_
    step as ⟨w, hw⟩
    refine ⟨_, rfl, ?_⟩
    rw [hw, List.take_succ_eq_append_getElem hj, ← hx]
    exact List.rel_append hv (.cons hy .nil)
  · intro it it' v e hv
    simp only [list.List.pads_loop.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, by simpa using hv⟩

theorem paddedK_length (pads : List (Tape × Bool)) (terms : List K) : (paddedK pads terms).length = 32 * terms.length := by
  rw [paddedK, List.length_flatMap, List.map_congr_left (g := fun _ => 32) fun _ _ => kBytes_len _]; simp [Nat.mul_comm]

theorem pad_k_spec (st : mldsa.keccak.Stream) (t : Tape) (terms : Slice seed_engine.k.K) (h : Gives st t 0) :
    list.pad_k st terms ⦃ _ r => r.val.length = terms.val.length ∧
      ∀ n < terms.val.length, elK r.val[n]! = elK terms.val[n]! + kOf (read t (32 * n) 32) ⦄ := by
  unfold list.pad_k list.pad_k_loop
  refine index_loop _ (fun k (x : mldsa.keccak.Stream × Slice seed_engine.k.K) => Gives x.1 t (32 * k) ∧ x.2.val.length = terms.val.length ∧
    ∀ n < terms.val.length, elK x.2.val[n]! = elK terms.val[n]! + if n < k then kOf (read t (32 * n) 32) else 0) _ _ _ _ (by simp)
    ⟨h, rfl, by simp⟩ ?_ ?_
  · rintro j it it' ⟨s, v⟩ hj e ⟨h1, h2, h3⟩
    have hj : j.val < terms.val.length := by simpa using hj
    dsimp only at h1 h2 h3
    simp only [list.pad_k_loop.body, e, bind_tc_ok]
    step as ⟨x, hx⟩
    step with drawK_spec s h1 as ⟨y, s', hy, hs'⟩
    step as ⟨z, hz⟩
    step as ⟨w, hw⟩
    refine ⟨_, rfl, hs', by simp [hw, h2], fun n hn => ?_⟩
    have := h3 n hn
    by_cases c : n = j.val
    · subst c
      rw [if_neg (by omega), add_zero, getElem!_pos v.val _ (by omega)] at this
      simp only [hw, Slice.set_val_eq]
      rw [getElem!_pos _ _ (by simpa [h2]), List.getElem_set_self, hz, hx, hy, this, if_pos (by omega)]
    · simp only [hw, Slice.set_val_eq, List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm c)] at this ⊢
      rw [this]
      by_cases d : n < j.val
      · rw [if_pos d, if_pos (by omega)]
      · rw [if_neg d, if_neg (by omega)]
  · rintro it it' ⟨s, v⟩ e ⟨-, h2, h3⟩
    simp only [list.pad_k_loop.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, h2, fun n hn => by rw [h3 n hn, if_pos (by simpa using hn)]⟩

theorem drop_at {α : Type} {a b : List α} {j : ℕ} (h : a.drop j = b.drop j) (ha : j < a.length) (hb : j < b.length) : a[j] = b[j] := by
  have := congrArg (·[0]?) h
  simpa [List.getElem?_drop, ha, hb] using this
theorem drop_set {α : Type} {a b : List α} {j : ℕ} (h : a.drop j = b.drop j) (x : α) : (a.set j x).drop (j + 1) = b.drop (j + 1) := by
  rw [List.drop_set_of_lt (by omega), ← List.drop_drop, h, List.drop_drop]
theorem slice_mut_eq {T : Type} (v : Slice T) (i : Usize) (h : i.val < v.val.length) :
    Slice.index_mut_usize v i = ok (v.val[i.val], v.set i) := by
  obtain ⟨⟨x, y⟩, e, rfl, rfl⟩ := spec_imp_exists (Slice.index_mut_usize_spec v i h)
  exact e
/-- A stream that is not yet read stands at its place. -/
theorem Reading.at {v pads i} (h : Reading v pads i) {o : ℕ} (ho : o < v.length) :
    Gives v[o].1 (pads[o]'(h.length_eq ▸ ho)).1 i ∧ v[o].2 = (pads[o]'(h.length_eq ▸ ho)).2 :=
  (List.forall₂_iff_get.1 h).2 o ho (h.length_eq ▸ ho)

theorem all_pads_spec (v : alloc.vec.Vec (mldsa.keccak.Stream × Bool)) {pads} (terms : Slice seed_engine.k.K) (h : Reading v.val pads 0) :
    list.List.put_k_loop0 ⟨0#usize, v.len⟩ terms v ⦃ r => r.val.length = terms.val.length ∧
      ∀ n < terms.val.length, elK r.val[n]! = elK terms.val[n]! + (pads.map fun t => kOf (read t.1 (32 * n) 32)).sum ⦄ := by
  unfold list.List.put_k_loop0
  have len := h.length_eq
  refine index_loop _ (fun k (x : Slice seed_engine.k.K × alloc.vec.Vec (mldsa.keccak.Stream × Bool)) =>
    (x.2.val.length = v.val.length ∧ x.2.val.drop k = v.val.drop k) ∧ x.1.val.length = terms.val.length ∧
    ∀ n < terms.val.length, elK x.1.val[n]! = elK terms.val[n]! + ((pads.take k).map fun t => kOf (read t.1 (32 * n) 32)).sum) _ _ _ _
    (by simp) ⟨⟨rfl, rfl⟩, rfl, by simp⟩ ?_ ?_
  · rintro j it it' ⟨x, w⟩ hj e ⟨⟨h0, h1⟩, h2, h3⟩
    have hj : j.val < v.val.length := by simpa using hj
    dsimp only at h0 h1 h2 h3
    have ej : w.val[j.val]'(h0 ▸ hj) = v.val[j.val] := drop_at h1 _ _
    simp only [list.List.put_k_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    rw [Shelf.index_mut_eq w j (h0 ▸ hj), ej, bind_tc_ok]
    refine spec_bind (pad_k_spec _ _ x (h.at hj).1) fun ⟨s, y⟩ ⟨l1, l2⟩ => (spec_ok _).2 ⟨_, rfl, ⟨by simpa using h0, ?_⟩, l1.trans h2, fun n hn => ?_⟩
    · simpa only [alloc.vec.Vec.set_val_eq] using drop_set h1 _
    · rw [l2 n (h2 ▸ hn), h3 n hn, List.take_succ_eq_append_getElem (len ▸ hj), List.map_append, List.sum_append]
      simp [add_assoc]
  · rintro it it' ⟨x, w⟩ e ⟨-, h2, h3⟩
    simp only [list.List.put_k_loop0.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, h2, fun n hn => by rw [h3 n hn, List.take_of_length_le (by simp [len])]⟩

theorem encode_all_spec (W : Words64) (terms : Slice seed_engine.k.K) (out : alloc.vec.Vec U8) (ht : terms.val.length ≤ 32)
    (ho : out.val.length < 2 ^ 50) : list.List.put_k_loop1 ⟨0#usize, terms.len⟩ terms out ⦃ r =>
      bytes r.val = bytes out.val ++ (elsK terms.val).flatMap kBytes ⦄ := by
  unfold list.List.put_k_loop1
  have := umax W
  refine index_loop _ (fun k (r : alloc.vec.Vec U8) => r.val.length = out.val.length + 32 * k ∧
    bytes r.val = bytes out.val ++ (elsK (terms.val.take k)).flatMap kBytes) _ _ _ _ (by simp) ⟨rfl, by simp [elsK]⟩ ?_ ?_
  · rintro j it it' r hj e ⟨h1, h2⟩
    have hj : j.val < terms.val.length := by simpa using hj
    simp only [list.List.put_k_loop1.body, e, bind_tc_ok]
    step as ⟨x, hx⟩
    step as ⟨y, hy⟩
    refine ⟨_, rfl, by rw [grown hy, kBytes_len]; omega, ?_⟩
    rw [hy, h2, List.take_succ_eq_append_getElem hj, hx]; simp [elsK, -List.map_take, -List.take_append_getElem]
  · rintro it it' r e ⟨-, h2⟩
    simp only [list.List.put_k_loop1.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, by simpa using h2⟩

theorem wipe_each {Z : Type} (f : Z → Result Z) (h : ∀ a, ∃ b, f a = ok b) (l : List Z) : ∃ m, zeroize.each f l = ok m := by
  induction l with
  | nil => exact ⟨_, rfl⟩
  | cons a l ih =>
    obtain ⟨b, e⟩ := h a
    obtain ⟨m, em⟩ := ih
    simp only [zeroize.each, e, em, bind_tc_ok]
    exact ⟨_, rfl⟩
theorem wipe_slice (x : Slice seed_engine.k.K) : Slice.Insts.ZeroizeZeroize.zeroize seed_engine.k.K.Insts.ZeroizeDefaultIsZeroes x
    ⦃ z => z.val.length = x.val.length ⦄ := by
  obtain ⟨m, e⟩ := wipe_each (zeroize.Zeroize.Blanket.zeroize seed_engine.k.K.Insts.ZeroizeDefaultIsZeroes)
    (fun a => (spec_imp_exists defaultK_spec).imp fun _ h => h.1) x.val
  simp [Slice.Insts.ZeroizeZeroize.zeroize, e, m.property]

theorem put_k_spec (W : Words64) (s : Signer) (hs : ServedSigner s) (l : list.List) (use : U8) (i : Usize) (terms : Slice seed_engine.k.K)
    (out : alloc.vec.Vec U8) (hS : Signs s.share.group.profile s.share.me.val l.signers.val) (ht : terms.val.length ≤ 32)
    (ho : out.val.length < 2 ^ 50) : list.List.put_k l s (use, i) terms out ⦃ z r => z.val.length = terms.val.length ∧
      bytes r.val = bytes out.val ++ paddedK ((opened l).pads s use.val i.val) (elsK terms.val) ⦄ := by
  unfold list.List.put_k
  refine spec_bind (pads_spec W s hs l use i hS) fun v hv => spec_bind (all_pads_spec v terms hv) fun x ⟨h1, h2⟩ =>
    spec_bind (encode_all_spec W x out (by omega) ho) fun r hr => ?_
  refine spec_bind (Pₘ := fun z => z.val.length = x.val.length) ?_ fun z hz => (spec_ok _).2 ⟨hz.trans h1, ?_⟩
  · exact wipe_slice x
  · rw [hr, paddedK, ← List.flatMap_map (fun x : K × ℕ => x.1 + (((opened l).pads s use.val i.val).map fun t => kOf (read t.1 (32 * x.2) 32)).sum) kBytes]
    congr 2
    refine Gaps.elsK_ext (by simp [elsK, h1]) fun n hn => ?_
    rw [h2 n (h1 ▸ hn), List.getD_eq_getElem _ _ (by simpa [elsK, ← h1] using hn), getElem!_pos terms.val n (h1 ▸ hn)]
    simp [elsK]

theorem mapM_take {α β : Type} {f : α → Option β} {l : List α} {y : List β} (e : l.mapM f = some y) :
    y.length = l.length ∧ ∀ n (h : n < l.length), ∃ b, f l[n] = some b ∧ y[n]? = some b := by
  induction l generalizing y with
  | nil => simp at e; simp [e]
  | cons a l ih =>
    simp only [List.mapM_cons, Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at e
    obtain ⟨b, hb, z, hz, rfl⟩ := e
    refine ⟨by simp [(ih hz).1], fun n h => ?_⟩
    cases n with
    | zero => exact ⟨b, hb, rfl⟩
    | succ n => simpa using (ih hz).2 n (by simpa using h)

theorem pad_p_spec (x : U64) (v : Slice (mldsa.keccak.Stream × Bool)) {pads y z} (hx : IsP x z) (hv : Reading v.val pads 0)
    (e : padP pads = some y) : list.pad_p x v ⦃ r v' => IsP r (z + y) ∧ v'.val.length = v.val.length ⦄ := by
  obtain ⟨all, ha, rfl⟩ := Option.map_eq_some_iff.1 e
  obtain ⟨la, get⟩ := mapM_take ha
  have len := hv.length_eq
  unfold list.pad_p list.pad_p_loop
  refine index_loop _ (fun k (a : U64 × Slice (mldsa.keccak.Stream × Bool)) =>
    (a.2.val.length = v.val.length ∧ a.2.val.drop k = v.val.drop k) ∧ IsP a.1 (z + (all.take k).sum)) _ _ _ _
    (by simp) ⟨⟨rfl, rfl⟩, by simpa using hx⟩ ?_ ?_
  · rintro j it it' ⟨a, w⟩ hj e ⟨⟨h0, h1⟩, h2⟩
    have hj : j.val < v.val.length := by simpa using hj
    dsimp only at h0 h1 h2
    have ej : w.val[j.val]'(h0 ▸ hj) = v.val[j.val] := drop_at h1 _ _
    obtain ⟨b, hb, eb⟩ := get j.val (len ▸ hj)
    obtain ⟨⟨n, next⟩, hn, rfl⟩ := Option.map_eq_some_iff.1 hb
    simp only [list.pad_p_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    rw [slice_mut_eq w j (h0 ▸ hj), ej, bind_tc_ok]
    have g := hv.at hj
    generalize v.val[j.val] = y at g
    obtain ⟨st, plus⟩ := y
    refine spec_bind (Large.drawP_spec st g.1 hn) fun ⟨pad, st'⟩ ⟨hp, _⟩ => ?_
    have ip : IsP pad (n : Fp) := Large.isP_of_val hp (Large.belowP_far hn).1
    have keep : (w.set j (st', plus)).val.length = v.val.length ∧ (w.set j (st', plus)).val.drop (j.val + 1) = v.val.drop (j.val + 1) :=
      ⟨by simpa using h0, by simpa only [Slice.set_val_eq] using drop_set h1 _⟩
    have sum : (all.take (j.val + 1)).sum = (all.take j.val).sum + signed plus (n : Fp) := by
      rw [List.take_add_one, eb, List.sum_append, ← g.2]; simp
    simp only [uncurry_apply_pair]
    rw [Shelf.slice_index_eq _ j (keep.1 ▸ hj), bind_tc_ok]
    simp only [Slice.set_val_eq, List.getElem_set_self, uncurry_apply_pair]
    split <;> rename_i c
    · refine spec_bind (Large.addP a pad h2 ip) fun r hr => (spec_ok _).2 ⟨_, rfl, keep, ?_⟩
      rwa [sum, signed, if_pos c, ← add_assoc]
    · refine spec_bind (Large.subP a pad h2 ip) fun r hr => (spec_ok _).2 ⟨_, rfl, keep, ?_⟩
      rwa [sum, signed, if_neg c, ← add_assoc, ← sub_eq_add_neg]
  · rintro it it' ⟨a, w⟩ e ⟨⟨h0, -⟩, h2⟩
    simp only [list.pad_p_loop.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, by rwa [List.take_of_length_le (by simp [la, len])] at h2, h0⟩

end Refine.Frazil.Proof.Lists
