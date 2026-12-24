import Refine.RimeEarned.Proof.Groups.Class
import Refine.RimeEarned.Proof.Groups.Tools
/-! # The calls of describe.rs -/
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
structure IsDesc (x : groups.describe.Description) (d : Description) : Prop where
  (cls : IsClass x.class d.ρ) (text : bytes x.bytes.val = d.bytes) (did : bytes x.did.val = d.did) (dealt : x.dealt = d.dealt)
  (len : d.bytes.length = d.keysAt + 4160 * d.ρ.N) (valid : ∀ j < d.ρ.N, ∀ l < j, d.both j ≠ d.both l)
/-- A description of its length, before the tests on its keys. -/
structure IsText (x : groups.describe.Description) (d : Description) : Prop where
  (cls : IsClass x.class d.ρ) (text : bytes x.bytes.val = d.bytes) (dealt : x.dealt = d.dealt)
  (len : d.bytes.length = d.keysAt + 4160 * d.ρ.N)
variable {x : groups.describe.Description} {d : Description}
theorem IsDesc.toText (h : IsDesc x d) : IsText x d := ⟨h.cls, h.text, h.dealt, h.len⟩
theorem seed_spec {N : Usize} (l : Slice U8) (t : String) (ht : bytes l.val = ascii t) (h0 : l.val ≠ []) (hl : l.val.length ≤ 40)
    (s : Array U8 64#usize) (out : Array U8 N) : (do
      let x ← mldsa.keccak.Xof.labelled l
      let x1 ← mldsa.keccak.Xof.with x s.to_slice
      let s2 ← mldsa.keccak.Xof.finish x1
      let (s3, back) ← core.array.Array.index_mut (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeFullSlice U8)) out ()
      let (_, s4) ← mldsa.keccak.Stream.squeeze s2 s3
      ok (back s4)) ⦃ r => bytes r.val = first (cshake256 (ascii t) (bytes s.val)) N.val ⦄ := by
  refine spec_bind (Mldsa.labelled_spec l h0 (by omega)) fun x hx => spec_bind (Mldsa.with_spec x _ hx) fun y hy =>
    spec_bind (Mldsa.finish_spec y hy) fun z hz => squeeze_array ?_ out
  rwa [Mldsa.labelled_eq _ _ (by rwa [Ne, ← bytes_nil, bytes_inj]), ht, Array.val_to_slice] at hz
theorem identity_seed_spec (s) : groups.describe.identity_seed s ⦃ r => bytes r.val = identitySeed (bytes s.val) ⦄ := by
  unfold groups.describe.identity_seed
  step as ⟨o, ho⟩
  simp only [lift, bind_tc_ok]
  exact seed_spec _ "glaze/enrol-identity" (by rw [Array.val_to_slice]; decide) (by simp) (by simp) s o
theorem kem_seed_spec (s) : groups.describe.kem_seed s ⦃ r => bytes r.val = kemSeed (bytes s.val) ⦄ := by
  unfold groups.describe.kem_seed
  step as ⟨o, ho⟩
  simp only [lift, bind_tc_ok]
  exact seed_spec _ "glaze/enrol-kem" (by rw [Array.val_to_slice]; decide) (by simp) (by simp) s o
theorem dealer_key_spec (C : Laws φ) (s) : groups.describe.dealer_key s
    ⦃ (Gives (fun r y => Same r y ∧ y.length = 2592) · (dealerKey φ (bytes s.val))) ⦄ := by
  unfold groups.describe.dealer_key dealerKey
  simp only [lift, bind_tc_ok]
  refine spec_bind (same_bytes (arr_bytes rfl) (arr_bytes (zeros_bytes _))) fun b hb => gate (by rw [hb, not_not]; rfl) rfl fun _ => ?_
  refine spec_bind (identity_seed_spec s) fun w hw => spec_bind (C.identity w) fun vk hv => ?_
  rw [hw] at hv
  have := length_of hv.2
  exact gate' (by rw [UScalar.eq_equiv, identity_val, ← this]; simp) rfl fun e => (spec_ok _).2 ⟨hv.2, e⟩
theorem enrol_spec (C : Laws φ) (s) : groups.describe.enrol s ⦃ (Gives Same · (enrol φ (bytes s.val))) ⦄ := by
  unfold groups.describe.enrol enrol
  simp only [wipe.Wiped.new, bind_tc_ok]
  rw [map_eq_pure_bind]
  refine spec_bind (dealer_key_spec C s) fun r hr => try_then hr residual_err fun a b _ ⟨h1, h2⟩ => ?_
  refine spec_bind (kem_seed_spec s) fun w hw => spec_bind (C.ek w) fun v ⟨v1, v2⟩ => ?_
  rw [hw] at v2
  have := length_of v2
  have v1 : v.val.length = 1568 := v1
  exact spec_bind (join_bytes (deref_bytes h1) (deref_bytes v2) (by omega)) fun r hr => (spec_ok _).2 hr
theorem head_val : groups.describe.HEAD ⦃ r => r.val = 77 ⦄ := by
  have := usize_big
  unfold groups.describe.HEAD; step*
theorem enrolment_val : groups.describe.ENROLMENT ⦃ r => r.val = 4160 ⦄ := by
  have := usize_big; have := identity_val; have := kem_val
  unfold groups.describe.ENROLMENT; step; omega
theorem whole_spec (keys : Slice (alloc.vec.Vec U8)) : groups.describe.whole keys ⦃ r => r = true ↔ ∀ e ∈ owned keys.val, e.length = 4160 ⦄ := by
  unfold groups.describe.whole groups.describe.whole_loop
  refine spec_mono (all_loop _ (fun j => (keys.val[j]!).val.length = 4160) _ _ _ (by simp) ?_ ?_) fun r hr => ?_
  · intro j it it' b _ hj e
    simp only [groups.describe.whole_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    refine spec_bind (slice_index keys j (by simpa using hj)) fun v hv => spec_bind enrolment_val fun n hn => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [← hv, ← hn]; simp [UScalar.eq_equiv]
  · intro it it' b e
    simp only [groups.describe.whole_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
  · rw [hr]
    simp only [owned, List.forall_mem_map, bytes_length, true_and]
    exact ⟨fun h v hv => by obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv; simpa [hj] using h j (by simp) (by simpa using hj),
      fun h j _ hj => h _ (get_mem (by simpa using hj))⟩
theorem join_keys (keys : Slice (alloc.vec.Vec U8)) (hk : keys.length < 2 ^ 16) (hw : ∀ e ∈ owned keys.val, e.length = 4160)
    (out : alloc.vec.Vec U8) {y} (ho : bytes out.val = y) (hy : y.length ≤ 2 ^ 16) :
    groups.describe.describe_loop ⟨0#usize, keys.len⟩ keys out ⦃ r => bytes r.val = y ++ (owned keys.val).flatten ⦄ := by
  unfold groups.describe.describe_loop
  refine index_loop _ (fun k (r : alloc.vec.Vec U8) => bytes r.val = y ++ ((owned keys.val).take k).flatten ∧
    (((owned keys.val).take k).flatten).length = 4160 * k) _ _ _ _ (by simp) ⟨by simp [ho], by simp⟩ ?_ ?_
  · rintro j it it' r hj e ⟨h1, h2⟩
    have hj : j.val < keys.val.length := by simpa using hj
    have hk : keys.val.length < 2 ^ 16 := hk
    have hj' : j.val < (owned keys.val).length := by rwa [owned_length]
    simp only [groups.describe.describe_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    refine spec_bind (slice_index keys j hj) fun v hv => ?_
    have ev : bytes v.val = (owned keys.val)[j.val]! := by rw [hv, getElem!_pos keys.val _ hj, owned_get]
    have lv := hw _ (get_mem hj')
    refine spec_bind (extend_bytes h1 (deref_bytes ev) (by rw [List.length_append, h2, lv]; omega)) fun r' hr => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [hr, take_succ_get _ _ hj', List.flatten_append, List.length_append, h2, List.flatten_singleton, lv]
    exact ⟨List.append_assoc .., by omega⟩
  · rintro it it' r e ⟨h1, -⟩
    simp only [groups.describe.describe_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by rw [h1, List.take_of_length_le (by simp [owned_length])]⟩
omit [rime_earned.Ext] in
theorem cd_length (ρ : Row) : (cd ρ).length = 64 := first_length ..
theorem describe_tail {r c} (h : IsRow r ρ) (hc : IsClass c ρ) (serial : U64) (keys : Slice (alloc.vec.Vec U8)) (hk : keys.length < 2 ^ 16)
    (hw : ∀ e ∈ owned keys.val, e.length = 4160) (byte : U8) (dealer : alloc.vec.Vec U8) (hd : dealer.val.length ≤ 2592) : (do
      let out ← pack.join (Array.make 5#usize [groups.describe.VERSION, byte, r.number, UScalar.cast .U8 r.t, UScalar.cast .U8 r.n]).to_slice
        (core.num.U64.to_le_bytes serial).to_slice
      let a1 ← groups.class.Class.digest c
      let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out a1.to_slice
      let out2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 (alloc.vec.Vec.deref dealer)
      groups.describe.describe_loop ⟨0#usize, keys.len⟩ keys out2) ⦃ v => bytes v.val =
        [5, byte.val, ρ.number, ρ.T, ρ.N].flatMap (le 1) ++ le 8 serial.val ++ cd ρ ++ bytes dealer.val ++ (owned keys.val).flatten ⦄ := by
  have := hc.three.nums
  have et : (UScalar.cast .U8 r.t).val = ρ.T := by rw [← h.t, UScalar.cast_val_eq, Nat.mod_eq_of_lt (by rw [h.t]; simp; omega)]
  have en : (UScalar.cast .U8 r.n).val = ρ.N := by rw [← h.n, UScalar.cast_val_eq, Nat.mod_eq_of_lt (by rw [h.n]; simp; omega)]
  have e5 : groups.describe.VERSION.val = 5 := by unfold groups.describe.VERSION; rfl
  have e0 : bytes (Array.make 5#usize [groups.describe.VERSION, byte, r.number, UScalar.cast .U8 r.t, UScalar.cast .U8 r.n]).to_slice.val =
      [5, byte.val, ρ.number, ρ.T, ρ.N].flatMap (le 1) := by
    rw [← et, ← en, ← h.number, show (5 : ℕ) :: _ = groups.describe.VERSION.val :: _ by rw [e5]]
    simp only [List.flatMap_cons, List.flatMap_nil, le_one]; simp
  refine spec_bind (join_bytes e0 (arr_bytes (u64_to_le serial)) (by simp)) fun o ho => spec_bind (class_digest hc) fun a ha => ?_
  refine spec_bind (extend_bytes ho (arr_bytes ha) (by simp [cd_length])) fun o1 h1 => ?_
  refine spec_bind (extend_bytes h1 (deref_bytes rfl) (by simp [cd_length]; omega)) fun o2 h2 => ?_
  exact join_keys keys hk hw o2 h2 (by simp [cd_length]; omega)
theorem describe_spec {r} (h : IsRow r ρ) (use) (serial : U64) (keys : Slice (alloc.vec.Vec U8)) (hk : keys.length < 2 ^ 16) :
    groups.describe.describe r use serial keys
      ⦃ (Same · (written ρ (match use with | .Runs => none | .Deal vk => some (bytes vk.val)) serial.val (owned keys.val))) ⦄ := by
  have := usize_big; have := identity_val
  have e1 : groups.describe.RUNS = 1#u8 := by unfold groups.describe.RUNS; rfl
  have e2 : groups.describe.DEAL = 2#u8 := by unfold groups.describe.DEAL; rfl
  unfold groups.describe.describe written Same
  cases use <;> simp only [groups.describe.use_bytes, vec_clone, bind_tc_ok, uncurry_apply_pair] <;>
    refine spec_bind (class_of_spec h) fun o ho => ?_ <;> split_ifs at ho with hk3
  · obtain ⟨c, rfl, hc⟩ := ho
    refine spec_bind (whole_spec keys) fun b hb => ?_
    by_cases c1 : b = true
    · rw [if_pos c1, if_pos ⟨hk3, hb.1 c1, by simp⟩]
      simp only [lift, bind_tc_ok, uncurry_apply_pair]
      step as ⟨i, hi⟩
      · simp [e1, e2, bool_size]
      rw [if_neg (by simp [UScalar.eq_equiv, hi, e1, e2, bool_size])]
      exact spec_mono (describe_tail h hc serial keys hk (hb.1 c1) _ _ (by simp)) fun v hv => by simpa [e1] using hv
    · rw [if_neg c1, if_neg fun c => c1 (hb.2 c.2.1)]; exact (spec_ok _).2 rfl
  · subst ho; rw [if_neg fun c => hk3 c.1]; exact (spec_ok _).2 rfl
  · next vk =>
    obtain ⟨c, rfl, hc⟩ := ho
    refine spec_bind (whole_spec keys) fun b hb => ?_
    by_cases c1 : b = true
    · rw [if_pos c1]
      simp only [lift, bind_tc_ok]
      step as ⟨i, hi⟩
      · simp [bool_size]; omega
      have hi : i.val = 2592 := by simp [bool_size] at hi; omega
      by_cases c2 : vk.val.length = 2592
      · rw [if_neg (by simp [UScalar.eq_equiv, hi, c2]), if_pos ⟨hk3, hb.1 c1, by simpa using c2⟩]
        exact spec_mono (describe_tail h hc serial keys hk (hb.1 c1) _ _ c2.le) fun v hv => by simpa [e2] using hv
      · rw [if_pos (by simp [UScalar.eq_equiv, hi, c2]), if_neg fun c => c2 (by simpa using c.2.2)]
        exact (spec_ok _).2 rfl
    · rw [if_neg c1, if_neg fun c => c1 (hb.2 c.2.1)]; exact (spec_ok _).2 rfl
  · subst ho; rw [if_neg fun c => hk3 c.1]; exact (spec_ok _).2 rfl
theorem did_spec (b : Slice U8) : groups.describe.description_id b ⦃ r => bytes r.val = didOf (bytes b.val) ⦄ := by
  unfold groups.describe.description_id
  simp only [lift, bind_tc_ok]
  exact spec_bind (hk_spec _ "description" (by rw [Array.val_to_slice]; decide) (by simp)) fun x hx =>
    spec_bind (hx.with b) fun y hy => hy.digest
theorem keys_at_spec (x : groups.describe.Description) (h : x.dealt = d.dealt) :
    groups.describe.Description.keys_at x ⦃ r => r.val = d.keysAt ∧ 77 ≤ d.keysAt ∧ d.keysAt ≤ 2669 ⦄ := by
  have := usize_big; have := identity_val
  have hb := bool_size x.dealt
  unfold groups.describe.Description.keys_at Description.keysAt
  simp only [lift, bind_tc_ok]
  rw [← h]
  have : x.dealt.toNat ≤ 1 := Bool.toNat_le _
  step as ⟨i, hi⟩
  rw [hb] at hi
  refine spec_bind head_val fun n hn => ?_
  step as ⟨j, hj⟩
  revert hi
  cases x.dealt <;> simp <;> omega
theorem both_spec (h : IsText x d) (j : Usize) (hj : j.val < d.ρ.N) :
    groups.describe.Description.both x j ⦃ r => bytes r.val = d.both j.val ∧ (d.both j.val).length = 4160 ⦄ := by
  have := usize_big; have := h.cls.three.nums; have := h.len
  unfold groups.describe.Description.both
  refine spec_bind (keys_at_spec x h.dealt) fun a ⟨ha, _⟩ => spec_bind enrolment_val fun n hn => ?_
  step as ⟨i, hi⟩
  · rw [hn]; omega
  rw [hn] at hi
  have : a.val + i.val + 4160 ≤ Usize.max := by omega
  step as ⟨b, hb⟩
  refine spec_bind enrolment_val fun n' hn' => ?_
  step as ⟨e, he⟩
  refine spec_mono (vec_part h.text b e (n := 4160) (by omega) (by omega)) fun r hr => ⟨?_, part_length _ (by omega)⟩
  rw [hr, hb, ha, hi]; rfl
theorem identity_text (h : IsText x d) (j : Usize) (hj : j.val < d.ρ.N) :
    groups.describe.Description.identity x j ⦃ r => bytes r.val = d.identity j.val ⦄ := by
  unfold groups.describe.Description.identity
  exact spec_bind (both_spec h j hj) fun s ⟨h1, h2⟩ => spec_mono (slice_to h1 _ (by rw [identity_val]; omega)) fun r hr => by
    rw [hr, identity_val]; rfl
theorem kem_text (h : IsText x d) (j : Usize) (hj : j.val < d.ρ.N) :
    groups.describe.Description.kem x j ⦃ r => bytes r.val = d.kem j.val ∧ r.length = 1568 ⦄ := by
  unfold groups.describe.Description.kem
  refine spec_bind (both_spec h j hj) fun s ⟨h1, h2⟩ => spec_mono (slice_from h1 _ (by rw [identity_val]; omega)) fun r hr => ?_
  rw [identity_val] at hr
  exact ⟨hr, by rw [Slice.length, length_of hr, List.length_drop, h2]⟩
theorem dealer_text (h : IsText x d) : groups.describe.Description.dealer x ⦃ r => bytes r.val = d.dealer ⦄ := by
  have := h.len
  unfold groups.describe.Description.dealer
  refine spec_bind (keys_at_spec x h.dealt) fun a ⟨ha, _⟩ => spec_bind head_val fun n hn => ?_
  exact spec_mono (vec_part h.text n a (n := d.keysAt - 77) (by omega) (by omega)) fun r hr => by rw [hr, hn]; rfl
theorem identity_spec (h : IsDesc x d) (j : Usize) (hj : j.val < d.ρ.N) :
    groups.describe.Description.identity x j ⦃ r => bytes r.val = d.identity j.val ⦄ := identity_text h.toText j hj
theorem kem_spec (h : IsDesc x d) (j : Usize) (hj : j.val < d.ρ.N) :
    groups.describe.Description.kem x j ⦃ r => bytes r.val = d.kem j.val ∧ r.length = 1568 ⦄ := kem_text h.toText j hj
theorem dealer_spec (h : IsDesc x d) : groups.describe.Description.dealer x ⦃ r => bytes r.val = d.dealer ⦄ := dealer_text h.toText
theorem fresh_spec (h : IsText x d) (j : Usize) (hj : j.val < d.ρ.N) : groups.describe.Description.fresh_keys x j
    ⦃ r => r = true ↔ d.identity j.val ≠ d.dealer ∧ ∀ l < j.val, d.identity j.val ≠ d.identity l ∧ d.kem j.val ≠ d.kem l ⦄ := by
  unfold groups.describe.Description.fresh_keys groups.describe.Description.fresh_keys_loop
  refine spec_bind (identity_text h j hj) fun s hs => spec_bind (dealer_text h) fun s1 h1 => spec_bind (same_bytes hs h1) fun b hb => ?_
  refine spec_mono (all_loop _ (fun l => d.identity j.val ≠ d.identity l ∧ d.kem j.val ≠ d.kem l) _ _ _ (by simp) ?_ ?_) fun r hr => ?_
  · intro l it it' f _ hl e
    simp only [groups.describe.Description.fresh_keys_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    refine spec_bind (identity_text h j hj) fun u hu => spec_bind (identity_text h l (by omega)) fun u1 g1 =>
      spec_bind (same_bytes hu g1) fun c hc => ?_
    split_ifs with q
    · simp only [bind_tc_ok]; exact (spec_ok _).2 ⟨_, rfl, by simp [hc.1 q]⟩
    · simp only [bind_assoc]
      refine spec_bind (kem_text h j hj) fun k hk => spec_bind (kem_text h l (by omega)) fun k1 g2 =>
        spec_bind (same_bytes hk.1 g2.1) fun c2 hc2 => ?_
      simp only [bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by simp [← hc, ← hc2, q]⟩
  · intro it it' f e
    simp only [groups.describe.Description.fresh_keys_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
  · rw [hr, Ne, ← hb]; simp
theorem distinct_spec (h : IsText x d) : groups.describe.Description.distinct x
    ⦃ r => r = true ↔ ∀ j < d.ρ.N, d.identity j ≠ d.dealer ∧ ∀ l < j, d.identity j ≠ d.identity l ∧ d.kem j ≠ d.kem l ⦄ := by
  unfold groups.describe.Description.distinct groups.describe.Description.distinct_loop
  refine spec_bind (class_n h.cls) fun n hn => ?_
  refine spec_mono (all_loop _ (fun j => d.identity j ≠ d.dealer ∧ ∀ l < j, d.identity j ≠ d.identity l ∧ d.kem j ≠ d.kem l) _ _ _
    (by simp) ?_ ?_) fun r hr => by rw [hr, hn]; simp
  · intro j it it' f _ hj e
    simp only [groups.describe.Description.distinct_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    exact spec_bind (fresh_spec h j (by omega)) fun b hb => (spec_ok _).2 ⟨_, rfl, by rw [Bool.and_eq_true, hb]⟩
  · intro it it' f e
    simp only [groups.describe.Description.distinct_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
theorem invalid_spec (C : Laws φ) (h : IsText x d) : groups.describe.Description.invalid x
    ⦃ r => r.val = ((List.range d.ρ.N).find? fun j => ¬ φ.valid (d.kem j)).getD d.ρ.N ⦄ := by
  unfold groups.describe.Description.invalid groups.describe.Description.invalid_loop
  refine spec_bind (class_n h.cls) fun n hn => spec_bind (class_n h.cls) fun n' hn' => ?_
  refine index_loop _ (fun k (r : Usize) => r.val = ((List.range k).find? fun j => ¬ φ.valid (d.kem j)).getD d.ρ.N) _ _ _ _ (by simp)
    (by simpa using hn) ?_ ?_
  · intro j it it' f hj e hf
    simp only [groups.describe.Description.invalid_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    refine spec_bind (class_n h.cls) fun n2 h2 => ?_
    rw [List.range_succ, List.find?_append]
    rcases q : (List.range j.val).find? fun j => ¬ φ.valid (d.kem j) with _ | u
    · rw [q] at hf
      rw [if_pos (UScalar.eq_of_val_eq (by rw [hf, h2]; rfl))]
      refine spec_bind (kem_text h j (by omega)) fun s hs => spec_bind (C.valid s hs.2) fun b hb => ?_
      rw [hs.1] at hb
      split_ifs with c
      · exact (spec_ok _).2 ⟨_, rfl, by simp [← hb, c, hf]⟩
      · exact (spec_ok _).2 ⟨_, rfl, by simp [← hb, c]⟩
    · rw [q] at hf
      have := List.mem_range.1 (List.mem_of_find?_eq_some q)
      rw [if_neg fun z => by rw [z, h2] at hf; simp at hf; omega]
      exact (spec_ok _).2 ⟨_, rfl, by simpa using hf⟩
  · intro it it' f e hf
    simp only [groups.describe.Description.invalid_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [hn'] at hf⟩
theorem byte_at (b : Slice U8) (i : Usize) (h : i.val < b.val.length) : b.index_usize i ⦃ r => r.val = num (bytes b.val) i.val 1 ⦄ := by
  step as ⟨r, hr⟩
  rw [num, ← bytes_part, part, List.drop_eq_getElem_cons h, List.take_succ_cons, List.take_zero, hr]
  exact (number_one _).symm
theorem read_class_spec (b : Slice U8) (hb : 77 ≤ b.val.length) : groups.describe.read_class b ⦃ (Gives IsClass · (do
    let ρ ← must .malformed ((Row.find (num (bytes b.val) 2 1)).filter (·.kind = .groups))
    need (num (bytes b.val) 0 1 = 5 ∧ (num (bytes b.val) 1 1 = 1 ∨ num (bytes b.val) 1 1 = 2) ∧ num (bytes b.val) 3 1 = ρ.T ∧
      num (bytes b.val) 4 1 = ρ.N) .malformed
    need (part (bytes b.val) 13 64 = cd ρ) .refused
    pure ρ)) ⦄ := by
  have e5 : groups.describe.VERSION.val = 5 := by unfold groups.describe.VERSION; rfl
  have e1 : groups.describe.RUNS.val = 1 := by unfold groups.describe.RUNS; rfl
  have e2 : groups.describe.DEAL.val = 2 := by unfold groups.describe.DEAL; rfl
  unfold groups.describe.read_class
  refine spec_bind (byte_at b _ (by simp; omega)) fun i hi => spec_bind (find_spec i) fun o ho => ?_
  rw [hi, show (2#usize).val = 2 from rfl] at ho
  generalize Row.find _ = y at ho ⊢
  cases ho with
  | none => simp only [bind_tc_ok]; exact (spec_ok _).2 rfl
  | @some r ρ hr =>
    refine spec_bind (class_of_spec hr) fun o ho => ?_
    split_ifs at ho with k3
    swap
    · subst ho; rw [Option.filter_some, if_neg (by simpa using k3)]; exact (spec_ok _).2 rfl
    obtain ⟨c, rfl, hc⟩ := ho
    rw [Option.filter_some, if_pos (by simpa using k3), must_some, ok_bind]
    have last : (do
        let i7 ← groups.describe.HEAD
        let s ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) b { start := 13#usize, «end» := i7 }
        let a ← groups.class.Class.digest c
        let b1 ← wipe.same s a.to_slice
        if b1 then ok (core.result.Result.Ok c) else ok (core.result.Result.Err Abort.Refused))
        ⦃ (Gives IsClass · (need (part (bytes b.val) 13 64 = cd ρ) .refused >>= fun _ => pure ρ)) ⦄ :=
      spec_bind head_val fun n hn => spec_bind (slice_part rfl _ n (n := 64) hn (by simp; omega)) fun s hs =>
        spec_bind (class_digest hc) fun a ha => spec_bind (same_bytes hs (arr_bytes ha)) fun b1 h1 =>
          gate' h1 rfl fun _ => (spec_ok _).2 hc
    simp only [lift, bind_tc_ok]
    refine spec_bind (byte_at b _ (by simp; omega)) fun i1 h1 => spec_bind (class_t hc) fun t ht => ?_
    refine spec_bind (Pₘ := fun z : Bool => z = true ↔ num (bytes b.val) 3 1 = ρ.T ∧ num (bytes b.val) 4 1 = ρ.N) ?_ fun z hz => ?_
    · have h1 : (core.convert.num.FromUsizeU8.from i1).val = num (bytes b.val) 3 1 := by simpa using h1
      split_ifs with c1
      · refine spec_bind (byte_at b _ (by simp; omega)) fun i4 h4 => spec_bind (class_n hc) fun n hn => (spec_ok _).2 ?_
        have h4 : (core.convert.num.FromUsizeU8.from i4).val = num (bytes b.val) 4 1 := by simpa using h4
        rw [decide_eq_true_iff, UScalar.eq_equiv, h4, hn, ← h1, c1, ht]; simp
      · exact (spec_ok _).2 ⟨fun q => (by cases q), fun q => absurd (UScalar.eq_of_val_eq (by rw [h1, ht, q.1])) c1⟩
    refine spec_bind (byte_at b _ (by simp; omega)) fun i4 h4 => ?_
    have h4 : i4.val = num (bytes b.val) 0 1 := h4
    split_ifs with c0 c1
    · rw [need_neg fun q => by simp [UScalar.eq_equiv, h4, e5, q.1] at c0]; exact (spec_ok _).2 rfl
    all_goals have c0 : num (bytes b.val) 0 1 = 5 := by simpa [UScalar.eq_equiv, h4, e5] using c0
    all_goals refine spec_bind (byte_at b _ (by simp; omega)) fun i5 h5 => ?_
    all_goals have h5 : i5.val = num (bytes b.val) 1 1 := h5
    · split_ifs with d1
      · refine spec_bind (byte_at b _ (by simp; omega)) fun i6 h6 => ?_
        have h6 : i6.val = num (bytes b.val) 1 1 := h6
        split_ifs with d2
        · rw [need_neg fun q => by rcases q.2.1 with w | w <;> simp [UScalar.eq_equiv, h5, h6, e1, e2, w] at d1 d2]
          exact (spec_ok _).2 rfl
        · rw [need_pos ⟨c0, .inr (by simpa [UScalar.eq_equiv, h6, e2] using d2), hz.1 c1⟩]; exact last
      · rw [need_pos ⟨c0, .inl (by simpa [UScalar.eq_equiv, h5, e1] using d1), hz.1 c1⟩]; exact last
    · rw [need_neg fun q => c1 (hz.2 q.2.2)]
      split_ifs
      · exact spec_bind (byte_at b _ (by simp; omega)) fun i6 h6 => by split_ifs <;> exact (spec_ok _).2 rfl
      · exact (spec_ok _).2 rfl
omit [rime_earned.Ext] in section
/-- The tests of (G0) after the head. -/
def keyTests (φ : Fns) (d : Description) : Except Why Description :=
  need (d.bytes.length = d.keysAt + 4160 * d.ρ.N) .malformed >>= fun _ =>
    match (List.range d.ρ.N).find? (fun j => ¬ φ.valid (d.kem j)) with
    | some j => .error (.party j)
    | none => need (∀ j < d.ρ.N, d.identity j ≠ d.dealer ∧ ∀ l < j, d.identity j ≠ d.identity l ∧ d.kem j ≠ d.kem l) .nobody >>= fun _ => pure d
theorem describe_eq (b : Bytes) : describe φ b = need (77 ≤ b.length) .malformed >>= fun _ => (do
    let ρ ← must .malformed ((Row.find (num b 2 1)).filter (·.kind = .groups))
    need (num b 0 1 = 5 ∧ (num b 1 1 = 1 ∨ num b 1 1 = 2) ∧ num b 3 1 = ρ.T ∧ num b 4 1 = ρ.N) .malformed
    need (part b 13 64 = cd ρ) .refused
    pure ρ) >>= fun ρ => keyTests φ ⟨b, ρ, num b 1 1 = 2⟩ := by
  simp only [describe, bind_assoc, pure_bind, keyTests]
  rfl
end
theorem read_spec (C : Laws φ) (b : Slice U8) : groups.describe.Description.read b ⦃ (Gives IsDesc · (describe φ (bytes b.val))) ⦄ := by
  have := usize_big
  have e2 : groups.describe.DEAL.val = 2 := by unfold groups.describe.DEAL; rfl
  unfold groups.describe.Description.read
  rw [describe_eq]
  refine spec_bind head_val fun n hn => gate (by simp [UScalar.lt_equiv, hn]) rfl fun hb => ?_
  rw [bytes_length] at hb
  refine spec_bind (read_class_spec b hb) fun r hr => ?_
  refine try_then hr residual_err ?_
  intro c ρ _ hc
  have := hc.three.nums
  refine spec_bind (vec_bytes rfl) fun v hv => spec_bind (did_spec b) fun a ha => spec_bind (byte_at b _ (by simp; omega)) fun i2 h2 => ?_
  have h2 : decide (i2 = groups.describe.DEAL) = decide (num (bytes b.val) 1 1 = 2) := by
    rw [← show i2.val = num (bytes b.val) 1 1 from h2, ← e2]; simp [UScalar.eq_equiv]
  dsimp only
  generalize hd : (⟨bytes b.val, ρ, num (bytes b.val) 1 1 = 2⟩ : Description) = d
  have d1 : d.bytes = bytes b.val := by rw [← hd]
  have d2 : d.ρ = ρ := by rw [← hd]
  have d3 : decide (i2 = groups.describe.DEAL) = d.dealt := by rw [← hd, h2]
  subst d2
  refine spec_bind (keys_at_spec (d := d) _ d3) fun k ⟨hk, _⟩ => spec_bind (class_n hc) fun n1 h1 => spec_bind enrolment_val fun en hen => ?_
  step as ⟨i7, h7⟩
  · rw [hen]; omega
  rw [hen, h1] at h7
  have : k.val + i7.val ≤ Usize.max := by omega
  step as ⟨i8, h8⟩
  unfold keyTests
  refine gate (by rw [ne_len, h8, hk, h7, d1]) rfl fun hl => ?_
  have tx : IsText ⟨v, c, a, decide (i2 = groups.describe.DEAL)⟩ d := ⟨hc, hv.trans d1.symm, d3, hl⟩
  refine spec_bind (invalid_spec C tx) fun bad hbad => spec_bind (class_n hc) fun n2 h9 => ?_
  rcases q : (List.range d.ρ.N).find? fun j => ¬ φ.valid (d.kem j) with _ | u <;> rw [q] at hbad <;> dsimp only
  · rw [if_neg (by simp [UScalar.lt_equiv, hbad, h9])]
    refine spec_bind (distinct_spec tx) fun z hz => gate' hz rfl fun hq => (spec_ok _).2
      ⟨hc, tx.text, by rw [ha, ← d1]; rfl, d3, tx.len, fun j hj l hl e => ((hq j hj).2 l hl).1 ?_⟩
    rw [Description.identity, e]; rfl
  · have := List.mem_range.1 (List.mem_of_find?_eq_some q)
    have hbad : bad.val = u := hbad
    rw [if_pos (by simp [UScalar.lt_equiv, hbad, h9]; omega)]
    simp only [lift, bind_tc_ok]
    exact (spec_ok _).2 (congrArg Why.party (by rw [cast16 _ (by omega), hbad]))
theorem for_deal_spec (C : Laws φ) (b : Slice U8) : groups.deal.for_deal b ⦃ (Gives IsDesc · (forDeal φ (bytes b.val))) ⦄ := by
  unfold groups.deal.for_deal forDeal
  exact spec_bind (read_spec C b) fun r hr => try_then hr residual_err fun a y _ h => gate' (by rw [h.dealt]) rfl fun _ => (spec_ok _).2 h
theorem for_runs_spec (C : Laws φ) (b : Slice U8) : groups.public.for_runs b ⦃ (Gives IsDesc · (forRuns φ (bytes b.val))) ⦄ := by
  unfold groups.public.for_runs forRuns
  exact spec_bind (read_spec C b) fun r hr => try_then hr residual_err fun a y _ h => gate (by rw [h.dealt, not_not]) rfl fun _ => (spec_ok _).2 h
end Refine.RimeEarned.Groups
