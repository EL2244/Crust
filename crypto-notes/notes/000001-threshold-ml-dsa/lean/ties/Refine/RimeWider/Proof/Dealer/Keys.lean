import Refine.RimeWider.Proof.Group
/-! # The dealer's tests of enrolments, and its lists of bytes -/
noncomputable section
namespace Refine.RimeWider
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar rime_wider
open Common hiding fixed part
open Fips204 (part)
open AllLive.Tie (Stream first blocks unpackAt word fqs IsMat IsPick chal Picked hat polys)
open AllLive (coef shift wt Filter)
open Refine.Mldsa (Poly SignedPoly Under Red AllUnder AllRed Written IsMatrix IsPublicOn)
open Refine.Gauss (IsShape flat)
open AllLive.Tie (slice_index vec_index slice_range vec_range vec_range_mut get_set)
namespace Dealer

section Slices
variable {T : Type}
theorem slice_to (s : Slice T) (b : Usize) (hb : b.val ≤ s.val.length) :
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice T) s ⟨b⟩ ⦃ x => x.val = s.val.take b.val ⦄ := by
  step as ⟨x, h, _⟩
  rw [h, List.slice]; simp
theorem slice_from (s : Slice T) (a : Usize) (ha : a.val ≤ s.val.length) :
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice T) s ⟨a⟩ ⦃ x => x.val = s.val.drop a.val ⦄ := by
  step as ⟨x, h, _⟩
  exact h
theorem vec_from (s : alloc.vec.Vec T) (a : Usize) (ha : a.val ≤ s.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice T) s ⟨a⟩ ⦃ x => x.val = s.val.drop a.val ⦄ :=
  slice_from s.slice a ha
theorem vec_to (s : alloc.vec.Vec T) (b : Usize) (hb : b.val ≤ s.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice T) s ⟨b⟩ ⦃ x => x.val = s.val.take b.val ⦄ :=
  slice_to s.slice b hb
theorem vec_from_mut (v : alloc.vec.Vec T) (a : Usize) (ha : a.val ≤ v.val.length) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeFromUsizeSlice T) v ⟨a⟩ ⦃ y back => y.val.length = v.val.length - a.val ∧
      ∀ z : Slice T, z.val.length = v.val.length - a.val → (back z).val = v.val.take a.val ++ z.val ⦄ := by
  unfold alloc.vec.Vec.index_mut
  refine spec_bind (core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut.step_spec ⟨a⟩ v.slice ha) ?_
  rintro ⟨y, back⟩ ⟨-, h1, h2⟩
  refine (spec_ok _).2 ⟨h1, fun z hz => ?_⟩
  show (back z).val = _
  have e : min z.val.length (v.val.length - a.val) = z.val.length := by omega
  rw [h2 z, List.setSlice!]
  show List.take _ v.val ++ List.take (min z.val.length (v.val.length - a.val)) _ ++
    List.drop (a.val + min z.val.length (v.val.length - a.val)) v.val = _
  rw [e, List.take_length, List.drop_of_length_le (by omega), List.append_nil]
end Slices

theorem owned_get (l : List (alloc.vec.Vec U8)) {j : ℕ} (h : j < l.length) : (owned l)[j]! = bytes (l[j]!).val := by
  simp [owned, h]
theorem owned_length (l : List (alloc.vec.Vec U8)) : (owned l).length = l.length := by simp [owned]
theorem H_length (φ : Fns) (label : String) (parts : List Bytes) (n : ℕ) : (φ.H label parts n).length = n := by
  simp [Fns.H, first]
theorem same_length {v : alloc.vec.Vec U8} {b : Bytes} (h : Same v b) : v.val.length = b.length := by
  rw [← h, bytes_length]
theorem range'_succ (a k : ℕ) : List.range' a (k + 1) = List.range' a k ++ [a + k] := by simp [List.range'_concat]

theorem alike_spec (a b : Slice U8) (ha : a.val.length = 4160) (hb : b.val.length = 4160) :
    dealer.alike a b ⦃ r => r = true ↔ Alike (bytes a.val) (bytes b.val) ⦄ := by
  unfold dealer.alike Alike
  rw [IDENTITY_val, ← bytes_take, ← bytes_take, ← bytes_drop, ← bytes_drop, bytes_inj, bytes_inj]
  refine spec_bind (slice_to a _ (by simp [ha])) fun s es => spec_bind (slice_to b _ (by simp [hb])) fun s1 es1 => ?_
  rw [slice_eq, bind_tc_ok, es, es1]
  split_ifs with c
  · exact (spec_ok _).2 ⟨fun _ => .inl (of_decide_eq_true c), fun _ => rfl⟩
  · refine spec_bind (slice_from a _ (by simp [ha])) fun s2 es2 => spec_bind (slice_from b _ (by simp [hb])) fun s3 es3 => ?_
    rw [slice_eq, es2, es3]
    refine (spec_ok _).2 ⟨fun h => .inr (of_decide_eq_true h), fun h => decide_eq_true (h.resolve_left fun h' => c (decide_eq_true h'))⟩

theorem repeated_spec (keys : Values) (h : ∀ j < keys.val.length, (keys.val[j]!).val.length = 4160) :
    dealer.repeated keys ⦃ b => b = true ↔ ¬ (owned keys.val).Pairwise (¬ Alike · ·) ⦄ := by
  have inner (j : Usize) (hj : j.val < keys.val.length) (found : Bool) :
      dealer.repeated_loop0_loop0 ⟨0#usize, j⟩ keys found j ⦃ b => b = true ↔
        found = true ∨ ∃ k < j.val, Alike (owned keys.val)[j.val]! (owned keys.val)[k]! ⦄ := by
    unfold dealer.repeated_loop0_loop0
    refine index_loop _ (fun n (b : Bool) => b = true ↔ found = true ∨ ∃ k < n, Alike (owned keys.val)[j.val]! (owned keys.val)[k]!)
      _ _ _ _ (by simp) (by simp) ?_ ?_
    · rintro k it it' b hk e hb
      unfold dealer.repeated_loop0_loop0.body
      simp only [e, bind_tc_ok]
      refine spec_bind (slice_index keys j hj) fun v hv => spec_bind (slice_index keys k (by omega)) fun v1 hv1 => ?_
      refine spec_bind (alike_spec _ _ (by rw [deref_val, hv]; exact h _ hj) (by rw [deref_val, hv1]; exact h _ (by omega))) fun c hc => ?_
      refine (spec_ok _).2 ⟨_, rfl, ?_⟩
      rw [deref_val, deref_val, hv, hv1, ← owned_get _ hj, ← owned_get _ (show k.val < _ by omega)] at hc
      rw [Bool.or_eq_true, hb, hc, Nat.exists_lt_succ_right, or_assoc]
    · rintro it it' b e hb
      simp only [dealer.repeated_loop0_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, hb⟩
  unfold dealer.repeated dealer.repeated_loop0
  refine index_loop _ (fun n (b : Bool) => b = true ↔ ∃ j < n, ∃ k < j, Alike (owned keys.val)[j]! (owned keys.val)[k]!)
    _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro j it it' b hj e hb
    unfold dealer.repeated_loop0.body
    simp only [e, bind_tc_ok]
    refine spec_bind (inner j (by simpa using hj) b) fun c hc => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [hc, hb, Nat.exists_lt_succ_right]
  · rintro it it' b e hb
    simp only [dealer.repeated_loop0.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [hb, List.pairwise_iff_getElem]
    have hl := owned_length keys.val
    have symm {a b : Bytes} (h : Alike a b) : Alike b a := h.imp Eq.symm Eq.symm
    constructor
    · rintro ⟨j, hj, k, hk, c⟩ all
      have hj : j < (owned keys.val).length := by simpa [hl] using hj
      rw [getElem!_pos _ j hj, getElem!_pos _ k (by omega)] at c
      exact all k j (by omega) hj hk (symm c)
    · intro c
      by_contra n
      refine c fun k j hk hj lt a => n ⟨j, by simpa [hl] using hj, k, lt, ?_⟩
      rw [getElem!_pos _ j hj, getElem!_pos _ k hk]; exact symm a

variable [rime_wider.Ext] {φ : Fns} (hX : Computes φ)
include hX
theorem invalid_spec (keys : Values) (h : keys.val.length ≤ 64) : dealer.invalid keys ⦃ r => r.val = ((List.range' 1 keys.val.length).find?
    fun j => ¬ ((owned keys.val)[j - 1]!.length = 4160 ∧ φ.valid ((owned keys.val)[j - 1]!.drop 2592))).getD 0 ⦄ := by
  unfold dealer.invalid dealer.invalid_loop
  refine index_loop _ (fun n (r : U16) => r.val = ((List.range' 1 n).find?
    fun j => ¬ ((owned keys.val)[j - 1]!.length = 4160 ∧ φ.valid ((owned keys.val)[j - 1]!.drop 2592))).getD 0) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro j it it' r hj e hr
    have hj : j.val < keys.val.length := by simpa using hj
    unfold dealer.invalid_loop.body
    simp only [e, bind_tc_ok, lift]
    rw [range'_succ, List.find?_append]
    generalize eo : (List.range' 1 j.val).find? _ = o at hr
    have pos : ∀ a ∈ o, a ≠ 0 := fun a ha => by
      have := List.mem_of_find?_eq_some (eo.trans ha); rw [List.mem_range'_1] at this; omega
    have named : (UScalar.cast .U16 j + 1#u16 : Result U16) ⦃ i => i.val = 1 + j.val ⦄ :=
      spec_mono (AllLive.Tie.cast16 j (by omega)) fun i hi => by omega
    have here : (owned keys.val)[1 + j.val - 1]! = bytes (keys.val[j.val]!).val := by
      rw [Nat.add_sub_cancel_left, owned_get _ hj]
    split_ifs with c
    · have : o = none := by
        cases o with
        | none => rfl
        | some a => exact absurd (by simpa [c] using hr.symm) (pos a rfl)
      subst this
      simp only [Option.none_or, List.find?_singleton, here, bytes_length]
      refine spec_bind (slice_index keys j hj) fun v hv => ?_
      rw [IDENTITY_val, KEM_val]
      step as ⟨n, hn⟩
      split_ifs with c1 c2 c2
      all_goals rw [← hv] at c2
      · have l : v.val.length = 4160 := by have := congrArg (·.val) c1; simpa [hn] using this
        refine spec_bind (slice_index keys j hj) fun v1 hv1 => ?_
        obtain rfl : v = v1 := hv.trans hv1.symm
        refine spec_bind (vec_from v _ (by simp [l])) fun s es => spec_bind (hX.valid s (by simp [es, l])) fun b hb => ?_
        rw [es, bytes_drop] at hb
        rw [if_neg (by simpa [l, hb] using c2)]
        exact spec_bind named fun i hi => (spec_ok _).2 ⟨_, rfl, hi⟩
      · have l : v.val.length = 4160 := by have := congrArg (·.val) c1; simpa [hn] using this
        refine spec_bind (slice_index keys j hj) fun v1 hv1 => ?_
        obtain rfl : v = v1 := hv.trans hv1.symm
        refine spec_bind (vec_from v _ (by simp [l])) fun s es => spec_bind (hX.valid s (by simp [es, l])) fun b hb => ?_
        rw [es, bytes_drop] at hb
        rw [if_pos (by simpa [l, hb] using c2)]
        exact (spec_ok _).2 ⟨_, rfl, by simp [c]⟩
      · exact spec_bind named fun i hi => (spec_ok _).2 ⟨_, rfl, hi⟩
      · exact absurd (UScalar.eq_of_val_eq (by simp at c2; simp [hn, c2.1])) c1
    · refine (spec_ok _).2 ⟨_, rfl, ?_⟩
      cases o with
      | none => exact absurd (UScalar.eq_of_val_eq (by simpa using hr)) c
      | some a => simpa using hr
  · rintro it it' r e hr
    simp only [dealer.invalid_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using hr⟩

theorem origin_spec (e : Values) (h : (owned e.val).flatten.length < 2 ^ 31) :
    dealer.origin e ⦃ a => bytes a.val = origin φ (owned e.val) ⦄ := by
  have big := usize_big
  unfold dealer.origin dealer.origin_loop
  refine spec_bind (index_loop _ (fun n (v : alloc.vec.Vec U8) => bytes v.val = ((owned e.val).take n).flatten)
    (fun v => bytes v.val = (owned e.val).flatten) _ _ _ (by simp) (by simp) ?_ ?_) fun v hv => ?_
  · rintro j it it' v hj e' hv
    have hj : j.val < e.val.length := by simpa using hj
    have hj' : j.val < (owned e.val).length := by rwa [owned_length]
    unfold dealer.origin_loop.body
    simp only [e', bind_tc_ok]
    refine spec_bind (slice_index e j hj) fun u hu => ?_
    have next : ((owned e.val).take (j.val + 1)).flatten = bytes v.val ++ bytes u.val := by
      rw [List.take_succ_eq_append_getElem hj', List.flatten_append, hv, hu, ← owned_get _ hj, getElem!_pos (owned _) j.val hj']; simp
    have le : ((owned e.val).take (j.val + 1)).flatten.length ≤ (owned e.val).flatten.length :=
      ((List.take_prefix _ _).flatten).length_le
    rw [next, List.length_append, bytes_length, bytes_length] at le
    refine spec_bind (extend_spec v _ (by rw [deref_val]; omega)) fun w hw => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [hw, next, deref_val, bytes_append]
  · rintro it it' v e' hv
    simp only [dealer.origin_loop.body, e', bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [hv, List.take_of_length_le (by simp [owned_length])]⟩
  · refine spec_mono (hX.enrolments _) fun a ha => ?_
    rw [ha, deref_val, hv]; rfl

theorem trusted_spec {x : params.Row} {ρ : Row} (hF : Fills φ ρ) (h : IsRow x ρ) (record : Slice U8) (e : Values) :
    dealer.trusted x record e ⦃ (Gives (fun y g => IsGroup φ y g ∧ g.ρ = ρ) · (trusted φ ρ (bytes record.val) (owned e.val))) ⦄ := by
  have whole : dealer.whole e ⦃ b => b = true ↔ ∀ y ∈ owned e.val, y.length = 4160 ⦄ := by
    unfold dealer.whole dealer.whole_loop
    refine spec_mono (all_loop _ (fun j => (owned e.val)[j]!.length = 4160) _ _ _ (by simp) ?_ ?_) fun b hb => ?_
    · intro j it it' f _ hj e'
      have hj : j.val < e.val.length := by simpa using hj
      unfold dealer.whole_loop.body
      simp only [e', bind_tc_ok]
      refine spec_bind (slice_index e j hj) fun v hv => ?_
      rw [IDENTITY_val, KEM_val]
      step as ⟨n, hn⟩
      refine ⟨_, rfl, ?_⟩
      rw [owned_get _ hj, bytes_length, ← hv, Bool.and_eq_true, decide_eq_true_eq]
      exact and_congr_right fun _ => ⟨fun k => by scalar_tac, fun k => by scalar_tac⟩
    · intro it it' f e'
      simp only [dealer.whole_loop.body, e', bind_tc_ok]
      exact (spec_ok _).2 rfl
    · rw [hb]
      refine ⟨fun k y hy => ?_, fun k => ⟨rfl, fun j _ hj => ?_⟩⟩
      · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
        rw [← getElem!_pos]; exact k.2 j (by simp) (by simpa [owned_length] using hj)
      · have hj : j < (owned e.val).length := by simpa [owned_length] using hj
        rw [getElem!_pos (owned e.val) j hj]; exact k _ (List.getElem_mem hj)
  have hN := (tame h.listed).sizes.2.2.1
  have no (k : ¬ ((owned e.val).length = ρ.N ∧ ∀ y ∈ owned e.val, y.length = 4160)) :
      trusted φ ρ (bytes record.val) (owned e.val) = .error .refused := by unfold trusted need; rw [if_neg k]; rfl
  unfold dealer.trusted
  refine spec_bind (parties_spec h) fun n hn => ?_
  split
  · rw [no fun k => by have := k.1; rw [owned_length] at this; scalar_tac]; exact (spec_ok _).2 rfl
  have hl : (owned e.val).length = ρ.N := by rw [owned_length]; scalar_tac
  refine spec_bind whole fun b hb => ?_
  split <;> rename_i c
  swap
  · rw [no fun k => c (hb.2 k.2)]; exact (spec_ok _).2 rfl
  have short : (owned e.val).flatten.length ≤ (owned e.val).length * 4160 := by
    rw [List.length_flatten]
    refine (List.sum_le_card_nsmul _ 4160 fun a ha => ?_).trans (by simp)
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 ha
    exact (hb.1 c y hy).le
  refine spec_bind (origin_spec hX e (by omega)) fun a ha => spec_bind (comes_from_spec hX h record a) fun r hr => ?_
  unfold trusted need
  rw [if_pos ⟨hl, hb.1 c⟩, ← ha]
  show _ ⦃ (Gives _ · (Group.comesFrom φ ρ (bytes record.val) (bytes a.val) >>= fun _ => Group.on φ ρ (bytes record.val))) ⦄
  rcases r with u | w <;> rcases eq : Group.comesFrom φ ρ (bytes record.val) (bytes a.val) with w' | u' <;> rw [eq] at hr <;>
    try exact hr.elim
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
    refine spec_mono (read_row_spec hX hF record h) fun y hy => ?_
    show Gives _ y (Group.on φ ρ (bytes record.val))
    rcases y with y | w <;> rcases eg : Group.on φ ρ (bytes record.val) with w' | g <;> rw [eg] at hy <;> try exact hy
    exact ⟨hy, by rw [(on_ok eg).1]⟩
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, core.convert.FromSame.from]
    exact (spec_ok _).2 hr

theorem digests_spec (parcels : Values) (h : parcels.val.length ≤ 64) :
    dealer.digests parcels ⦃ v => bytes v.val = (owned parcels.val).flatMap fun p => φ.H "parcel" [p] ⦄ := by
  have big := usize_big
  unfold dealer.digests dealer.digests_loop
  refine index_loop _ (fun n (v : alloc.vec.Vec U8) => v.val.length = 64 * n ∧
    bytes v.val = ((owned parcels.val).take n).flatMap fun p => φ.H "parcel" [p]) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro j it it' v hj e ⟨lv, hv⟩
    have hj : j.val < parcels.val.length := by simpa using hj
    have hj' : j.val < (owned parcels.val).length := by rwa [owned_length]
    unfold dealer.digests_loop.body
    simp only [e, bind_tc_ok, lift]
    refine spec_bind (slice_index parcels j hj) fun u hu => spec_bind (hX.parcel _) fun a ha => ?_
    refine spec_bind (extend_spec v _ (by simp; omega)) fun w hw => (spec_ok _).2 ⟨_, rfl, by simp [hw]; omega, ?_⟩
    rw [hw, bytes_append, List.take_succ_eq_append_getElem hj', List.flatMap_append, hv, to_slice_val, ha, deref_val, hu,
      ← owned_get _ hj, getElem!_pos (owned _) j.val hj']
    simp
  · rintro it it' v e ⟨_, hv⟩
    simp only [dealer.digests_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [hv, List.take_of_length_le (by simp [owned_length])]⟩

theorem parcel_spec (dk : Array U8 64#usize) (i : U16) (ek : Slice U8) (seeds : alloc.vec.Vec U8) (hl : ek.val.length = 1568)
    (hv : φ.valid (bytes ek.val)) (hs : seeds.val.length ≤ 2 ^ 30) : dealer.parcel dk i ek seeds ⦃ v k =>
      let y := φ.enc (bytes ek.val) (φ.H "deal" [bytes dk.val, le 1 3, le 8 i.val] 32)
      bytes v.val = y.1 ++ Rime.xorBytes (bytes seeds.val) (φ.H "parcel-pad" [y.2] seeds.val.length) ∧ bytes k.val = y.2 ∧
        v.val.length = 1568 + seeds.val.length ⦄ := by
  have big := usize_big
  unfold dealer.parcel
  simp only [lift, bind_tc_ok, alloc.vec.Vec.deref_mut]
  refine spec_bind (hX.deal dk _ _ _ (by simp)) fun w hw => ?_
  have lw : w.val.length = 32 := by rw [same_length hw, H_length]; rfl
  refine spec_bind (cut_spec _ _ _ (by simp [lw])) fun c hc => ?_
  have ec : bytes c.val = φ.H "deal" [bytes dk.val, le 1 3, le 8 i.val] 32 := by
    rw [hc, deref_val, part, show (0#usize).val = 0 from rfl, List.drop_zero, List.take_of_length_le (by simp [lw]), hw]
    simp
  refine spec_bind (hX.enc ek c hl hv) ?_
  rintro ⟨out, shared⟩ ⟨lo, eo⟩
  rw [ec] at eo
  refine spec_bind (hX.parcelPad shared _ (by simpa using hs)) fun pad hp => ?_
  have lp : pad.val.length = seeds.val.length := by rw [same_length hp, H_length]; simp
  refine spec_bind (xor_spec seeds.slice _ (by rw [deref_val, lp]; rfl)) fun x ⟨lx, ex⟩ => ?_
  have lx : x.val.length = seeds.val.length := lx
  have lo : out.val.length = 1568 := lo
  simp only [ct.open_slice, bind_tc_ok]
  refine spec_bind (Usize.add_spec (by simp; omega)) fun r1 e0 => spec_bind (Usize.add_spec (by simp at e0 ⊢; omega)) fun room _ => ?_
  have empty : (alloc.vec.Vec.with_capacity U8 room).val = [] := rfl
  refine spec_bind (extend_spec _ _ (by rw [empty, deref_val, List.length_nil]; omega)) fun front ef => ?_
  rw [empty, deref_val, List.nil_append] at ef
  refine spec_bind (extend_spec front _ (by rw [ef]; simp; omega)) fun v hv => (spec_ok _).2 ?_
  have e1 : v.val = out.val ++ x.val := by rw [hv, ef, deref_val]; rfl
  rw [deref_val, hp, vec_len_val] at ex
  refine ⟨?_, by rw [← eo], by rw [e1, List.length_append, lo, lx]⟩
  rw [e1, bytes_append, ← eo, ex]
  rfl

/-- Each parcel gets its seal. -/
theorem seal_spec (parcels : Values) (shared : Slice (Array U8 32#usize)) (gid : Array U8 64#usize) (h : parcels.val.length ≤ 64)
    (hs : shared.val.length = parcels.val.length) (hl : ∀ j < parcels.val.length, (parcels.val[j]!).val.length < 2 ^ 31) :
    dealer.seal parcels shared gid ⦃ v => v.val.length = parcels.val.length ∧ ∀ j < parcels.val.length, bytes (v.val[j]!).val =
      bytes (parcels.val[j]!).val ++ φ.H "record-tag" [bytes (shared.val[j]!).val, le 2 (j + 1), bytes gid.val] 32 ⦄ := by
  have big := usize_big
  unfold dealer.seal dealer.seal_loop
  refine index_loop _ (fun k (s : Values) => s.val.length = parcels.val.length ∧ ∀ j < parcels.val.length, bytes (s.val[j]!).val =
    bytes (parcels.val[j]!).val ++ if j < k then φ.H "record-tag" [bytes (shared.val[j]!).val, le 2 (j + 1), bytes gid.val] 32 else [])
    _ _ _ _ (by simp) ⟨rfl, by simp⟩ ?_ ?_
  · rintro j it it' s hj e ⟨ls, done⟩
    have hj : j.val < parcels.val.length := by simpa using hj
    unfold dealer.seal_loop.body
    simp only [e, bind_tc_ok, lift, ct.open]
    refine spec_bind (slice_index shared j (by omega)) fun w hw => spec_bind (AllLive.Tie.cast16 j (by omega)) fun i hi => ?_
    refine spec_bind (hX.recordTag w i gid) fun a ha => ?_
    step as ⟨v, back, hv, hback⟩
    have ev : v = s.val[j.val]! := by rw [hv, getElem!_pos]
    have now := done j.val hj
    rw [if_neg (lt_irrefl _), List.append_nil, ← ev] at now
    have lv : v.val.length < 2 ^ 31 := by rw [← bytes_length, now, bytes_length]; exact hl _ hj
    refine spec_bind (extend_spec v _ (by simp; omega)) fun u hu => (spec_ok _).2 ⟨_, rfl, by simp [hback, ls], fun l hl' => ?_⟩
    simp only [hback, Slice.set_val_eq]
    rw [get_set _ _ _ _ (by omega)]
    split_ifs with c1 c2 c2
    · rw [c1, hu, bytes_append, now, to_slice_val, ha, hw, hi]; rfl
    · omega
    · rw [done l hl', if_pos (by omega)]
    · rw [done l hl', if_neg (by omega)]
  · rintro it it' s e ⟨ls, done⟩
    simp only [dealer.seal_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, ls, fun j hj => by rw [done j hj, if_pos (by simpa using hj)]⟩
end Dealer
end Refine.RimeWider
