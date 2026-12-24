import Refine.Yedoma.Proof.Key.Secret
import Refine.Yedoma.Proof.Key.Group
import Refine.Yedoma.Proof.Key.Record
import Refine.SeedEngine.Proof.Ended
import Refine.SeedEngine.Proof.Sealed.Form
/-! # Shares -/
noncomputable section
namespace Refine.Yedoma
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust yedoma Classical
open _root_.seed_engine (keys.Keys Abort)
open Refine.SeedEngine (Matches Words64 orOrder orElse pack split unpack unpackQ digest Either originBytes)
open Refine.SeedEngine.Seal (delta)
open Refine.SeedEngine.Proof
open Common (Bytes q)

theorem full_index (a : Tag) : core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeFullSlice U8)) a ()
    ⦃ d => d.val = a.val ⦄ := by
  simp [core.array.Array.index, core.ops.index.IndexSlice, core.slice.index.Slice.index, core.slice.index.SliceIndexRangeFullSlice.index]

theorem stored_bytes_spec {x s} (h : IsShare x s) : key.Share.stored_bytes x ⦃ r => r.val = s.bytes.length ⦄ := by
  obtain ⟨-, rfl, f⟩ := h
  have valid : (Profile.of x.group.profile).Valid := f.1.1
  have hs : x.group.profile.slots.val ≤ 11 := valid.slots.2.2
  have l : (Share.of x).bytes.length = 4714 + 352 * (23 + 10 * x.group.profile.slots.val) := Share.bytes_length f
  unfold key.Share.stored_bytes
  step as ⟨i, hi⟩
  step as ⟨i1, h1⟩
  step as ⟨i2, h2⟩
  step as ⟨i3, h3⟩
  omega

theorem put_vectors_spec (W : Words64) {x s} (h : IsShare x s) (out : alloc.vec.Vec U8) (ho : out.val.length < 2 ^ 32) :
    key.Share.put_vectors x out ⦃ r => bytes r.val = bytes out.val ++ s.vectors ⦄ := by
  obtain ⟨-, rfl, f⟩ := h
  have hs : (Share.of x).group.profile.slots ≤ 11 := f.1.1.slots.2.2
  have l1 : x.long.val.length = 2816 := by simpa [Share.of] using f.2.2.1.1
  have r1 : ∀ z ∈ x.long.val, z.val < 2 ^ 23 := fun z hz => (f.2.2.1.2 _ (List.mem_map_of_mem hz)).trans q_lt
  have l2 : x.short.val.length ≤ 11 := by have := f.2.2.2.1; simp only [Share.of, List.length_map] at this hs; omega
  have r2 : ∀ v ∈ x.short.val, Residues 1021 2816 (nats v.val) := fun v hv => f.2.2.2.2 _ (List.mem_map_of_mem (f := fun u : alloc.vec.Vec U32 => nats u.val) hv)
  unfold key.Share.put_vectors
  step with put_values_spec W out x.long.deref 23#usize (by omega) (by rw [deref_val]; omega) (by simp) (by rw [deref_val]; exact r1) as ⟨o1, h1⟩
  rw [deref_val] at h1
  unfold key.Share.put_vectors_loop
  refine index_loop _ (fun i (o : alloc.vec.Vec U8) => bytes o.val = bytes o1.val ++ ((x.short.val.take i).map (nats ·.val)).flatMap (pack 10))
    _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' o hi e hb
    have hi : i.val < x.short.val.length := by simpa using hi
    simp only [key.Share.put_vectors_loop.body, e, bind_tc_ok]
    have lo : o.val.length < 2 ^ 33 := by
      have a := congrArg List.length hb
      have b := congrArg List.length h1
      rw [List.length_append, rows_length _ fun y hy => by
        obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hy; exact (r2 u (List.mem_of_mem_take hu)).1] at a
      simp only [bytes_length, List.length_append, pack_length, nats_length, l1, List.length_map, List.length_take] at a b
      omega
    step as ⟨v, hv⟩
    have m := r2 v (by rw [hv]; exact List.getElem_mem _)
    step with put_values_spec W o v.deref 10#usize (by omega) (by have := m.1; rw [nats_length] at this; rw [deref_val]; omega) (by simp)
      (by rw [deref_val]; exact fun z hz => (m.2 _ (List.mem_map_of_mem hz)).trans (by decide)) as ⟨o', ho'⟩
    refine ⟨_, rfl, ?_⟩
    have et : x.short.val.take (i.val + 1) = x.short.val.take i.val ++ [v] := by rw [hv]; exact (List.take_append_getElem _).symm
    rw [ho', hb, et, List.map_append, List.flatMap_append, List.append_assoc]
    simp
  · intro it it' o e hb
    simp only [key.Share.put_vectors_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [hb, h1, List.take_of_length_le (by simp), List.append_assoc]; rfl

theorem body_spec (W : Words64) {x s} (h : IsShare x s) : key.Share.body x ⦃ r => bytes r.val.val = s.body ⦄ := by
  have um := Take.usize_max W
  have lg : (Group.of x.group).bytes.length = 4584 := Group.bytes_length' h.1.parts.1 h.1.parts.2.1.1
  have lv := Share.vectors_length h.2.2
  have hs := h.2.2.1.1.slots.2.2
  unfold key.Share.body
  step with stored_bytes_spec h as ⟨i, hi⟩
  simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, zeroize.Zeroizing.new, lift, bind_tc_ok, uncurry_apply_pair]
  step with group_encode_spec W _ h.1 as ⟨v2, h2⟩
  have l2 : v2.val.length = 4584 := by rw [← bytes_length, h2, lg]
  step with extend_spec (alloc.vec.Vec.with_capacity U8 i) v2.deref (by simp) as ⟨v3, h3⟩
  rw [with_capacity_val, List.nil_append, deref_val] at h3
  step with alloc.vec.Vec.push_spec v3 _ (by rw [h3]; omega) as ⟨v5, h5⟩
  have l5 : v5.val.length = 4585 := by simp [h5, h3, l2]
  step with put_vectors_spec W h v5 (by omega) as ⟨v7, h7⟩
  have l7 : v7.val.length = 4585 + s.vectors.length := by rw [← bytes_length, h7, List.length_append, bytes_length, l5]
  step with Store.origin_encode_spec x.origin as ⟨o, ho⟩
  step with extend_spec v7 o.to_slice (by rw [l7, lv, um]; simp; omega) as ⟨v9, h9⟩
  obtain ⟨-, rfl, f⟩ := h
  have hme : x.me.val < 256 := by
    have a : x.me.val < x.group.profile.n.val := f.2.1
    have b : x.group.profile.n.val ≤ 31 := f.1.1.sizes.2.2.2.2.2
    omega
  have me : le 1 x.me.val = [byte (UScalar.cast .U8 x.me)] := by
    rw [← le_one, UScalar.cast_val_eq, Nat.mod_eq_of_lt (show x.me.val < 2 ^ UScalarTy.U8.numBits from hme)]
  show bytes v9.val = (Group.of x.group).bytes ++ le 1 x.me.val ++ _ ++ originBytes x.origin
  rw [h9, bytes_append, h7, h5, h3, bytes_append, h2, Array.val_to_slice, ho, me]; rfl

theorem bound_spec (W : Words64) {x s} (h : IsShare x s) (last : Slice U8) :
    key.bound x last ⦃ r => bytes r.val.val = s.bound (bytes last.val) ⦄ := by
  unfold key.bound
  step with body_spec W h as ⟨z, hz⟩
  step as ⟨v, hv⟩
  step as ⟨l, hl⟩
  step with digest_spec "yedoma/keys" l (by constructor <;> decide) as ⟨a, ha⟩
  step as ⟨r, hr⟩
  rw [hr, ha, hl, Share.bound, ← hz, ← hv]
  simp [SeedEngine.joined, parts]

theorem bind_spec (W : Words64) {x s} (h : IsShare x s) (o) (last : Slice U8) :
    key.Share.bind x o last ⦃ r => IsShare r (s.bind o (bytes last.val)) ⦄ := by
  obtain ⟨sound, rfl, f⟩ := h
  unfold key.Share.bind
  step with bound_spec W (x := { x with origin := o }) ⟨sound, rfl, f⟩ last as ⟨z, hz⟩
  simp only [Array.to_slice_mut, lift, bind_tc_ok, uncurry_apply_pair]
  step as ⟨a, ha⟩
  step with full_index a as ⟨s1, hs1⟩
  have l1 : s1.val.length = 64 := by simp [hs1]
  step with core.slice.Slice.copy_from_slice.step_spec _ _ _ (show x.setup.to_slice.length = s1.length by simp [l1]) as ⟨s2, hs2⟩
  subst hs2
  have e : x.setup.from_slice s2 = tagOf (Share.bound (.of { x with origin := o }) (bytes last.val)) := by
    refine (tagOf_eq ?_).symm
    rw [from_slice_val _ _ l1, List.take_of_length_le (Share.bound_length ..).le, hs1, ha, hz]
  rw [e]
  exact ⟨sound, rfl, f⟩

theorem share_encode_spec (W : Words64) {x s} (h : IsShare x s) : key.Share.encode x ⦃ r => bytes r.val.val = s.bytes ⦄ := by
  have um := Take.usize_max W
  have lb := Share.body_length h.2.2
  have hs := h.2.2.1.1.slots.2.2
  unfold key.Share.encode
  step with body_spec W h as ⟨z, hz⟩
  simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, bind_tc_ok, uncurry_apply_pair]
  have lz : z.val.val.length = s.body.length := by rw [← bytes_length, hz]
  step with full_index x.setup as ⟨s1, hs1⟩
  step with extend_spec z.val s1 (by rw [hs1, lz, lb, um]; simp; omega) as ⟨v, hv⟩
  show bytes v.val = _
  rw [hv, bytes_append, hz, hs1, ← h.2.1]; rfl

theorem share_decode_spec (W : Words64) (b : Slice U8) : key.Share.decode b ⦃ r => Matches IsShare r (Share.decode (bytes b.val)) ⦄ := by
  unfold key.Share.decode
  step as ⟨i1, e1⟩
  step as ⟨i2, e2⟩
  split
  · refine (spec_ok _).2 ?_
    rw [Share.decode, if_pos (by rw [bytes_length]; scalar_tac)]; rfl
  rename_i c
  have c : 4714 ≤ b.val.length := by scalar_tac
  rw [Share.decode, if_neg (by rw [bytes_length]; omega)]
  step as ⟨i3, e3⟩
  step as ⟨s, hs⟩
  step with group_decode_spec W s as ⟨r, hr⟩
  have es : bytes s.val = (bytes b.val).take 4584 := by rw [hs, list_slice, e3, bytes_take]; rfl
  rw [es] at hr
  rcases matches_cases hr with ⟨e, rfl, he⟩ | ⟨g, G, rfl, he, hg, hG⟩
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, Take.passed_on, he]
    exact (spec_ok _).2 rfl
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, he]
  step as ⟨i4, e4⟩
  step as ⟨i5, e5⟩
  step as ⟨me, eme⟩
  step as ⟨en, een⟩
  have een : en.val = b.val.length - 129 := by simpa using een
  step as ⟨i7, e7⟩
  step as ⟨i8, e8⟩
  step as ⟨s1, hs1⟩
  step with of_vectors_spec W g G hg hG me s1 as ⟨r1, hr1⟩
  have a1 : me.val = ((bytes b.val)[4584]!).val := by
    rw [eme, U8.cast_Usize_val_eq, e5, getElem!_pos (bytes b.val) 4584 (by rw [bytes_length]; omega)]
    simp [bytes, e4]
  have a2 : bytes s1.val = ((bytes b.val).drop 4585).take ((bytes b.val).length - 4714) := by
    rw [hs1, list_slice, bytes_take, bytes_drop, bytes_length, show i8.val = 4585 by omega, show en.val - 4585 = b.val.length - 4714 by omega]
  rw [a1, a2] at hr1
  rcases matches_cases hr1 with ⟨e, rfl, he1⟩ | ⟨x, y, rfl, he1, sound, rfl, f⟩
  · simp only [bind_tc_ok, Take.passed_on]
    simp only [Bind.bind, Except.bind, he1]
    exact (spec_ok _).2 rfl
  simp only [bind_tc_ok]
  step as ⟨i9, e9⟩
  step as ⟨s2, hs2⟩
  step with origin_decode s2 as ⟨r2, hr2⟩
  have a4 : bytes s2.val = ((bytes b.val).drop ((bytes b.val).length - 129)).take 65 := by
    rw [hs2, list_slice, bytes_take, bytes_drop, bytes_length, een, show i9.val - (b.val.length - 129) = 65 by omega]
  rw [a4] at hr2
  rcases matches_cases hr2 with ⟨e, rfl, he2⟩ | ⟨o, _, rfl, he2, rfl⟩
  · simp only [bind_tc_ok, Take.passed_on]
    simp only [Bind.bind, Except.bind, he1, he2]
    exact (spec_ok _).2 rfl
  simp only [bind_tc_ok, Array.to_slice_mut, lift]
  step as ⟨i10, e10⟩
  step as ⟨s3, hs3⟩
  have l3 : s3.val.length = 64 := by rw [hs3, List.length_drop]; omega
  step with core.slice.Slice.copy_from_slice.step_spec _ _ _ (show x.setup.to_slice.length = s3.length by simp [l3]) as ⟨s4, hs4⟩
  subst hs4
  have a3 : x.setup.from_slice s4 = tagOf ((bytes b.val).drop ((bytes b.val).length - 64)) := by
    refine (tagOf_eq ?_).symm
    rw [from_slice_val _ _ l3, List.take_of_length_le (by rw [List.length_drop]; omega), hs3, bytes_drop, bytes_length, show i10.val = b.val.length - 64 by omega]
  rw [a3]
  simp only [Bind.bind, Except.bind, he1, he2]
  exact ⟨sound, rfl, f⟩

theorem matches_spec (W : Words64) (x : key.Share) (k : keys.Keys) : key.Share.matches x k ⦃ r =>
    (r = true ↔ (Share.of x).Matches k ∧ k.tag.digest.val = []) ⦄ := by
  unfold key.Share.matches
  simp only [profile_sealed, sealed_eq, family_eq, family_empty, bind_tc_ok, kind_iff]
  by_cases kind : (Profile.of x.group.profile).Kind k
  swap
  · simp only [kind, if_false, bind_tc_ok, Bool.false_eq_true]
    exact (spec_ok _).2 ⟨by simp, fun a => absurd a.1.2.2.2 kind⟩
  simp only [kind, if_true, bind_tc_ok, decide_eq_true_eq]
  split
  swap
  · exact (spec_ok _).2 ⟨by simp, fun a => absurd a.2 ‹_›⟩
  rename_i plain
  simp only [plain, and_true]
  step with profile_fits_spec W as ⟨b, hb⟩
  split
  · rename_i c
    rw [array_eq, bind_tc_ok]
    split
    · rename_i c1
      refine (spec_ok _).2 ⟨fun a => ⟨hb.1 c, of_decide_eq_true c1, by rw [of_decide_eq_true a]; rfl, kind⟩, fun a => ?_⟩
      exact decide_eq_true (UScalar.eq_of_val_eq a.2.2.1)
    · rename_i c1
      exact (spec_ok _).2 ⟨by simp, fun a => absurd (decide_eq_true a.2.1) c1⟩
  · rename_i c
    exact (spec_ok _).2 ⟨by simp, fun a => absurd (hb.2 a.1) c⟩

theorem share_fits_spec (W : Words64) {x s} (hx : IsShare x s) (k : keys.Keys) (h : Either k) :
    key.Share.fits x k ⦃ r => (r = true ↔ s.Fits k) ⦄ := by
  unfold key.Share.fits
  step with matches_spec W as ⟨b, hb⟩
  rw [hx.2.1, and_iff_left (show k.tag.digest.val = [] from h.fit.tag.1)] at hb
  split
  · rename_i c
    step with full_index x.setup as ⟨u, hu⟩
    step with Sealed.delta_spec W h.fit.by h.marks.1 as ⟨z, hz⟩
    step as ⟨a, ha⟩
    step with full_index a as ⟨s1, hs1⟩
    step with bound_spec W hx s1 as ⟨z1, hz1⟩
    step as ⟨a1, ha1⟩
    step with full_index a1 as ⟨s2, hs2⟩
    step as ⟨r, hr⟩
    rw [hs1, ha, hz] at hz1
    have es : s.setup = x.setup := by rw [← hx.2.1]; rfl
    rw [hr, hu, hs2, ha1]
    exact ⟨fun e => ⟨hb.1 c, by rw [← hz1, ← e, es]⟩, fun e => bytes_injective ((es ▸ e.2).trans hz1.symm)⟩
  · rename_i c
    exact (spec_ok _).2 ⟨by simp, fun a => absurd (hb.2 a.1) c⟩

theorem report_spec (W : Words64) {x s} (hx : IsShare x s) (k : keys.Keys) (h : Either k) :
    key.Share.report x k ⦃ r => (r.isSome ↔ s.Fits k) ∧ ∀ y ∈ r, s.Reports k y ⦄ := by
  unfold key.Share.report
  step with share_fits_spec W hx k h as ⟨b, hb⟩
  split
  · rename_i c
    step with profile_encode_spec as ⟨a, ha⟩
    step as ⟨u, hu⟩
    step with Store.report_of_spec k as ⟨r, r1, r2, r3, r4, r5, r6, r7⟩
    obtain ⟨sound, rfl, -⟩ := hx
    refine ⟨by simpa using hb.1 c, ?_⟩
    rintro _ ⟨⟩
    exact ⟨r1, r2 ▸ sound.key.2, by rw [r3, hu, Array.val_to_slice, ha]; rfl, r4, r5, r6, r7⟩
  · rename_i c
    exact (spec_ok _).2 ⟨by simpa using mt hb.2 c, nofun⟩

theorem off_family (W : Words64) (x : key.Share) (k : keys.Keys) (h : k.tag.digest.val ≠ []) :
    key.Share.fits x k = ok false ∧ key.Share.report x k = ok none := by
  obtain ⟨b, e, hb⟩ := spec_imp_exists (matches_spec W x k)
  obtain rfl : b = false := Bool.eq_false_iff.2 fun c => h (hb.1 c).2
  have f : key.Share.fits x k = ok false := by unfold key.Share.fits; rw [e, bind_tc_ok]; rfl
  exact ⟨f, by unfold key.Share.report; rw [f, bind_tc_ok]; rfl⟩

theorem Proof.onGroups : OnGroups := fun W => ⟨group_new_spec, group_encode_spec W, group_decode_spec W, Group.decode_bytes⟩
theorem Proof.onShares : OnShares := fun W => ⟨share_decode_spec W, Share.decode_bytes, fun _ _ h =>
  ⟨share_encode_spec W h, stored_bytes_spec h, by simp [key.Share.impl.group, IsGroup, h.1, ← h.2.1, Share.of],
    by simp [key.Share.impl.me, ← h.2.1, Share.of], fun k hk => ⟨share_fits_spec W h k hk, report_spec W h k hk⟩⟩⟩

end Refine.Yedoma
