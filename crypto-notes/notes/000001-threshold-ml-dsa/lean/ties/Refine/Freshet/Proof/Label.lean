import Refine.Freshet.Proof.Base
/-! # label.rs -/
noncomputable section
namespace Refine.Freshet
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust freshet Spec Classical
open Refine.Nilas (label first field Within modQ IsMat Words WordsK)
open Refine.RangeKeys (fq Red rowsOf arrays Wide Gives A32 A64)
open Refine.RangeKeys.Spec (Vals cut zeros pack unpack lagrange points numbers)
open Refine.QuorumLock (Elem elem elemBytes Reduced AllReduced)
variable {O : Oracles} {s : Setting} {x : setting.Setting}
open Refine.RangeKeys (vto vfrom empty_val)

theorem wipe_bytes (v : alloc.vec.Vec U8) : alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize
    (freshet.zeroize.Zeroize.Blanket freshet.U8.Insts.ZeroizeDefaultIsZeroes) v ⦃ _ => True ⦄ :=
  Refine.Nilas.wipe_vec _ (fun _ => ⟨_, rfl⟩) v
theorem joined_spec (a b c : Slice U8) (h : a.val.length + b.val.length + c.val.length ≤ Usize.max) :
    label.joined a b c ⦃ r => r.val = a.val ++ b.val ++ c.val ⦄ := by
  unfold label.joined
  step*
  all_goals simp_all
  all_goals omega
/-- A copy of a slice over a whole array. -/
theorem copy_whole {T : Type} {N : Usize} (c : core.marker.Copy T) (a : Std.Array T N) (v : Slice T)
    (h : v.val.length = N.val) : core.slice.Slice.copy_from_slice c a.to_slice v ⦃ r => (a.from_slice r).val = v.val ⦄ := by
  have := a.property
  refine spec_mono (core.slice.Slice.copy_from_slice.step_spec c _ v (by simp [h])) fun r hr => ?_
  rw [hr]
  exact Array.from_slice_val _ _ (by simpa using h)

variable [X : Ext]
theorem g_bytes (hX : Runs X O) (l y : Slice U8) (n : Usize) {lab : String} {z : Bytes} {k : ℕ} (hl : bytes l.val = label lab)
    (hy : bytes y.val = z) (hn : n.val = k) (h0 : 0 < (label lab).length ∧ (label lab).length ≤ 64 := by decide) :
    nilas.hash.g l y n ⦃ v => v.val.length = k ∧ bytes v.val = bytesG O lab z k ⦄ := by
  refine spec_mono (Refine.Nilas.g_spec hX.range.nilas l y n (Refine.Nilas.isLabel_bytes hl h0)) ?_
  rintro v ⟨h1, h2⟩
  exact ⟨h1.trans hn, by rw [h2, hl, hy, hn, bytesG]⟩
theorem g_digest (hX : Runs X O) (l y : Slice U8) {lab : String} {z : Bytes} (hl : bytes l.val = label lab)
    (hy : bytes y.val = z) (h0 : 0 < (label lab).length ∧ (label lab).length ≤ 64 := by decide) :
    (do let v ← nilas.hash.g l y 64#usize; nilas.commit.digest_from v.deref 0#usize) ⦃ r => bytes r.val = bytesG O lab z 64 ⦄ := by
  apply spec_bind (g_bytes hX l y _ hl hy rfl h0)
  rintro v ⟨h1, h2⟩
  refine spec_mono (Refine.RangeKeys.digest_from_spec _ _ (by simp [h1])) fun r hr => ?_
  rw [hr, deref_val, h2, cut]
  exact List.take_of_length_le (by simp [bytesG, first])
theorem g_vals (hX : Runs X O) (l y : Slice U8) (head n : Usize) {lab : String} {z : Bytes} (hl : bytes l.val = label lab)
    (hy : bytes y.val = z) (h0 : 0 < (label lab).length ∧ (label lab).length < 64 := by decide) :
    range_keys.hash.g_values l y head n ⦃ b v => bytes b.val = bytesG O lab z head.val ∧ Red v.val ∧ v.val.length = n.val ∧
      fq v.val = valsG O lab z head.val n.val ⦄ :=
  Refine.RangeKeys.g_values_spec hX.range l y head n hl hy h0

@[step] theorem label_table_spec (hX : Runs X O) (hw : Wide) (n : Usize) (b : Slice U8) (h : Short b.val) :
    label.table n b ⦃ r => bytes r.val = bytesG O "freshet/table" (le 1 n.val ++ bytes b.val) 64 ⦄ := by
  unfold Wide at hw; unfold Short at h
  unfold label.table
  simp only [lift, bind_tc_ok]
  apply spec_bind (joined_spec _ _ _ (by simp only [to_slice_val, empty_val, List.length_nil]; scalar_tac))
  intro v hv
  exact g_digest hX _ _ (by decide) (by simp [hv, Array.make, Std.Array.empty, ← byte_cast])
@[step] theorem label_members_spec (hX : Runs X O) (hw : Wide) (n : Usize) (k fr : Slice U8) (h : Short k.val) (h' : Short fr.val) :
    label.members n k fr ⦃ r => bytes r.val = bytesG O "freshet/members" (le 1 n.val ++ bytes k.val ++ bytes fr.val) 64 ⦄ := by
  have := max_eq hw; unfold Short at h h'
  unfold label.members
  simp only [lift, bind_tc_ok]
  apply spec_bind (joined_spec _ _ _ (by simp only [to_slice_val]; scalar_tac))
  intro v hv
  exact g_digest hX _ _ (by decide) (by simp [hv, Array.make, ← byte_cast])
@[step] theorem label_digest_spec (hX : Runs X O) (hw : Wide) (tab : A64) (M : Slice U8) (h : Short M.val) :
    label.digest tab M ⦃ r => bytes r.val = digest O (bytes tab.val) (bytes M.val) ⦄ := by
  unfold Wide at hw; unfold Short at h
  unfold label.digest
  simp only [lift, bind_tc_ok]
  apply spec_bind (joined_spec _ _ _ (by have := tab.property; simp only [to_slice_val, empty_val, List.length_nil]; scalar_tac))
  intro v hv
  exact g_digest hX _ _ (by decide) (by simp [hv, Std.Array.empty])
@[step] theorem label_spice_spec (hX : Runs X O) (hw : Wide) (seed : Slice U8) (l : U8) (dig : A64) (h : Short seed.val) :
    label.spice seed l dig ⦃ r => bytes r.val = spice O (bytes seed.val) l.val (bytes dig.val) ⦄ := by
  unfold Wide at hw; unfold Short at h
  unfold label.spice
  simp only [lift, bind_tc_ok]
  apply spec_bind (joined_spec _ _ _ (by have := dig.property; simp only [to_slice_val]; scalar_tac))
  intro v hv
  apply spec_bind (g_bytes hX _ _ _ (lab := "freshet/spice") (k := 16) (by decide) rfl (by simp [setting.SPICE_LEN]))
  rintro u ⟨h1, h2⟩
  apply spec_bind (copy_whole _ _ _ (by simp [h1]))
  intro r hr
  apply spec_bind (wipe_bytes v)
  intro _ _
  apply spec_bind (wipe_bytes u)
  intro _ _
  exact (spec_ok _).2 (by rw [hr, deref_val, h2]; simp [spice, hv, Array.make, le_one])
@[step] theorem label_private_spec (hX : Runs X O) (hw : Wide) (coins : A32) (dig : A64) (b : Slice U8) (n : Usize) (h : Short b.val) :
    label.private coins dig b n ⦃ r => Red r.val ∧ r.val.length = n.val ∧
      fq r.val = valsG O "freshet/private" (bytes coins.val ++ bytes dig.val ++ bytes b.val) 0 n.val ⦄ := by
  unfold Wide at hw; unfold Short at h
  unfold label.private
  simp only [lift, bind_tc_ok]
  apply spec_bind (joined_spec _ _ _ (by have := dig.property; have := coins.property; simp only [to_slice_val]; scalar_tac))
  intro v hv
  apply spec_bind (g_vals hX _ _ _ _ (lab := "freshet/private") (by decide) rfl)
  rintro ⟨_, u⟩ ⟨-, h1, h2, h3⟩
  apply spec_bind (wipe_bytes v)
  intro _ _
  apply spec_bind (ct.open_slice_spec _ _)
  intro _ _
  exact (spec_ok _).2 ⟨h1, h2, by rw [h3]; simp [hv]⟩
variable [Lock]
omit X in
theorem elem_ofVals {a : Elem} {v : List U32} (hv : Red v) {p : ℕ} (h : ∀ k < 9, a.val[k]! = v[p + k]!) :
    Reduced a ∧ elem U a = ofVals (fq v) p := by
  refine ⟨fun k hk => by rw [h k hk]; exact hv.get _, Finset.sum_congr rfl fun k hk => ?_⟩
  rw [h k (Finset.mem_range.1 hk), Refine.RangeKeys.fq_get, Refine.RangeKeys.val_cast (hv.get _)]
@[step] theorem label_multipliers_spec (hX : Runs X O) (dig : A64) : label.multipliers dig ⦃ r =>
    ∀ k < 2, Reduced r.val[k]! ∧ elem U r.val[k]! = multiplier O (bytes dig.val) k ⦄ := by
  unfold label.multipliers
  simp only [lift, bind_tc_ok]
  apply spec_bind (g_vals hX _ _ _ _ (lab := "freshet/multipliers") (z := bytes dig.val) (by decide) (by simp))
  rintro ⟨_, u⟩ ⟨-, h1, h2, h3⟩
  have hu : u.val.length = 18 := h2
  step as ⟨a, back, ha, hb⟩
  apply spec_bind (vto _ _ (by scalar_tac))
  rintro s3 ⟨e3, l3⟩
  apply spec_bind (copy_whole _ _ _ l3)
  intro s4 e4
  step as ⟨a2, back1, ha2, hb1⟩
  apply spec_bind (vfrom _ _ (by scalar_tac))
  rintro s6 ⟨e6, l6⟩
  apply spec_bind (copy_whole _ _ _ (by rw [l6, hu]; rfl))
  intro s7 e7
  refine (spec_ok _).2 fun k hk => ?_
  rw [multiplier, ← show fq u.val = valsG O _ _ 0 18 from h3]
  refine elem_ofVals h1 fun j hj => ?_
  subst hb hb1
  obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
  · simp [e4, e3, hj, List.getElem!_eq_getElem?_getD]
  · simp [e7, e6, List.getElem!_eq_getElem?_getD]
omit X in
theorem on_element_spec (dig : A64) (b : Slice U8) (a : Elem) (ha : Reduced a) (h : b.val.length ≤ 64) :
    label.on_element dig b a ⦃ r => bytes r.val = bytes dig.val ++ bytes b.val ++ enc (elem U a) ⦄ := by
  have := dig.property
  unfold label.on_element
  have big := usize_big
  step*
  · simp_all; omega
  · simp_all; omega
  · simp_all; omega
  · rw [r_post, enc_elem ha, Refine.QuorumLock.elemBytes_cons]; simp [*, elemBytes]
@[step] theorem label_tag_spec (hX : Runs X O) (dig : A64) (l : U8) (sp : Slice U8) (i j : U8) (a : Elem) (h : sp.val.length = 16)
    (ha : Reduced a) : label.tag dig l sp i j a ⦃ r => bytes r.val = tag O (bytes dig.val) l.val (bytes sp.val) i.val j.val (elem U a) ⦄ := by
  have hs : setting.SPICE_LEN.val = 16 := by simp [setting.SPICE_LEN]
  unfold label.tag
  step as ⟨b1, e1⟩
  step as ⟨i1, ei1⟩
  step as ⟨t, back, et, lt, eb⟩
  step as ⟨t1, et1⟩
  step as ⟨i2, ei2⟩
  step as ⟨b3, e3⟩
  step as ⟨i3, ei3⟩
  step as ⟨b4, e4⟩
  have e : b4.val = [l] ++ sp.val ++ [i] ++ [j] := by
    have e2 : (back t1).val = [l] ++ sp.val ++ [0#u8, 0#u8] := by
      rw [eb, e1, et1]; simp [List.setSlice!, h, Array.repeat, List.replicate]
    rw [e4, e3, Array.set_val_eq, Array.set_val_eq, e2, ei2, ei3, hs]
    simp [h]
  simp only [lift, bind_tc_ok]
  apply spec_bind (on_element_spec _ _ _ ha (by have := b4.property; simp only [to_slice_val]; scalar_tac))
  intro v hv
  apply spec_bind (g_bytes hX _ _ _ (lab := "freshet/tag") (k := 10) (by decide) rfl (by simp [setting.TAG_LEN]))
  rintro u ⟨h1, h2⟩
  apply spec_bind (copy_whole _ _ _ (by simp [h1]))
  intro r hr
  apply spec_bind (wipe_bytes v)
  intro _ _
  apply spec_bind (wipe_bytes u)
  intro _ _
  exact (spec_ok _).2 (by rw [hr, deref_val, h2]; simp [Spec.tag, hv, e, le_one])
@[step] theorem label_check_spec (hX : Runs X O) (dig : A64) (l i : U8) (a : Elem) (ha : Reduced a) :
    label.check dig l i a ⦃ r => bytes r.val = check O (bytes dig.val) l.val i.val (elem U a) ∧ r.val.length ≤ 32 ⦄ := by
  unfold label.check
  simp only [lift, bind_tc_ok]
  apply spec_bind (on_element_spec _ _ _ ha (by simp only [to_slice_val]; scalar_tac))
  intro v hv
  apply spec_bind (Pₘ := fun r : alloc.vec.Vec U8 => bytes r.val = check O (bytes dig.val) l.val i.val (elem U a) ∧ r.val.length ≤ 32)
  · split
    · refine spec_mono (g_bytes hX _ _ _ (lab := "freshet/check") (k := 32) (by decide) rfl rfl) ?_
      rintro u ⟨h1, h2⟩
      exact ⟨by rw [h2, check, if_pos (by scalar_tac)]; simp [hv, Array.make, le_one], by omega⟩
    · refine spec_mono (g_bytes hX _ _ _ (lab := "freshet/key") (k := 24) (by decide) rfl rfl) ?_
      rintro u ⟨h1, h2⟩
      exact ⟨by rw [h2, check, if_neg (by scalar_tac)]; simp [hv, Array.make, le_one], by omega⟩
  intro r hr
  apply spec_bind (wipe_bytes v)
  intro _ _
  exact (spec_ok _).2 hr
@[step] theorem label_salt_spec (hX : Runs X O) (hw : Wide) (dig : A64) (b : Slice U8) (h : Short b.val) :
    label.salt dig b ⦃ r => ∀ p, bytes b.val = encs p → bytes r.val = salt O (bytes dig.val) p ⦄ := by
  unfold Wide at hw; unfold Short at h
  unfold label.salt
  simp only [lift, bind_tc_ok]
  apply spec_bind (joined_spec _ _ _ (by have := dig.property; simp only [to_slice_val, empty_val, List.length_nil]; scalar_tac))
  intro v hv
  apply spec_bind (g_bytes hX _ _ _ (lab := "freshet/salt") (k := 48) (by decide) rfl (by simp [SALT_LEN]))
  rintro u ⟨h1, h2⟩
  apply spec_bind (copy_whole _ _ _ (by simp [h1]))
  intro r hr
  exact (spec_ok _).2 fun p hp => by rw [hr, deref_val, h2]; simp [salt, hv, Std.Array.empty, hp]
@[step] theorem label_pad_spec (hX : Runs X O) (dig : A64) (i : U8) (a : Elem) (n : Usize) (ha : Reduced a) :
    label.pad dig i a n ⦃ r => Red r.val ∧ r.val.length = n.val ∧ fq r.val = pad O (bytes dig.val) i.val (elem U a) n.val ⦄ := by
  unfold label.pad
  simp only [lift, bind_tc_ok]
  apply spec_bind (on_element_spec _ _ _ ha (by simp only [to_slice_val]; scalar_tac))
  intro v hv
  apply spec_bind (g_vals hX _ _ _ _ (lab := "freshet/pad") (by decide) rfl)
  rintro ⟨_, u⟩ ⟨-, h1, h2, h3⟩
  apply spec_bind (wipe_bytes v)
  intro _ _
  exact (spec_ok _).2 ⟨h1, h2, by rw [h3]; simp [pad, hv, Array.make, le_one]⟩

end Refine.Freshet
