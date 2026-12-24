import Refine.Freshet.Proof.Puts
import Refine.Freshet.Proof.Setting
/-! # Constants, hashes and writers -/
noncomputable section
namespace Refine.Freshet
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust freshet Spec Classical
open Refine.RangeKeys (Wide A64 empty_val)

/-- A vector of values that copy as themselves copies as itself. -/
theorem vec_copy {T : Type} (c : core.clone.Clone T) (h : ∀ a, c.clone a = ok a) (v : alloc.vec.Vec T) :
    alloc.vec.CloneVec.clone c v = ok v := by
  obtain ⟨u, e, hu⟩ := spec_imp_exists (Slice.clone_spec (clone := c.clone) (s := v.slice) fun a _ => h a)
  simp [alloc.vec.CloneVec.clone, e, ← hu]

theorem constants : Constants := by
  have row : ∀ a, (core.clone.CloneArray 9#usize core.clone.CloneU32).clone a = ok a := fun a => by
    obtain ⟨b, e, rfl⟩ := spec_imp_exists (core.array.CloneArray.clone_spec core.clone.CloneU32 a fun _ _ => rfl)
    exact e
  refine ⟨by simp [SALT_LEN], by unfold FINAL_LEN SALT_LEN; have := sig_len; step*, by unfold table.ENTRY_LEN; step*,
    by unfold table.NONE; rfl, by simp [table.SHIFTS], by simp [members.LOCKED, members.VOUCH, members.RETIRE, members.JOIN],
    by simp [locks_len, poly_len, tag_len, spice_len], by unfold setting.KEY_FIRST; rfl, by unfold setting.KEY_SECOND; rfl,
    by unfold setting.NONCE_FIRST; rfl, fun x => ?_, fun x => ?_, fun x => ?_, fun x => ?_⟩
  · obtain ⟨y, e, rfl⟩ := spec_imp_exists (setting_clone_spec x)
    exact e
  · unfold table.Terms.Insts.CoreCloneClone.clone
    simp only [vec_clone, lift, bind_tc_ok]
  · unfold lock.Ballot.Insts.CoreCloneClone.clone
    simp only [vec_clone, vec_copy _ row, bind_tc_ok]
  · unfold notarization.Opened.Insts.CoreCloneClone.clone
    simp only [vec_clone, array_clone, lift, bind_tc_ok]

theorem salt_bytes [X : Ext] {O : Oracles} (hX : Runs X O) (hw : Wide) (dig : A64) (b : Slice U8) (h : Short b.val) :
    label.salt dig b ⦃ r => bytes r.val = bytesG O "freshet/salt" (bytes dig.val ++ bytes b.val) 48 ⦄ := by
  unfold Wide at hw; unfold Short at h
  unfold label.salt
  simp only [lift, bind_tc_ok]
  apply spec_bind (joined_spec _ _ _ (by have := dig.property; simp only [to_slice_val, empty_val, List.length_nil]; scalar_tac))
  intro v hv
  apply spec_bind (g_bytes hX _ _ _ (lab := "freshet/salt") (k := 48) (by decide) rfl (by simp [SALT_LEN]))
  rintro u ⟨h1, h2⟩
  apply spec_bind (copy_whole _ _ _ (by simp [h1]))
  intro r hr
  exact (spec_ok _).2 (by rw [hr, deref_val, h2]; simp [hv, Std.Array.empty])

theorem labels [Lock] (O : Oracles) : Labels O := fun hw hX d b c n hb hc =>
  ⟨label_table_spec hX hw n b hb, label_members_spec hX hw n b c hb hc, label_digest_spec hX hw d b hb, label_multipliers_spec hX d,
    salt_bytes hX hw d b hb, fun coins => spec_mono (label_private_spec hX hw coins d b n hb) fun _ h => ⟨h.1, h.2.2⟩,
    fun l i j => ⟨label_spice_spec hX hw b l d hb, fun a ha => ⟨spec_mono (label_check_spec hX d l i a ha) fun _ h => h.1,
      spec_mono (label_pad_spec hX d i a n ha) fun _ h => ⟨h.1, h.2.2⟩, fun h => label_tag_spec hX d l b i j a h ha⟩⟩⟩

theorem writers [Lock] : Writers := fun hw out v l ho hv hl => by
  have := max_eq hw
  unfold Short at ho
  exact ⟨fun h1 h2 => spec_mono (put_share_spec out v hv h1 (by omega)) fun _ h => h.1,
    fun h1 => spec_mono (put_elements_spec out l hl (by omega)) fun _ h => h.1, carry_spec l v hl hv⟩

end Refine.Freshet
