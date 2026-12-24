import Refine.Freshet.Proof.Prepare.Deal.Lots
import Refine.Freshet.Proof.Prepare.Deal.Receive
/-! # deal.rs -/
noncomputable section
namespace Refine.Freshet.Prepare
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust freshet Spec Classical freshet.prepare
open Refine.Nilas (label first field Within modQ modB IsMat Small intVec weights Words WordsK bodyBytes padBytes byteList)
open Refine.RangeKeys (fq Red AllRed rowsOf arrays Wide Gives Moves Replies A32 A64 Strings)
open Refine.RangeKeys.Spec (Vals cut zeros pack unpack packedLen lagrange points numbers blend inner addVals subVals seedBytes SeedsFit)
variable {O : Oracles} {g : Group} {grp : shape.Group} {sh : Shape}
open Deals
open Refine.RangeKeys (srange sto vpush dext vfill zmut znew uadd umul fq_length fq_append fq_take fq_cut cut_length seed_bytes_spec)

variable [X : Ext]
@[step] theorem dealing_new_spec (U : At X O grp g) {x : shape.Shape} (hx : (shapeOf x).Fits g) (sid : A64) (i : U8) (fresh : Slice U32)
    (hr : Red fresh.val) (hl : fresh.val.length = (shapeOf x).fresh g) : deal.Dealing.new grp x sid i fresh ⦃ d =>
      dealingOf d = .new O g (shapeOf x) (bytes sid.val) i.val (fq fresh.val) ∧ DealingRed d ∧
      Sized (dealingOf d).low 1 ((shapeOf x).low g) ∧ Sized (dealingOf d).high g.s.slots ((shapeOf x).high g) ∧
      d.digests.val.length = 64 * (shapeOf x).keyLots ∧ d.back.val.length = (shapeOf x).listedAt g ((shapeOf x).lots g) ⦄ := by
  have hG := U.group
  have hw := U.wide
  have hW : 2 ^ 62 ≤ Usize.max := hw
  have hs := hG.setting.ok.sizes
  have hf := hG.setting.f
  have hn := hG.setting.slots
  obtain ⟨-, -, -, -, -, -, -, c⟩ := deal_sizes
  obtain ⟨-, -, -, -, -, -, -, s0, -, -, s1, -, -, s2, s3, -⟩ := hx.sizes hG.setting.ok
  have k0 : (shapeOf x).keyLots ≤ (shapeOf x).lots g := (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
  have k1 : (shapeOf x).openingsAt g = 17 * (shapeOf x).lots g := rfl
  have k2 : (shapeOf x).masterAt g = (shapeOf x).openingsAt g + 17 * (shapeOf x).keyLots := rfl
  have k3 : (shapeOf x).low g = (shapeOf x).masterAt g + 17 + 36 * (shapeOf x).views + 16 := rfl
  have k4 : (shapeOf x).high g = g.s.width * (shapeOf x).lots g + 10 := rfl
  rw [Shape.fresh] at hl
  unfold deal.Dealing.new
  simp only [znew, zmut, bind_tc_ok, uncurry_apply_pair]
  apply spec_bind (lots_spec hw hG hx); intro n en
  apply spec_bind (width_spec hG); intro w ew
  apply spec_bind (openings_at_spec hw hG hx); intro o eo
  apply spec_bind (master_at_spec hw hG hx); intro m em
  apply spec_bind (low_spec hw hG hx); intro lo el
  apply spec_bind (vfill _ _ lo rfl); intro z ez
  have lz : z.val.length = lo.val := by rw [ez, List.length_replicate]
  have lz' := vec_len_val z
  step as ⟨t, et, _⟩
  replace et : t.val = (shapeOf x).low g - (shapeOf x).masterAt g := by omega
  apply spec_bind (write_to z o (by omega)); rintro ⟨s, put⟩ ⟨t1, t2⟩
  simp only [uncurry_apply_pair]
  apply spec_bind (sto fresh o (by omega)); rintro s' ⟨t3, t4⟩
  apply spec_bind (copy_over _ s s' (t1.trans t4.symm)); rintro _ rfl
  have e1 := t2 _ t4
  rw [t3, ez, List.drop_replicate] at e1
  have l1 := congrArg List.length e1
  rw [List.length_append, List.length_take, List.length_replicate] at l1
  apply spec_bind (write_from _ m t.val (by omega)); rintro ⟨u, put'⟩ ⟨u1, u2⟩
  simp only [uncurry_apply_pair]
  apply spec_bind (uadd _ _ (by omega)); intro p ep
  apply spec_bind (srange fresh o p t.val ep (by omega)); rintro u' ⟨u3, u4⟩
  apply spec_bind (copy_over _ u u' (u1.trans u4.symm)); rintro _ rfl
  have e2 := u2 _ u4
  rw [e1, u3, List.take_append, List.take_of_length_le (by rw [List.length_take]; omega), List.take_replicate, List.length_take,
    show min (m.val - min o.val fresh.val.length) (lo.val - o.val) = 17 * (shapeOf x).keyLots by omega, eo, et] at e2
  have r2 : Red _ := e2 ▸ ((hr.take _).append (red_zeros _)).append (hr.cut _ _)
  have e3 := congrArg fq e2
  rw [fq_append, fq_append, fq_take, fq_zeros, fq_cut] at e3
  have lf := fq_length fresh.val
  have lh : ((fq fresh.val).take ((shapeOf x).openingsAt g)).length = (shapeOf x).openingsAt g := by rw [List.length_take]; omega
  apply spec_bind (high_spec hw hG hx); intro hi eh
  apply spec_bind (vfill _ _ hi rfl); intro v ev
  apply spec_bind (vfill _ v grp.setting.slots (words_clone v)); intro v1 ev1
  apply spec_bind (masks_loop fresh _ n w o t v1 v hr (by omega) ev1 (by rw [ev, eh, k4, ew, en])); rintro high ⟨m1, m2⟩
  rw [hn, ew, en, eo, et] at m2
  apply spec_bind (seed_bytes_spec _ m (by rwa [deref_val]) (by
    rw [deref_val, ← fq_length, e3, List.length_append, List.length_append, lh, List.length_replicate, cut_length]; omega))
  intro key ek
  rw [deref_val, e3, cut, List.drop_left' (by rw [List.length_append, lh, List.length_replicate]; omega), cut, List.take_take,
    min_eq_left (by omega), ← cut] at ek
  apply spec_bind (umul _ _ (by rw [c]; omega)); intro _ _
  apply spec_bind (lots_loop U hx sid i (fq fresh.val)
    (cut (fq fresh.val) ((shapeOf x).openingsAt g) ((shapeOf x).low g - (shapeOf x).masterAt g))
    (fun u => cut (fq fresh.val) ((shapeOf x).openingsAt g + ((shapeOf x).low g - (shapeOf x).masterAt g) + 10 * u) 10)
    n w o ⟨key⟩ _ high _ _ _ en ew eo (by omega) ⟨r2, m1, by rw [e3]; simp, by rw [m2]; simp, by simp, by simp, rfl,
      by simp [Shape.bodyAt, Shape.keyLots], by simp, by simp, by simp⟩)
  rintro ⟨zero, rows, ds, back, ls⟩ ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
  dsimp only at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  rw [en] at h3 h4 h5 h6 h7 h8 h9 h10 h11
  rw [min_eq_right k0] at h3 h5 h6
  rw [Nat.sub_eq_zero_of_le k0, Nat.mul_zero, List.replicate_zero, List.append_nil] at h3
  simp only [Nat.sub_self, Nat.mul_zero, List.replicate_zero, List.append_nil] at h4
  simp only [uncurry_apply_pair]
  apply spec_bind (dext back ls (by omega)); rintro b ⟨b1, b2⟩
  apply spec_bind (ct.open_slice_spec _ _); intro _ _
  apply spec_bind (ct.open_slice_spec _ _); intro _ _
  apply spec_bind (uadd _ _ (by scalar_tac)); intro _ _
  apply spec_bind (vpush _ zero (by rw [with_capacity_val, List.length_nil]; omega)); rintro low ⟨a1, -⟩
  rw [with_capacity_val, List.nil_append] at a1
  have a2 : rowsOf low.val = [fq zero.val] := by rw [a1]; rfl
  refine (spec_ok _).2 ⟨?_, ⟨fun y hy => ?_, h2⟩, ⟨congrArg List.length a2, fun r hr => ?_⟩, ⟨?_, fun r hr => ?_⟩, h6, ?_⟩
  · simp only [dealingOf, Dealing.new, a2, h3, h4, h5, b1, h7, h10, ek]
  · rw [a1] at hy
    exact List.mem_singleton.1 hy ▸ h1
  · rw [dealingOf, a2] at hr
    rw [List.mem_singleton.1 hr, h3, List.length_append, List.length_append, lh, flat_length fun a => form_vals _ _ _ _, cut_length]
    omega
  · rw [dealingOf, h4, List.length_map, List.length_range]
  · rw [dealingOf, h4] at hr
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hr
    have := List.mem_range.1 hj
    rw [List.length_append, flat_length fun a => atSlot_length _ _, cut_length]
    omega
  · rw [b2, h8, h11, Shape.listedAt]

end Refine.Freshet.Prepare
