import Refine.FrazilLarge.Proof.View.Base
/-! # The product with A, rd, the shift and Pick -/
noncomputable section
namespace Refine.FrazilLarge.View
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil_large Refine.SeedEngine Refine.SeedEngine.Proof Refine.LargeEngine Classical
open frazil_large.profile (Profile)
open frazil_large.key (Group)
open large_engine.base (Ring)
open large_engine.points (Terms)
open Common (Bytes Vec)
open Refine.Mldsa (read Gives)
open _root_.Moulin (Digits phase)
open Refine.Frazil (halves Chosen chosen pickOn H IsPick IsDigits)
open Refine.Frazil.Proof (steer_eq chosen_fit)
open Refine.Frazil.Proof.View (low_byte flat_get below_get expands)
variable [X : frazil.Ext]

theorem offsets_spec (hX : Real X) (g : Group) (hg : FitGroup g) : view.offsets g ⦃ t => HasTable t g ⦄ := by
  have lp := hg.pk.1
  simp only [view.offsets, lift, bind_tc_ok, Array.to_slice_mut, uncurry_apply_pair]
  step as ⟨s, hs, ls⟩
  have ls : s.val.length = 32 := by simpa using ls
  step as ⟨s2, h2⟩
  have e : List.ofFn (fixed 32 ((Array.repeat 32#usize 0#u8).from_slice s2).val) = rho g := by
    rw [Array.from_slice_val _ _ (by simpa [h2] using ls), h2, ofFn_fixed _ _ ls, hs, rho]
    simp [List.slice, bytes_take]
  have ex := expands (e ▸ hg.matrix.1)
  rw [← hX.hashes] at ex
  exact spec_bind (Refine.Moulin.Fips.expand_spec _ ex) fun m hm => Refine.Moulin.Steer.new_spec hm
omit X in
theorem times_spec (g : Group) (hg : FitGroup g) (v : Slice U32) (x : Vec 5 Common.Fq) (hv : Below Common.q v.val x) :
    view.times g v ⦃ r => Below Common.q r.val ((matrix g).app x) ⦄ := by
  obtain ⟨lv, ev⟩ := below_get.1 hv
  have big := usize_big
  simp only [view.times, lift, bind_tc_ok, Array.to_slice_mut, uncurry_apply_pair, core.slice.SliceArray.as_flattened_mut,
    core.slice.SliceArray.as_flattened]
  rw [dif_pos (by rw [(flat_get _).1]; simp; omega)]
  simp only [bind_tc_ok, uncurry_apply_pair]
  step with core.slice.Slice.copy_from_slice.step_spec as ⟨s2, h2⟩
  · rw [Slice.length, Slice.length, Slice.from_val, (flat_get _).1, lv]; simp
  generalize hy : Array.to_slice (Array.from_slice _ _) = y
  have ly : y.val.length = 5 := by rw [← hy]; simp
  have ey : ∀ i < 5, ∀ k < 256, (y.val[i]!).val[k]! = v.val[256 * i + k]! := fun i hi k hk => by
    rw [← hy, to_slice_val, Array.from_slice_val _ _ (by simp), Slice.from_val, getElem!_pos _ i (by simpa using hi), List.getElem_mapIdx,
      dif_pos (by simp [h2]; omega)]
    simp [h2, hk]
  have ex : Fips204.flat (Refine.Mldsa.vq y.val 5) = x := funext fun n => by
    have := n.isLt
    simp only [Fips204.flat, Refine.Mldsa.vq, Refine.Mldsa.rq, Fin.getElem_fin, Vector.getElem_ofFn, Fin.coe_divNat, Fin.coe_modNat]
    rw [ey _ (by omega) _ (by omega), Nat.div_add_mod, ev n, ZMod.natCast_zmod_val]
  have red : Refine.Mldsa.AllRed y.val 5 := ⟨ly.ge, fun i hi k hk => by
    rw [ey i hi k hk]; exact (ev ⟨256 * i + k, by omega⟩).trans_lt (ZMod.val_lt _)⟩
  refine spec_bind (Refine.Mldsa.times_spec g.a (hat g) y _ hg.matrix.2 red (by simp)) fun s ⟨hr, hs, same⟩ => ?_
  have ls : s.val.length = 6 := by simpa using same.1
  rw [dif_pos (by rw [(flat_get _).1]; simp; omega), bind_tc_ok]
  refine spec_mono (alloc.slice.Slice.to_vec_spec core.clone.CloneU32 _ fun _ _ => rfl) fun r e => ?_
  rw [show r.val = r.slice.val from rfl, ← e, Slice.from_val, to_slice_val, Array.from_slice_val _ _ (by simpa using ls)]
  refine below_get.2 ⟨by rw [(flat_get _).1, ls], fun n => ?_⟩
  have := n.isLt
  have e := congrFun (congrArg Fips204.flat hs) n
  rw [Fips204.matrixVectorNTT_intt, Fips204.flat_matrixVector, ex] at e
  have e2 : (matrix g).app x n = ((s.val[n.val / 256]!).val[n.val % 256]!.val : Common.Fq) := by
    refine Eq.trans ?_ (e.symm.trans ?_)
    · simp only [Common.Mat.app, matrix]
      refine Finset.sum_congr rfl fun j _ => congrArg (fun a => Common.ringMul a _ j _) (funext fun k => ?_)
      simp only [Fips204.toMat, Fips204.untransform, Fin.getElem_fin, Vector.getElem_map, Vector.get_eq_getElem]
    · simp only [Fips204.flat, Refine.Mldsa.vq, Refine.Mldsa.rq, Fin.getElem_fin, Vector.getElem_ofFn, Fin.coe_divNat, Fin.coe_modNat]
  rw [(flat_get _).2 _ (by omega), e2, ZMod.val_natCast, Nat.mod_eq_of_lt (hr.2 _ (by omega) _ (by omega))]

theorem phases_spec (v : Slice U32) (x : Vec 6 Common.Fq) (hv : Below Common.q v.val x) : view.phases v ⦃ r => IsDigits r.val (phase x) ⦄ :=
  (show view.phases = frazil.view.phases from rfl) ▸ Frazil.Proof.phases_spec v x hv
omit X in
theorem shift_loop_eq : view.shift_loop = frazil.view.shift_loop := by
  funext s o
  unfold view.shift_loop frazil.view.shift_loop view.shift_loop.body frazil.view.shift_loop.body
  rw [first_part, Frazil.Proof.View.first_part]
theorem shift_spec (κ : Slice U8) (d₁ : Digest) (i : Usize) (y : Vec 5 ℤ) (h : shiftOf (bytes κ.val) (bytes d₁.val) i.val = some y) :
    view.shift κ d₁ i ⦃ r => Below Common.q r.val (Common.modq y) ⦄ := by
  unfold shiftOf at h
  dsimp only at h
  split at h
  swap; · cases h
  rename_i e
  obtain rfl := Option.some.inj h
  simp only [view.shift, lift, bind_tc_ok, first_part]
  refine spec_bind (oracle_spec _ _ (by constructor <;> decide +kernel)) fun st hs => ?_
  rw [show joined _ = bytes κ.val ++ bytes d₁.val ++ le 1 i.val by rw [← low_byte]; simp [joined, Rust.parts]] at hs
  step as ⟨n, _⟩
  refine spec_bind (shift_loop_eq ▸ Frazil.Proof.shift_loop_spec _ e st hs _ rfl) fun o ho => ?_
  step as ⟨r, hr⟩
  have l := Nat.find_spec e
  have lo := congrArg List.length ho
  rw [nats_length, List.length_map] at lo
  refine below_get.2 ⟨by rw [hr]; simp; omega, fun k => ?_⟩
  have hk := k.isLt
  have := List.getElem_of_eq ho (i := k.val) (by simp; omega)
  rw [hr, getElem!_pos _ _ (by simp; omega), List.getElem_take, Common.modq, getElem!_pos _ _ (by omega)]
  simp only [nats, List.getElem_map] at this
  rw [this]; push_cast; rfl

omit X in
theorem sized_digits {w : List U16} (h : Sized 1536 (2 ^ 14) w) : IsDigits w fun k => ((nats w)[k.val]! : ℕ) := by
  refine below_get.2 ⟨h.1, fun i => ?_⟩
  have hi : i.val < w.length := h.1 ▸ i.isLt
  rw [getElem!_pos w _ hi, getElem!_pos (nats w) _ (by simpa using hi)]
  simp only [nats, List.getElem_map]
  exact (ZMod.val_natCast_of_lt (h.2 _ (List.getElem_mem hi))).symm
theorem picked_spec (hX : Real X) (g : Group) (hg : FitGroup g) (t) (μ d₁ : Digest) (κ : Slice U8) (i : Usize) (w : Slice U16) (y)
    (ht : HasTable t g) (hw : Sized 1536 (2 ^ 14) w.val) (hy : pickAt g (bytes μ.val) (bytes κ.val) (bytes d₁.val) i.val (nats w.val) = some y) :
    view.picked (g, t) (μ, κ, d₁) i w ⦃ r => Option.Rel IsChosen r y ⦄ := by
  unfold pickAt at hy
  obtain ⟨y, hy', rfl⟩ := Option.map_eq_some_iff.1 hy
  clear hy
  have hw := sized_digits hw
  generalize (fun k : Fin (6 * 256) => (((nats w.val)[k.val]! : ℕ) : ZMod (2 ^ 14))) = W at *
  have fit := @chosen_fit (matrix g) (bytes μ.val) W y
  simp only [view.picked]
  refine spec_bind (shift_spec κ d₁ i y hy') fun s hs => spec_bind (times_spec g hg _ _ ((deref_val s).symm ▸ hs)) fun v hv => ?_
  refine spec_bind (phases_spec _ _ ((deref_val v).symm ▸ hv)) fun m hm => ?_
  refine spec_bind (show view.picked_loop0 _ w m ⦃ _ ⦄ from Frazil.Proof.add_phases_spec w m W _ hw hm) fun m' hm' => ?_
  have ph := Refine.Moulin.Steer.phased_of_below (l := m'.deref.val) ((deref_val m').symm ▸ hm')
  refine spec_bind (Refine.Moulin.Steer.steer_spec (r := _root_.Moulin.Proof.Class.c32.row) ht rfl (near := view.MARGIN)
    (by unfold view.MARGIN; rfl) μ _ ph) fun o ho => ?_
  rw [show X.toMoulinCore.H = H by rw [hX.hashes]; rfl, steer_eq] at ho
  rw [chosen] at fit ⊢
  generalize pickOn _ _ _ = z at ho fit
  cases z with
  | none =>
    cases ho
    simp only [branch_none, from_residual_eq, bind_tc_ok]
    exact (spec_ok _).2 Option.Rel.none
  | some z =>
    cases ho with | some hp =>
    rename_i p
    simp only [branch_some, bind_tc_ok]
    refine spec_bind (Refine.Moulin.Steer.shift_spec p z.offset hp.1) fun off hoff => ?_
    refine spec_bind (show view.picked_loop1 _ s off ⦃ _ ⦄ from Frazil.Proof.add_offset_spec s off y _ hs hoff) fun r hr => ?_
    exact (spec_ok _).2 (Option.Rel.some ⟨hr, hp, fit rfl⟩)

end Refine.FrazilLarge.View
