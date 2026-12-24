import Refine.NunatakCores.Proof.Profile.Facts
import Refine.SeedEngine.Proof.Small.Field
import Refine.Mldsa.Proof.Scalar
/-! # The numbers of a row -/
noncomputable section
namespace Refine.NunatakCores.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust nunatak_cores Refine.SeedEngine Classical
open nunatak_cores.profile (Profile Form Roles)
open Refine.SeedEngine.Proof
variable {p : Profile}

theorem formEq_eq (a b : Form) : profile.Form.Insts.CoreCmpPartialEqForm.eq a b = ok (decide (a = b)) := by
  cases a <;> cases b <;> simp [profile.Form.Insts.CoreCmpPartialEqForm.eq, read_discriminant, profile.Form.read_discriminant]
@[step] theorem formEq_spec (a b : Form) : profile.Form.Insts.CoreCmpPartialEqForm.eq a b ⦃ r => (r = true ↔ a = b) ⦄ := by
  simp [formEq_eq]
theorem sizes_eq {N : Usize} (a b : Array Usize N) :
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqUsize a b = ok (decide (a = b)) := by
  obtain ⟨r, e, h⟩ := spec_imp_exists (core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqUsize a.to_slice b.to_slice
    fun x y => by simp)
  have : a.to_slice = b.to_slice ↔ a = b := by
    rw [Slice.eq_iff]; exact ⟨fun h => Aeneas.Std.Array.ext _ _ (by simpa using h), fun h => by rw [h]⟩
  have e' : r = decide (a = b) := by rw [Bool.eq_iff_iff, h, this]; simp
  rw [← e', ← e]
  simp [core.array.equality.PartialEqArray.eq, core.slice.cmp.PartialEqSlice.eq]
theorem profileEq_eq (a b : Profile) : profile.Profile.Insts.CoreCmpPartialEqProfile.eq a b = ok (decide (a = b)) := by
  have ne : ∀ {α : Type} (f : Profile → α), f a ≠ f b → (ok false : Result Bool) = ok (decide (a = b)) := fun f h => by
    rw [decide_eq_false fun e => h (congrArg f e)]
  simp only [profile.Profile.Insts.CoreCmpPartialEqProfile.eq, formEq_eq, sizes_eq, bind_tc_ok, decide_eq_true_eq]
  iterate 11 (split; swap; · first | exact ne _ ‹_›)
  cases a; cases b
  simp_all
@[step] theorem profileEq_spec (a b : Profile) : profile.Profile.Insts.CoreCmpPartialEqProfile.eq a b ⦃ r => (r = true ↔ a = b) ⦄ := by
  simp [profileEq_eq]
@[step] theorem profileClone_spec (a : Profile) : profile.Profile.Insts.CoreCloneClone.clone a ⦃ r => r = a ⦄ := by
  simp [profile.Profile.Insts.CoreCloneClone.clone]
theorem t_spec' (h : Cores p) : Profile.t p ⦃ r => r.val = T p ⦄ := by
  have := h.f_le
  unfold Profile.t T
  step as ⟨r, hr⟩
  exact hr
@[step] theorem t_spec (h : Row p) : Profile.t p ⦃ r => r.val = T p ⦄ :=
  t_spec' (.inl h)
theorem block_spec' (h : Cores p) : Profile.block p ⦃ r => r.val = block p ⦄ := by
  have := h.block_eq
  unfold Profile.block block
  step as ⟨r, hr⟩
  simpa [profile.CORE] using hr
@[step] theorem block_spec (h : Row p) : Profile.block p ⦃ r => r.val = block p ⦄ :=
  block_spec' (.inl h)
theorem preparers_spec' (h : Cores p) : Profile.preparers p ⦃ r => r.val = preparing p ⦄ := by
  have := h.f_le
  unfold Profile.preparers preparing
  split
  · rw [if_pos (by scalar_tac)]
    step as ⟨i, hi⟩
    step as ⟨r, hr⟩
    omega
  · rw [if_neg (by scalar_tac)]; simp
@[step] theorem preparers_spec (h : Row p) : Profile.preparers p ⦃ r => r.val = preparing p ⦄ :=
  preparers_spec' (.inl h)
theorem small_spec' (h : Cores p) : Profile.small p ⦃ e => IsSmall e (deg p) ⦄ := by
  have := h.f_le; have := h.n_le; have := h.slots_le
  unfold Profile.small deg
  step as ⟨i, hi⟩
  step as ⟨j, hj⟩
  refine spec_mono (of_spec j) fun e he => ?_
  rwa [hj, hi] at he
@[step] theorem small_spec (h : Row p) : Profile.small p ⦃ e => IsSmall e (deg p) ⦄ :=
  small_spec' (.inl h)
theorem sized_spec (p : Profile) (t : seed_engine.keys.Terms) : Profile.sized p t ⦃ r => (r = true ↔ Serves t p) ⦄ := by
  unfold Profile.sized Serves
  split_ifs <;> simp [*]
@[step] theorem fits_spec (p : Profile) (t : seed_engine.keys.Terms) : Profile.fits p t ⦃ r => (r = true ↔ Serves t p) ⦄ := by
  unfold Profile.fits
  refine spec_bind (sized_spec p t) fun b hb => ?_
  rw [← hb]
  cases b <;> cases t.long <;>
    simp [seed_engine.keys.Long.Insts.CoreCmpPartialEqLong.eq, read_discriminant, seed_engine.keys.Long.read_discriminant]
theorem slotE_spec' (s : Usize) (h : Cores p) (hs : s.val < p.slots.val) : Profile.slot p s ⦃ r => IsE (deg p) r (slotE p s.val) ⦄ := by
  have hd := h.degree.2
  have := h.f_le; have := h.n_le; have := h.slots_le
  unfold Profile.slot slotE IsE
  split
  · subst s
    simp [inE, digits]
  · have : s.val ≠ 0 := by scalar_tac
    step as ⟨i, hi⟩
    have e : (UScalar.cast .U8 i).val = p.n.val + s.val := by
      rw [UScalar.cast_val_eq, hi]; exact Nat.mod_eq_of_lt (by show _ < 2 ^ 8; omega)
    rw [e, if_neg this]
    exact ⟨by omega, rfl⟩
@[step] theorem slotE_spec (s : Usize) (h : Row p) (hs : s.val < p.slots.val) : Profile.slot p s ⦃ r => IsE (deg p) r (slotE p s.val) ⦄ :=
  slotE_spec' s (.inl h) hs
@[step] theorem first_dealer_spec (p : Profile) (s : Usize) : Profile.first_dealer p s ⦃ r => r.val = firstDealer p s.val ⦄ := by
  unfold Profile.first_dealer firstDealer
  rw [formEq_eq, bind_tc_ok]
  refine spec_bind (Pₘ := fun x : Usize × Bool => x.1.val = p.f.val ∧
    (x.2 = true ↔ p.form = .Coarse ∧ 0 < p.approvers.val ∧ 1 < p.slots.val ∧ (p.f.val = 3 ∨ p.f.val = 4))) ?_ ?_
  · split
    · split
      · split
        · split <;> simp_all
        · simp_all
      · simp_all
    · simp_all
  · rintro ⟨i, shared⟩ ⟨h1, h2⟩
    dsimp only at h1 h2
    change (if shared = true then (if s = 0#usize then ok i else ok 0#usize) else ok 0#usize : Result Usize) ⦃ r => r.val = _ ⦄
    split
    · have := h2.1 ‹_›
      split
      · subst s; simp [this, h1]
      · rw [if_neg (by scalar_tac)]; simp
    · have := mt h2.2 ‹_›
      rw [if_neg (by tauto)]; simp
theorem to_i64 {ty} (x : UScalar ty) (h : x.val < 2 ^ 63) : (UScalar.hcast .I64 x).val = x.val := by
  simp only [UScalar.hcast_val_eq, IScalarTy.I64_numBits_eq, Int.bmod_def]
  split_ifs <;> omega
theorem mask_at (p : Profile) (i : Usize) (hi : i.val < 4) : Array.index_usize p.masks i ⦃ r => r.val = width p i.val ⦄ := by
  have := p.masks.property
  step as ⟨r, hr⟩
  simp only [width, nats, hr]
  rw [getElem!_pos _ _ (by simp; scalar_tac)]
  simp
@[step] theorem mask_sums_spec (h : Row p) (e : p.form = .Exact) : Profile.mask_sums p ⦃ a b => a.val = maskSum p 0 ∧ b.val = maskSum p 2 ⦄ := by
  obtain ⟨-, h0, h1, h2, h3⟩ := h.exact e
  have := h.f_le
  have b0 : 1 ≤ width p 0 ∧ width p 0 ≤ 288 := by simp at h0; omega
  have b1 : 1 ≤ width p 1 ∧ width p 1 ≤ 4 := by simp at h1; omega
  have b2 : 1 ≤ width p 2 ∧ width p 2 ≤ 288 := by simp at h2; omega
  have b3 : 1 ≤ width p 3 ∧ width p 3 ≤ 4 := by simp at h3; omega
  have hT : T p ≤ 9 := by unfold T; omega
  unfold Profile.mask_sums maskSum
  step as ⟨t, ht⟩
  step with mask_at as ⟨w, hw⟩
  step with mask_at as ⟨i, hi⟩
  step with mask_at as ⟨w2, hw2⟩
  step with mask_at as ⟨i2, hi2⟩
  replace hw : w.val = width p 0 := hw
  replace hi : i.val = width p 1 := hi
  replace hw2 : w2.val = width p 2 := hw2
  replace hi2 : i2.val = width p 3 := hi2
  step as ⟨i1, hi1⟩
  have : t.val * i1.val ≤ 9 * 288 := Nat.mul_le_mul (by omega) (by omega)
  step as ⟨i3, hi3⟩
  step as ⟨i4, hi4⟩
  have : w.val * i4.val ≤ 288 * 4 := Nat.mul_le_mul (by omega) (by omega)
  step as ⟨i5, hi5⟩
  step as ⟨i6, hi6⟩
  step as ⟨i7, hi7⟩
  step as ⟨i8, hi8⟩
  have : t.val * i8.val ≤ 9 * 288 := Nat.mul_le_mul (by omega) (by omega)
  step as ⟨i9, hi9⟩
  step as ⟨i10, hi10⟩
  have : w2.val * i10.val ≤ 288 * 4 := Nat.mul_le_mul (by omega) (by omega)
  step as ⟨i11, hi11⟩
  step as ⟨i12, hi12⟩
  step as ⟨i13, hi13⟩
  constructor
  · rw [hi7, to_i64 _ (by omega), hi6, hi3, hi5, hi1, hi4, ht, hw, hi]
  · rw [hi13, to_i64 _ (by omega), hi12, hi9, hi11, hi8, hi10, ht, hw2, hi2]
theorem zeros_pow (W : Words64) (x : Usize) (k : ℕ) (hk : k < 64) (hx : x.val = 2 ^ k) :
    core.num.Usize.trailing_zeros x ⦃ r => r.val = k ⦄ := by
  have all : ∀ k < 64, (List.range 64).findIdx (2 ^ k : ℕ).testBit = k := by decide +kernel
  rw [core.num.Usize.trailing_zeros, spec_ok, show System.Platform.numBits = 64 from W, hx, all k hk]
  exact u32_mk_val _ (by omega)
theorem wide_cast (W : Words64) (x : U32) : (UScalar.cast .Usize x).val = x.val := by
  rw [UScalar.cast_val_eq]
  refine Nat.mod_eq_of_lt ?_
  simp only [UScalarTy.numBits, show System.Platform.numBits = 64 from W]
  scalar_tac
theorem clog_eq {v : ℕ} (h : 1 < v) : Nat.clog 2 v = (v - 1).log2 + 1 := by
  have a := @Nat.lt_log2_self (v - 1)
  have b := Nat.log2_self_le (show v - 1 ≠ 0 by omega)
  refine le_antisymm ((Nat.clog_le_iff_le_pow (by norm_num)).2 (by omega)) ((Nat.lt_clog_iff_pow_lt (by norm_num)).2 (by omega))
@[step] theorem release_bits_spec (W : Words64) (h : Row p) : Profile.release_bits p ⦃ r => r.map (·.val) = releaseBits p ⦄ := by
  have := h.f_le
  have M : Usize.max = 2 ^ 64 - 1 := by rw [Usize.max, Usize.numBits, UScalarTy.numBits, W]
  unfold Profile.release_bits releaseBits
  rw [formEq_eq, bind_tc_ok]
  refine spec_bind (Pₘ := fun v : Usize => v.val = (if p.form = .Coarse then 72 * T p else 8 * T p * width p 0) ∧ 1 < v.val ∧ v.val < 2 ^ 15) ?_ ?_
  · split
    · have e : p.form = .Coarse := by simp_all
      step as ⟨i, hi⟩
      unfold T at *
      step as ⟨j, hj⟩
      rw [if_pos e]; omega
    · have e : p.form ≠ .Coarse := by simp_all
      have e' : p.form = .Exact := by cases hf : p.form <;> simp_all
      have h0 := (h.exact e').2.1
      have b0 : 1 ≤ width p 0 ∧ width p 0 ≤ 288 := by simp at h0; omega
      step as ⟨i, hi⟩
      unfold T at *
      step as ⟨j, hj⟩
      step with mask_at as ⟨w, hw⟩
      replace hw : w.val = width p 0 := hw
      have : j.val * w.val ≤ 72 * 288 := Nat.mul_le_mul (by omega) (by omega)
      have : 16 * 1 ≤ j.val * w.val := Nat.mul_le_mul (by omega) (by omega)
      step as ⟨k, hk⟩
      rw [if_neg e, ← hi, ← hj, ← hw]; omega
  · rintro v ⟨hv, h1, h2⟩
    step with mask_at as ⟨w, hw⟩
    replace hw : w.val = width p 1 := hw
    split
    · rw [if_pos (by scalar_tac)]; simp
    · have l : (v.val - 1).log2 < 15 := (Nat.log2_lt (by omega)).2 (by omega)
      have : 2 ^ ((v.val - 1).log2 + 1) ≤ 2 ^ 15 := Nat.pow_le_pow_right (by norm_num) l
      refine spec_bind (core.num.Usize.next_power_of_two_spec v (by rw [if_neg (by omega)]; omega)) fun x hx => ?_
      rw [if_neg (by omega)] at hx
      refine spec_bind (zeros_pow W x _ (by omega) hx) fun z hz => ?_
      simp only [lift, bind_tc_ok, spec_ok, Option.map_some]
      rw [if_neg (by scalar_tac), wide_cast W, hz, ← hv, clog_eq h1]
@[step] theorem joint_bits_spec (W : Words64) (a b : Usize) (h : Row p) (ha : a.val < 2 ^ 32) (hb : b.val < 2 ^ 32) :
    Profile.joint_bits p a b ⦃ r => r.val = jointBits p a.val b.val ⦄ := by
  have M : Usize.max = 2 ^ 64 - 1 := by rw [Usize.max, Usize.numBits, UScalarTy.numBits, W]
  unfold Profile.joint_bits jointBits
  rw [formEq_eq, bind_tc_ok]
  split
  · rw [if_pos (by simp_all)]; simp
  · have e : p.form ≠ .Coarse := by simp_all
    have e' : p.form = .Exact := by cases hf : p.form <;> simp_all
    obtain ⟨-, -, h1, -, h3⟩ := h.exact e'
    have all : ∀ x ∈ [1, 2, 4], x = 2 ^ Nat.log 2 x ∧ Nat.log 2 x ≤ 2 := by decide +kernel
    have b1 := all _ h1
    have b3 := all (width p 3) (by simp at h3 ⊢; omega)
    step with mask_at as ⟨i, hi⟩
    replace hi : i.val = width p 1 := hi
    refine spec_bind (zeros_pow W i _ (by omega) (hi.trans b1.1)) fun i1 hi1 => ?_
    simp only [lift, bind_tc_ok]
    step with mask_at as ⟨i2, hi2⟩
    replace hi2 : i2.val = width p 3 := hi2
    refine spec_bind (zeros_pow W i2 _ (by omega) (hi2.trans b3.1)) fun i3 hi3 => ?_
    have c1 := wide_cast W i1
    have c3 := wide_cast W i3
    have : (UScalar.cast .Usize i1).val * a.val ≤ 2 * 2 ^ 32 := Nat.mul_le_mul (by omega) (by omega)
    have : (UScalar.cast .Usize i3).val * b.val ≤ 2 * 2 ^ 32 := Nat.mul_le_mul (by omega) (by omega)
    step as ⟨i4, hi4⟩
    step as ⟨i5, hi5⟩
    step as ⟨r, hr⟩
    rw [if_neg e, hr, hi4, hi5, c1, c3, hi1, hi3]
@[step] theorem centre_spec (h : Row p) : Profile.centre p ⦃ r => IsQ r (lean p) ⦄ := by
  have := h.f_le
  have := h.digits
  have hq : mldsa.ring.Q.val = 8380417 := by simp [mldsa.ring.Q]
  unfold Profile.centre
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  replace hi2 : i2.val = i1.val := by rw [hi2, to_i64 _ (by omega)]
  step as ⟨i3, hi3⟩
  step as ⟨i4, hi4⟩
  have e4 : i4.val = if p.middle.val + 4 < p.cell_bits.val then 1 else 0 := by
    split_ifs with c
    · simp [hi4, show i3 < p.cell_bits by scalar_tac]
    · simp [hi4, show ¬ i3 < p.cell_bits by scalar_tac]
  have b4 : 0 ≤ i4.val ∧ i4.val ≤ 1 := by rw [e4]; split_ifs <;> simp
  step as ⟨x, hx⟩
  step as ⟨i5, hi5⟩
  replace hi5 : i5.val = mldsa.ring.Q.val := by rw [hi5, to_i64 _ (by omega)]
  step as ⟨i6, hi6⟩
  step as ⟨i7, hi7⟩
  step as ⟨i8, hi8⟩
  have e8 : i8.val = (cell p / 2 : ℕ) := by
    rw [hi8, Rust.Scalar.shr_eq, hi6, hi5, hq, hi7, cell, Nat.div_div_eq_div_mul, ← pow_succ]
    push_cast; rfl
  have b8 : cell p / 2 ≤ 8380417 := (Nat.div_le_self ..).trans ((Nat.div_le_self ..).trans (by norm_num))
  have bx : x.val = -1 ∨ x.val = 0 ∨ x.val = 1 := by omega
  have bp : (x.val * i8.val).natAbs ≤ 8380417 := by rcases bx with e | e | e <;> rw [e, e8] <;> omega
  step as ⟨i9, hi9⟩
  refine spec_mono (Refine.Mldsa.reduce_signed_spec i9 (by rw [hi9]; omega)) fun r hr => ?_
  have ee : i9.val = lean p := by rw [hi9, hx, hi2, hi1, hi, e4, e8, lean]
  refine ⟨?_, ?_⟩
  · have := Int.emod_lt_of_pos i9.val (show (0 : ℤ) < (8380417 : ℕ) by norm_num)
    have : (r.val : ℤ) < (8380417 : ℕ) := hr ▸ this
    exact_mod_cast this
  · rw [res, ← ee, ← Int.cast_natCast, hr]
    exact ZMod.intCast_mod _ _

end Refine.NunatakCores.Proof
