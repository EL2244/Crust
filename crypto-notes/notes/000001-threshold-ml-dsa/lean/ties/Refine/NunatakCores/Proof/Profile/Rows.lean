import Refine.NunatakCores.Proof.Profile.Table
/-! # The bytes of a row -/
noncomputable section
namespace Refine.NunatakCores.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust nunatak_cores Refine.SeedEngine Classical
open nunatak_cores.profile (Profile Form Roles)
open Refine.SeedEngine.Proof
variable {p : Profile}

theorem to_u8 (x : Usize) (h : x.val < 256) : (UScalar.cast .U8 x).val = x.val := by
  rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt h
theorem shl_u8 {x y : U8} {k : ℕ} (h : y.val = x.val <<< k % U8.size) (hx : x.val * 2 ^ k < 256) : y.val = x.val * 2 ^ k := by
  rw [h, Nat.shiftLeft_eq]
  exact Nat.mod_eq_of_lt (by simp only [U8.size, U8.numBits, UScalarTy.numBits]; omega)
theorem encodePlain_spec (h : Row p) (z : p.sealed = false) : Profile.encode p ⦃ r => bytes r.val = profileBytes p ⦄ := by
  have := h.f_le; have := h.n_le; have := h.slots_le; have := h.block_eq; have := h.approvers
  unfold Profile.encode
  rw [if_neg (by simp [z])]
  step as ⟨i, hi⟩
  replace hi : i.val = p.stages.val := by rw [hi, to_u8 _ (by omega)]
  step as ⟨i1, hi1⟩
  replace hi1 : i1.val = p.slots.val := by rw [hi1, to_u8 _ (by omega)]
  step as ⟨i2, hi2⟩
  step as ⟨i3, hi3⟩
  replace hi3 := shl_u8 hi3 (by omega)
  step as ⟨last, hlast⟩
  replace hlast : last.val = _ := hlast.trans (Rust.Scalar.or_high (k := 3) (by omega) hi3)
  rw [formEq_eq, bind_tc_ok]
  step as ⟨i4, hi4⟩
  replace hi4 : i4.val = if p.form = .Exact then 0 else 1 := by rw [hi4]; cases p.form <;> simp
  have b4 : i4.val < 2 ^ 1 := by rw [hi4]; split_ifs <;> simp
  step as ⟨i5, hi5⟩
  replace hi5 : i5.val = p.approvers.val := by rw [hi5, to_u8 _ (by omega)]
  step as ⟨i6, hi6⟩
  replace hi6 := shl_u8 hi6 (by omega)
  step as ⟨i7, hi7⟩
  replace hi7 : i7.val = _ := hi7.trans (Rust.Scalar.or_high (k := 1) b4 hi6)
  step as ⟨i8, hi8⟩
  replace hi8 : i8.val = p.f.val := by rw [hi8, to_u8 _ (by omega)]
  step as ⟨i9, hi9⟩
  have v : profile.VERSION.val = 1 := by simp [profile.VERSION]
  replace hi9 := shl_u8 hi9 (by omega)
  step as ⟨i10, hi10⟩
  replace hi10 : i10.val = _ := hi10.trans (Rust.Scalar.or_high (k := 5) (by omega) hi9)
  step as ⟨i11, hi11⟩
  replace hi11 : i11.val = p.n.val := by rw [hi11, to_u8 _ (by omega)]
  rw [profileBytes, if_neg (show ¬ p.sealed = true by simp [z]), Nat.add_zero, ← hi4, show i4.val + 2 * p.approvers.val = i7.val by omega, show p.f.val + 32 = i10.val by omega, ← hi11,
    show p.stages.val + 8 * (p.slots.val - 1) = last.val by omega]
  simp [le_one]
/-- The four bytes of a row, one by one. -/
theorem four_bytes {b : List U8} (h : Row p) (e : profileBytes p = bytes b) : ∃ x y z w, b = [x, y, z, w] ∧
    x.val = (if p.form = .Exact then 0 else 1) + 2 * p.approvers.val + (if p.sealed then 128 else 0) ∧ y.val = p.f.val + 32 ∧ z.val = p.n.val ∧
    w.val = p.stages.val + 8 * (p.slots.val - 1) := by
  have := h.f_le; have := h.n_le; have := h.slots_le; have := h.block_eq; have := h.approvers
  have hl : b.length = 4 := by rw [← bytes_length, ← e, profileBytes_length]
  match b, hl with
  | [x, y, z, w], _ =>
    simp only [profileBytes, le, List.range_one, List.map_cons, List.map_nil, pow_zero, Nat.div_one, List.cons_append, List.nil_append,
      bytes_cons, bytes_nil, List.cons.injEq, and_true, Fin.ext_iff, byte_val, Fin.ofNat] at e
    obtain ⟨a, b, c, d⟩ := e
    refine ⟨x, y, z, w, rfl, ?_, by omega, by omega, by omega⟩
    split_ifs at a ⊢ <;> omega
@[step] theorem encodeRow_spec (h : Row p) : Profile.encode p ⦃ r => bytes r.val = profileBytes p ⦄ := by
  cases s : p.sealed
  · exact encodePlain_spec h s
  have h' := (row_sealed p false).2 h
  have := h.n_le; have := h.approvers
  unfold Profile.encode
  rw [if_pos s]
  refine spec_bind (encodePlain_spec h' rfl) fun a ha => ?_
  obtain ⟨x, y, z, w, e, h1, h2, h3, h4⟩ := four_bytes h' ha.symm
  dsimp only at h1 h2 h3 h4
  step as ⟨x', hx⟩
  step as ⟨y', hy⟩
  step as ⟨z', hz⟩
  step as ⟨w', hw⟩
  step as ⟨i, hi⟩
  simp only [e, List.getElem_cons_zero, List.getElem_cons_succ] at hx hy hz hw
  subst hx hy hz hw
  have b : x'.val < 2 ^ 7 := by split_ifs at h1 <;> simp_all <;> omega
  replace hi : i.val = _ := hi.trans (Rust.Scalar.or_high (k := 7) (v := 1) b rfl)
  rw [profileBytes, if_pos s, ← h2, ← h3, ← h4, show (if p.form = .Exact then 0 else 1) + 2 * p.approvers.val + 128 = i.val by simp at h1; omega]
  simp [le_one]
theorem from_u8 (x : U8) : (UScalar.cast .Usize x).val = x.val := by scalar_tac
theorem profile_plain_spec (W : Words64) (b : Slice U8) (low : ∀ x ∈ b.val[0]?, x.val < 128) : key.profile_of b ⦃ r => match r with
    | .Ok p => Row p ∧ profileBytes p = bytes b.val
    | .Err e => e = (if b.val.length = 4 then .Order else .Malformed) ∧ ¬ ∃ p, Row p ∧ profileBytes p = bytes b.val ⦄ := by
  unfold key.profile_of
  dsimp only
  split
  · have c : b.val.length ≠ 4 := by scalar_tac
    rw [spec_ok]
    exact ⟨by rw [if_neg c], fun ⟨p, _, e⟩ => c (by rw [← bytes_length, ← e, profileBytes_length])⟩
  · have c : b.val.length = 4 := by scalar_tac
    rw [if_pos c]
    step as ⟨x₀, hx₀⟩
    have lt : x₀.val < 128 := low _ (by rw [hx₀]; simp)
    rw [if_neg (by scalar_tac)]
    step as ⟨x, hx⟩
    replace lt : x.val < 128 := by rwa [hx, ← hx₀]
    step as ⟨i2, hi2⟩
    replace hi2 : i2.val = x.val % 2 ^ 1 := hi2.trans (Rust.Scalar.and_low rfl)
    refine spec_bind (Pₘ := fun f : Form => f = if x.val % 2 = 0 then .Exact else .Coarse) ?_ fun form hform => ?_
    · split
      · rw [if_pos (by scalar_tac), spec_ok]
      · rw [if_neg (by scalar_tac), spec_ok]
    step as ⟨y, hy⟩
    step as ⟨i4, hi4⟩
    step as ⟨f, hf⟩
    replace hf : f.val = y.val % 2 ^ 5 := by rw [hf, Rust.Scalar.and_low (k := 5) rfl, hi4, from_u8]
    step as ⟨w, hw⟩
    step as ⟨i6, hi6⟩
    step as ⟨stages, hs⟩
    replace hs : stages.val = w.val % 2 ^ 3 := by rw [hs, Rust.Scalar.and_low (k := 3) rfl, hi6, from_u8]
    step as ⟨w', hw'⟩
    have read : ∀ p, Row p → profileBytes p = bytes b.val → p.form = form ∧ p.f = f ∧ p.stages = stages ∧ p.n.val = (b.val[2]'(by omega)).val ∧
        p.approvers.val = x.val / 2 ∧ (w.val < 8 ↔ p.slots.val = 1) ∧ p.sealed = false := fun p h e => by
      have := h.f_le; have := h.slots_le; have := h.block_eq
      obtain ⟨x', y', z', w', eb, h1, h2, h3, h4⟩ := four_bytes h e
      simp only [eb, List.getElem_cons_zero, List.getElem_cons_succ] at hx hy hw ⊢
      subst hx hy hw
      have z : p.sealed = false := Bool.eq_false_iff.2 fun c => by rw [if_pos c] at h1; omega
      rw [if_neg (show ¬ p.sealed = true by simp [z])] at h1
      refine ⟨?_, UScalar.eq_of_val_eq (by omega), UScalar.eq_of_val_eq (by omega), h3.symm, ?_, by omega, z⟩
      · rw [hform]
        cases hp : p.form <;> simp only [hp, reduceCtorEq, if_true, if_false] at h1
        · rw [if_pos (by omega)]
        · rw [if_neg (by omega)]
      · split_ifs at h1 <;> omega
    refine spec_bind (Pₘ := fun o : Option Profile => ∀ p, Row p → profileBytes p = bytes b.val → o = some { p with approvers := 0#usize }) ?_
      fun o ho => ?_
    · split
      · step as ⟨z, hz⟩
        step as ⟨n, hn⟩
        refine spec_mono (row_spec W ..) fun o ho p h e => ?_
        obtain ⟨h1, h2, h3, h4, -, h6, z⟩ := read p h e
        exact (ho _).2 ⟨((row_zero p).1 h).1, h1, h2, UScalar.eq_of_val_eq (by rw [hn, from_u8, hz]; exact h4), h3, h6.1 (by scalar_tac), rfl, z⟩
      · refine spec_mono (packed_spec W ..) fun o ho p h e => ?_
        obtain ⟨h1, h2, h3, -, -, h6, z⟩ := read p h e
        have := h.slots_le
        have := mt h6.2 (by scalar_tac)
        exact (ho _).2 ⟨((row_zero p).1 h).1, h1, h2, h3, by dsimp only; omega, rfl, z⟩
    cases o with
    | none =>
      simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, core.convert.FromSame.from, spec_ok]
      exact ⟨trivial, fun ⟨p, h, e⟩ => nomatch ho p h e⟩
    | some r =>
      simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
      step as ⟨x', hx'⟩
      step as ⟨i9, hi9⟩
      have w64 : System.Platform.numBits = 64 := W
      step as ⟨a, ha⟩
      replace ha : a.val = x.val / 2 := by rw [ha, hi9, from_u8, hx', ← hx, Nat.shiftRight_eq_div_pow]
      have one : ∀ p, Row p → profileBytes p = bytes b.val → p = { r with approvers := a } := fun p h e => by
        cases Option.some.inj (ho p h e)
        rw [show a = p.approvers from UScalar.eq_of_val_eq (ha.trans (read p h e).2.2.2.2.1.symm)]
      refine spec_bind (approved_by_spec W r a) fun o' ho' => ?_
      split_ifs at ho' with k <;> subst ho'
      · dsimp only
        refine spec_bind (encodeRow_spec k) fun e he => ?_
        refine spec_bind (Array.Insts.CoreCmpPartialEqShared0Slice.eq_spec _ (fun x y => by simp) e b) fun t ht => ?_
        split
        · rw [spec_ok]
          have : e.val = b.val := by simp_all
          exact ⟨k, by rw [← he, this]⟩
        · rw [spec_ok]
          have : e.val ≠ b.val := by simp_all
          exact ⟨rfl, fun ⟨p, h, e'⟩ => this (bytes_injective (by rw [he, ← one p h e', e']))⟩
      · dsimp only
        rw [spec_ok]
        exact ⟨rfl, fun ⟨p, h, e'⟩ => k (one p h e' ▸ h)⟩
@[step] theorem profile_of_spec (W : Words64) (b : Slice U8) : key.profile_of b ⦃ r => match r with
    | .Ok p => Row p ∧ profileBytes p = bytes b.val
    | .Err e => e = (if b.val.length = 4 then .Order else .Malformed) ∧ ¬ ∃ p, Row p ∧ profileBytes p = bytes b.val ⦄ := by
  by_cases low : ∀ x ∈ b.val[0]?, x.val < 128
  · exact profile_plain_spec W b low
  unfold key.profile_of
  dsimp only
  split
  · have c : b.val.length ≠ 4 := by scalar_tac
    rw [spec_ok]
    exact ⟨by rw [if_neg c], fun ⟨p, _, e⟩ => c (by rw [← bytes_length, ← e, profileBytes_length])⟩
  have c : b.val.length = 4 := by scalar_tac
  obtain ⟨x, y, z, w, e⟩ : ∃ x y z w, b.val = [x, y, z, w] := match b.val, c with | [x, y, z, w], _ => ⟨x, y, z, w, rfl⟩
  have ge : 128 ≤ x.val := by simpa [e] using low
  rw [if_pos c]
  step as ⟨x₀, hx₀⟩
  simp only [e, List.getElem_cons_zero] at hx₀
  rw [if_pos (by scalar_tac)]
  step as ⟨x₁, hx₁⟩
  simp only [e, List.getElem_cons_zero] at hx₁
  step as ⟨i, hi⟩
  step as ⟨y', hy⟩
  step as ⟨z', hz⟩
  step as ⟨w', hw⟩
  simp only [e, List.getElem_cons_zero, List.getElem_cons_succ] at hy hz hw
  subst hx₀ hx₁ hy hz hw
  simp only [lift, bind_tc_ok]
  have turn : ∀ p, Row p → (profileBytes { p with sealed := true } = bytes b.val ↔
      profileBytes { p with sealed := false } = bytes [i, y', z', w']) := fun p h => by
    have := h.n_le; have := h.approvers; have := x₁.hBounds
    simp only [e, profileBytes, le, List.range_one, List.map_cons, List.map_nil, pow_zero, Nat.div_one, List.cons_append, List.nil_append,
      bytes_cons, bytes_nil, List.cons.injEq, and_true, Fin.ext_iff, byte_val, Fin.ofNat, if_true, Bool.false_eq_true, if_false]
    refine and_congr_left fun _ => ?_
    split_ifs <;> scalar_tac
  refine spec_bind (profile_plain_spec W _ (by simp; scalar_tac)) fun r hr => ?_
  cases r with
  | Ok p =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Profile.with_seals, bind_tc_ok, spec_ok]
    obtain ⟨x', _, _, _, e', h1, -⟩ := four_bytes hr.1 hr.2
    have z : p.sealed = false := Bool.eq_false_iff.2 fun c => by
      rw [if_pos c] at h1
      have : i = x' := (List.cons.inj e').1
      scalar_tac
    exact ⟨(row_sealed p true).2 hr.1, (turn p hr.1).2 (by rw [← z]; simpa using hr.2)⟩
  | Err a =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, core.convert.FromSame.from, spec_ok]
    refine ⟨by simpa using hr.1, fun ⟨p, h, e'⟩ => hr.2 ⟨_, (row_sealed p false).2 h, ?_⟩⟩
    obtain ⟨x', _, _, _, e'', h1, -⟩ := four_bytes h e'
    have := h.n_le; have := h.approvers
    have z : p.sealed = true := by
      by_contra c
      rw [if_neg c] at h1
      have : x₁ = x' := (List.cons.inj (e.symm.trans e'')).1
      subst this
      split_ifs at h1 <;> omega
    simpa using (turn p h).1 (by rw [← z]; exact e')

end Refine.NunatakCores.Proof
