import Refine.RimeWider.Proof.Rows.Tame
/-! # What a row gives -/
noncomputable section
namespace Refine.RimeWider.Rows
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar rime_wider
open Common hiding fixed part
open Fips204 (part)
open AllLive.Tie (Stream first blocks unpackAt word fqs IsMat IsPick chal Picked hat polys)
open AllLive (coef shift wt Filter)
open Refine.Mldsa (read_spec Poly SignedPoly Under Red AllUnder AllRed Written IsMatrix IsPublicOn)
open Refine.Gauss (IsShape flat)

theorem clone_pairs (a : Array (U64 × U64) 2#usize) :
    core.array.CloneArray.clone (BuiltinClone (U64 × U64)) a ⦃ b => b = a ⦄ :=
  spec_mono (core.array.CloneArray.clone_spec _ a fun _ _ => rfl) fun _ h => h.symm
theorem clone_size (s : params.Size) : params.Size.Insts.CoreCloneClone.clone s = ok s := by
  obtain ⟨b, e, rfl⟩ := spec_imp_exists (clone_pairs s.noise)
  simp [params.Size.Insts.CoreCloneClone.clone, e, lift]
theorem clone_vec {T : Type} (inst : core.clone.Clone T) (v : alloc.vec.Vec T) (h : ∀ x, inst.clone x = ok x) :
    alloc.vec.CloneVec.clone inst v = ok v := by
  obtain ⟨s, e, rfl⟩ := spec_imp_exists (Slice.clone_spec (clone := inst.clone) (s := v.slice) fun x _ => h x)
  simp [alloc.vec.CloneVec.clone, e]
theorem clone_estimates (e : params.Estimates) : params.Estimates.Insts.CoreCloneClone.clone e = ok e := by
  cases e with
  | Every s β =>
    obtain ⟨b, e, rfl⟩ := spec_imp_exists (core.array.CloneArray.clone_spec core.clone.CloneI64 β fun _ _ => rfl)
    simp [params.Estimates.Insts.CoreCloneClone.clone, e, lift]
  | Family l f => simp [params.Estimates.Insts.CoreCloneClone.clone, clone_vec params.Size.Insts.CoreCloneClone l clone_size, lift]
theorem clone_test (t : params.Test) : params.Test.Insts.CoreCloneClone.clone t = ok t := by
  cases t with
  | Matched b d m tab => simp [params.Test.Insts.CoreCloneClone.clone, clone_vec core.clone.CloneU64 tab fun _ => rfl, lift]
  | Own => simp [params.Test.Insts.CoreCloneClone.clone, lift]
  | None => rfl
theorem clone_row (x : params.Row) : params.Row.Insts.CoreCloneClone.clone x = ok x := by
  obtain ⟨a, e, ea⟩ := spec_imp_exists (clone_pairs x.piece)
  obtain ⟨b, e', eb⟩ := spec_imp_exists (clone_pairs x.noise)
  simp [params.Row.Insts.CoreCloneClone.clone, e, e', ea, eb, clone_estimates, clone_test, lift]
theorem lcm_table (m : U16) (h : m.val ≤ 9) : params.lcm m ⦃ n => n.val = (((List.range' 1 m.val).foldl Nat.lcm 1 : ℕ) : ℤ) ⦄ := by
  unfold params.lcm
  simp only [lift, bind_tc_ok]
  refine spec_mono (read_spec _ _ (by simp; omega)) fun n hn => ?_
  rw [hn, core.convert.num.FromUsizeU16.from_val_eq]
  generalize m.val = k at h
  interval_cases k <;> rfl
/-- A read in a list of one member. -/
theorem one_index {T : Type} (l : alloc.vec.Vec T) {y : T} (el : l.val = [y]) (i : Usize) (hi : i.val < l.deref.val.length) :
    l.deref.index_usize i ⦃ s => s = y ⦄ := by
  have e1 : l.deref.val = [y] := by simpa [alloc.vec.Vec.deref] using el
  step as ⟨s, hs⟩
  exact List.mem_singleton.1 (e1 ▸ hs ▸ List.getElem_mem _)
/-- The form of a row and the kind of its test go together. -/
theorem form_test {ρ : Row} (h : ρ ∈ rows) :
    (ρ.form = 1 ∧ ∃ b d m tab, ρ.test = .matched b d m tab) ∨ ρ.form = 2 ∧ ∃ z nom tilt off nb, ρ.test = .own z nom tilt off nb := by
  obtain ⟨ρ, h9, z₀, rfl⟩ := rows_cases h
  simp only [nine, List.mem_cons, List.not_mem_nil, or_false] at h9
  rcases h9 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases z₀ <;>
    first | exact .inl ⟨rfl, _, _, _, _, rfl⟩ | exact .inr ⟨rfl, _, _, _, _, _, rfl⟩

section
variable {x : params.Row} {ρ : Row} (h : IsRow x ρ)
include h
theorem _root_.Refine.RimeWider.g_spec : params.Row.g x ⦃ n => n.val = ρ.g ⦄ := by
  obtain ⟨-, et, en, -⟩ := h.sizes
  have := (tame h.listed).sizes
  unfold params.Row.g Row.g
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  omega
theorem least_spec : (do let i ← params.Row.g x; core.cmp.Ord.min.trait_default core.cmp.OrdU16 i x.t : Result U16)
    ⦃ n => n.val = min ρ.g ρ.T ⦄ := by
  refine spec_bind (g_spec h) fun a ha => spec_mono (core.cmp.Ord.min.trait_default_U16.spec a x.t) fun n hn => ?_
  rw [hn, ← ha, ← h.sizes.2.1]; simp
theorem _root_.Refine.RimeWider.lcm_spec : params.Row.lcm x ⦃ n => n.val = (ρ.L : ℤ) ⦄ := by
  have := (tame h.listed).sizes
  have e : params.Row.lcm x = (do let i ← params.Row.g x; core.cmp.Ord.min.trait_default core.cmp.OrdU16 i x.t) >>= params.lcm := by
    simp [params.Row.lcm]
  rw [e]
  exact spec_bind (least_spec h) fun m hm => spec_mono (lcm_table m (by omega)) fun n hn => by rw [hn, hm, Row.L]
theorem _root_.Refine.RimeWider.kinds_spec : share.kinds x ⦃ n => n.val = min ρ.g ρ.T ⦄ := by
  have e : share.kinds x = (do let i ← params.Row.g x; core.cmp.Ord.min.trait_default core.cmp.OrdU16 i x.t) >>=
      fun m => ok (core.convert.num.FromUsizeU16.from m) := by simp [share.kinds]
  rw [e]
  exact spec_bind (least_spec h) fun m hm => (spec_ok _).2 (by simpa using hm)
theorem _root_.Refine.RimeWider.scale_spec : share.scale x ⦃ n => n.val = (ρ.D : ℤ) ⦄ := by
  have t := tame h.listed
  have eg := h.sizes.2.2.2.2.2
  have hg : ρ.grid ≤ 10 := by rcases t.grid with c | c <;> omega
  unfold share.scale
  refine spec_bind (lcm_spec h) fun a ha => ?_
  have ⟨l1, l2, _⟩ := t.L
  refine spec_mono (I64.ShiftLeft_spec a x.grid (by omega)) fun b hb => ?_
  have p : 2 ^ ρ.grid ≤ 2 ^ 10 := Nat.pow_le_pow_right (by omega) hg
  have p' : 2 ^ ρ.grid * ρ.L ≤ 2 ^ 10 * 2520 := Nat.mul_le_mul p l2
  have e : a.val <<< x.grid.val = (ρ.D : ℤ) := by rw [Int.shiftLeft_eq, ha, eg, Row.D]; push_cast; ring
  rw [hb.1, e, Row.D]
  exact Int.bmod_eq_of_le (by simp only [I64.size, I64.numBits, IScalarTy.I64_numBits_eq]; omega) (by simp only [I64.size, I64.numBits, IScalarTy.I64_numBits_eq]; omega)
theorem _root_.Refine.RimeWider.parties_spec : params.Row.parties x ⦃ n => n.val = ρ.N ⦄ := by
  simp [params.Row.parties, core.convert.IntoFrom.into, h.sizes.2.2.1]
theorem _root_.Refine.RimeWider.padded_len_spec : params.Row.padded_len x ⦃ n => n.val = 192 * ρ.bits ⦄ := by
  have t := (tame h.listed).session
  have eb := h.session.2.1
  unfold params.Row.padded_len
  rw [K_val]
  step*
theorem _root_.Refine.RimeWider.fraction_len_spec : params.Row.fraction_len x ⦃ n => n.val = 352 * ρ.grid ⦄ := by
  have t := tame h.listed
  have eg := h.sizes.2.2.2.2.2
  have hg : ρ.grid ≤ 10 := by rcases t.grid with c | c <;> omega
  unfold params.Row.fraction_len
  rw [K_val, L_val]
  step*
theorem _root_.Refine.RimeWider.name_spec : params.Row.name x ⦃ a => bytes a.val = ρ.title ⦄ := by
  obtain ⟨ef, et, en, -, ey, -⟩ := h.sizes
  have ht := h.test
  have b (y : U16) : byte (UScalar.cast .U8 y) = .ofNat 256 y.val := Fin.ext (by rw [byte_val, UScalar.cast_val_eq]; rfl)
  have b0 : byte x.form = .ofNat 256 x.form.val := Fin.ext (Nat.mod_eq_of_lt (byte x.form).isLt).symm
  have b3 : byte (core.convert.num.FromU8Bool.from (x.family != 0#usize)) = .ofNat 256 (if ρ.family = 0 then 0 else 1) := by
    rw [← ey]
    by_cases c : x.family = 0#usize
    · rw [c]; rfl
    · rw [if_neg (show ¬ x.family.val = 0 from fun k => c (UScalar.eq_of_val_eq k)), bne_iff_ne.2 c]; rfl
  have one (n : ℕ) : le 1 n = [.ofNat 256 n] := by simp [le]
  unfold params.Row.name Row.title
  rw [← ef, ← et, ← en]
  simp only [List.flatMap_cons, List.flatMap_nil, one, ← b, ← b0, ← b3]
  generalize x.test = u at ht
  generalize ρ.test = v at ht
  cases u <;> cases v <;> first | exact ht.elim | (simp only [lift, bind_tc_ok]; exact (spec_ok _).2 rfl)
theorem _root_.Refine.RimeWider.noise_of_spec (members : U16) : params.Estimates.noise_of x.estimates members ⦃ o => ∀ v ∈ o, variances v = ρ.noise ⦄ := by
  have he := h.estimates
  unfold params.Estimates.noise_of
  generalize x.estimates = u at he
  generalize ρ.estimates = v at he
  cases u <;> cases v <;> try exact he.elim
  · simp
  next l f count =>
  obtain ⟨-, y, el, -, -, ey⟩ := he
  unfold params.noise_in params.noise_in_loop
  refine index_loop _ (fun _ o => ∀ v ∈ o, variances v = ρ.noise) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' o hi e ho
    have hi : i.val < l.deref.val.length := by simpa using hi
    have es : l.deref.index_usize i ⦃ s => s = y ⦄ := one_index l el i hi
    unfold params.noise_in_loop.body
    simp only [e, bind_tc_ok]
    split
    · refine spec_bind es fun s hs => ?_
      split
      · refine spec_bind es fun s' hs' => (spec_ok _).2 ⟨_, rfl, fun v hv => ?_⟩
        rw [← Option.some.inj hv, hs', ey]
      · exact (spec_ok _).2 ⟨_, rfl, ho⟩
    · exact (spec_ok _).2 ⟨_, rfl, ho⟩
  · intro it it' o e ho
    unfold params.noise_in_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, ho⟩
set_option linter.unusedSectionVars false in
theorem _root_.Refine.RimeWider.clone_spec : params.Row.Insts.CoreCloneClone.clone x ⦃ y => y = x ⦄ := by rw [clone_row]; exact (spec_ok _).2 rfl
theorem _root_.Refine.RimeWider.cover_spec : params.Row.cover x ⦃ c => c = if ρ.tag = 1 then .Theorem else .Groups ⦄ := by
  have ef := h.sizes.1
  have ht := h.test
  unfold params.Row.cover
  rw [if_pos h.session.2.2.2.2]
  have tag := show ρ.tag = ρ.form + if ρ.bound then 128 else 0 from rfl
  rcases hb : ρ.bound
  swap
  · have : x.form = 129#u8 ∨ x.form = 130#u8 := (form_test h.listed).imp
      (fun e => UScalar.eq_of_val_eq (by rw [ef, tag, e.1, hb]; rfl)) fun e => UScalar.eq_of_val_eq (by rw [ef, tag, e.1, hb]; rfl)
    rw [if_neg (by rw [tag, hb]; simp)]
    rcases this with e | e <;> rw [e] <;> exact (spec_ok _).2 rfl
  rw [hb] at tag
  replace tag : ρ.tag = ρ.form := tag
  rw [tag] at ef ⊢
  rcases form_test h.listed with ⟨e, b, d, m, tab, et⟩ | ⟨e, z, nom, tilt, off, nb, et⟩
  · have : x.form = 1#u8 := UScalar.eq_of_val_eq (by rw [ef, e]; rfl)
    rw [this, if_pos e]
    rw [et] at ht
    generalize x.test = u at ht
    cases u <;> first | exact ht.elim | exact (spec_ok _).2 rfl
  · have : x.form = 2#u8 := UScalar.eq_of_val_eq (by rw [ef, e]; rfl)
    rw [this, if_neg (by omega)]
    exact (spec_ok _).2 rfl
end
end Refine.RimeWider.Rows
