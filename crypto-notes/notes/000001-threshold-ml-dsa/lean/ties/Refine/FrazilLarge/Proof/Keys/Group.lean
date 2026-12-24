import Refine.FrazilLarge.Statement.Keys
import Refine.FrazilLarge.Proof.Profile.Table
import Refine.Frazil.Proof.Keys.Group
/-! A group from rho and t, its bytes, and a group from its bytes. -/
noncomputable section
namespace Refine.FrazilLarge
open Aeneas Aeneas.Std Aeneas.Std.WP Rust frazil_large Refine.SeedEngine Refine.LargeEngine Classical
open frazil_large.profile (Profile)
open frazil_large.key (Group Share Vectors)
open large_engine.base (Ring Planes)
open large_engine.keys (Keys)
open seed_engine (Abort)
open Common (Bytes)
open Fips204 (Rq ml65 real expandA)
open Refine.Mldsa (vq AllRed IsMatrix Gives used matrixOf read)
open Refine.SeedEngine.Proof Calls
open Refine.Frazil (publicKey)
open Refine.Frazil.Proof.Keys (publicKey_length publicKey_take matrix_eq reds t_length nats_flat pack_length pack_inj unpackQ_some
  unpackQ_pack flat_inj flat_length flattened flattened_mut nats_inj nats_lt full_slice split_length split_lt pack_split grown)
namespace Proof

theorem five {a b c d e a' b' c' d' e' : Bytes} (h : a ++ b ++ c ++ d ++ e = a' ++ b' ++ c' ++ d' ++ e') (ha : a.length = a'.length)
    (hb : b.length = b'.length) (hc : c.length = c'.length) (hd : d.length = d'.length) : a = a' ∧ b = b' ∧ c = c' ∧ d = d' ∧ e = e' := by
  obtain ⟨h, r5⟩ := List.append_inj h (by simp [*])
  obtain ⟨h, r4⟩ := List.append_inj h (by simp [*])
  obtain ⟨h, r3⟩ := List.append_inj h (by simp [*])
  obtain ⟨h, r2⟩ := List.append_inj h ha
  exact ⟨h, r2, r3, r4, r5⟩
theorem rho_length {g : Group} (h : FitGroup g) : (rho g).length = 32 := by simp [rho, h.pk.1]
/-- A group is fixed by its profile, its names, rho and t. -/
theorem group_ext {g g' : Group} (h : FitGroup g) (h' : FitGroup g') (e1 : g.profile = g'.profile) (e3 : g.setup = g'.setup)
    (e4 : g.kid = g'.kid) (e5 : rho g = rho g') (e6 : g.t = g'.t) : g = g' := by
  have pk : bytes g.pk.val = bytes g'.pk.val := by rw [h.pk.2, h'.pk.2, e5, e6]
  have tr : g.tr = g'.tr := Std.Array.ext _ _ (bytes_injective (by rw [h.tr, h'.tr, pk]))
  have a : g.a = g'.a := matrix_eq h.matrix.2 (by have := h'.matrix.2; rwa [hat, ← e5] at this) h.spare h'.spare
  have pk : g.pk = g'.pk := alloc.vec.Vec.ext _ _ (bytes_injective pk)
  cases g; cases g'; simp_all
theorem group_clone_eq (g : Group) : key.Group.Insts.CoreCloneClone.clone g = .ok g := by
  unfold Group.Insts.CoreCloneClone.clone
  obtain ⟨m, e, rfl⟩ := spec_imp_exists (Mldsa.matrix_clone_spec g.a)
  obtain ⟨t, e', ht⟩ := spec_imp_exists (core.array.CloneArray.clone_spec (core.clone.CloneArray 256#usize core.clone.CloneU32) g.t fun x _ => by
    obtain ⟨y, e, rfl⟩ := spec_imp_exists (core.array.CloneArray.clone_spec core.clone.CloneU32 x fun _ _ => rfl)
    exact e)
  simp only [profile.Profile.Insts.CoreCloneClone.clone, array_clone, Rust.vec_clone, e, e', bind_tc_ok, ← ht]
theorem groupBytes_length {g : Group} (h : FitGroup g) : (groupBytes g).length = 4581 := by
  simp only [groupBytes, List.length_append, length_profileBytes, rho_length h, pack_length, t_length, bytes_length, Array.property]
  rfl
theorem group_bytes_spec : key.GROUP_BYTES ⦃ r => r.val = 4581 ⦄ := by
  unfold key.GROUP_BYTES
  have := PROFILE_BYTES_val
  have := @usize_big
  step*
theorem group_bytes_eq : key.GROUP_BYTES = .ok 4581#usize := by
  obtain ⟨r, e, h⟩ := spec_imp_exists group_bytes_spec
  rw [e, show r = 4581#usize from UScalar.eq_of_val_eq h]
theorem group_new_spec (p : Profile) (names : Array Digest 2#usize) (ρ : Array U8 32#usize)
    (t : Array Mldsa.Poly 6#usize) (h : Listed p) (ht : AllRed t.val 6) : Group.new p names ρ t ⦃ r => match r with
    | some g => FitGroup g ∧ g.profile = p ∧ [g.setup, g.kid] = names.val ∧ rho g = bytes ρ.val ∧ g.t = t
    | none => expandA ml65 real used (bytes ρ.val) = none ⦄ := by
  unfold Group.new
  step with Mldsa.try_expand_a_exact as ⟨a, whole, h1, h2, h3⟩
  step with Mldsa.pk_len_spec as ⟨n, hn⟩
  have hn : n.val = 1952 := hn.trans (by decide +kernel)
  step with alloc.vec.from_elem_spec core.clone.CloneU8 0#u8 n rfl as ⟨pk, hpk⟩
  have hpk : pk.val.length = 1952 := by rw [hpk, List.length_replicate, hn]
  simp only [lift, bind_tc_ok, Array.to_slice_mut, alloc.vec.Vec.deref_mut, uncurry_apply_pair]
  step with Mldsa.split_public_spec .MlDsa65 ρ t.to_slice pk.slice (by rw [to_slice_val]; exact ht)
    (by show 1952 ≤ pk.val.length; omega) as ⟨t0, r, r1, r2, r3, r4⟩
  have lr : (bytes ρ.val).length = 32 := by simp
  have w : bytes r.val = publicKey (bytes ρ.val) (vq t.val 6) := by
    have r4 := r4.1
    rw [to_slice_val] at r4
    refine r4.trans ?_
    erw [publicKey_length lr]
    rw [List.take_zero, List.nil_append, List.drop_of_length_le (by rw [bytes_length]; show pk.val.length ≤ _; omega), List.append_nil]
    rfl
  step with Mldsa.tr_spec as ⟨tr, htr⟩
  have er : (bytes r.val).take 32 = bytes ρ.val := by rw [w, publicKey_take lr]
  split
  · step as ⟨n0, h0⟩
    step as ⟨n1, h1'⟩
    have en : [n0, n1] = names.val := by
      have l : names.val.length = 2 := names.property
      refine List.ext_getElem (by simp) fun i a b => ?_
      have : i < 2 := by simpa using a
      interval_cases i <;> simp [h0, h1']
    obtain ⟨A, hA⟩ := Option.isSome_iff_exists.1 (h3 ▸ ‹whole = true›)
    refine ⟨⟨h, ht, ⟨?_, ?_⟩, by simpa using htr, ?_, h2⟩, en, er⟩
    · show r.val.length = _
      rw [← bytes_length, w, publicKey_length lr]
    · show bytes r.val = publicKey ((bytes r.val).take 32) _
      rw [er]; exact w
    · show expandA ml65 real used ((bytes r.val).take 32) = some (matrixOf ml65 real used ((bytes r.val).take 32)) ∧
        IsMatrix a (matrixOf ml65 real used ((bytes r.val).take 32))
      rw [er]
      exact ⟨hA.trans (congrArg some (Mldsa.expandA_total hA)), h1⟩
  · refine (spec_ok _).2 (Option.not_isSome_iff_eq_none.1 ?_)
    rw [h3] at *; assumption
theorem group_encode_spec (W : Words64) (g : Group) (h : FitGroup g) :
    Group.encode g ⦃ r => bytes r.val = groupBytes g ∧ r.val.length = 4581 ⦄ := by
  suffices Group.encode g ⦃ r => bytes r.val = groupBytes g ⦄ from
    spec_mono this fun r e => ⟨e, by rw [← bytes_length, e, groupBytes_length h]⟩
  unfold Group.encode
  have := max64 W
  have := h.pk.1
  step with group_bytes_spec as ⟨n, hn⟩
  step with encode_spec g.profile as ⟨a, ha⟩
  simp only [lift, bind_tc_ok]
  step with extend_spec (alloc.vec.Vec.with_capacity U8 n) a.to_slice (by simp; omega) as ⟨x1, h1⟩
  step with extend_spec x1 g.setup.to_slice (by simp [h1]; omega) as ⟨x3, h3⟩
  step with extend_spec x3 g.kid.to_slice (by simp [h3, h1]; omega) as ⟨x4, h4⟩
  step as ⟨s, hs, hs'⟩
  step with extend_spec x4 s (by simp [h4, h3, h1, hs]; omega) as ⟨x5, h5⟩
  step with flattened g.t.to_slice (by simp; omega) as ⟨v, hv⟩
  rw [to_slice_val] at hv
  have lv : v.val.length = 1536 := by rw [← nats_length, hv, nats_flat, t_length]
  step with put_values_spec W x5 v 23#usize (by simp [h5, h4, h3, h1, hs]; omega) (by omega) (by simp) (fun y hy =>
    (reds.1 h.t y.val (by rw [← nats_flat, ← hv]; exact List.mem_map_of_mem hy)).trans (by decide)) as ⟨r, hr⟩
  rw [hr, h5, h4, h3, h1, hs, hv, nats_flat, groupBytes, ← ha, rho]
  simp [bytes_take]
theorem group_inj {g g' : Group} (h : FitGroup g) (h' : FitGroup g') (e : groupBytes g = groupBytes g') : g = g' := by
  obtain ⟨e1, e3, e4, e5, e6⟩ := five e (by simp) (by simp) (by simp) (by rw [rho_length h, rho_length h'])
  have lt {t : Array Mldsa.Poly 6#usize} (h : AllRed t.val 6) : ∀ y ∈ t.val.flatMap (nats ·.val), y < 2 ^ 23 :=
    fun y hy => (reds.1 h y hy).trans (by decide)
  refine group_ext h h' (profile_inj h.row h'.row e1) (Std.Array.ext _ _ (bytes_injective e3))
    (Std.Array.ext _ _ (bytes_injective e4)) e5 (Std.Array.ext _ _ ?_)
  exact flat_inj (good := fun _ => True) (n := 256) (fun x _ => by rw [nats_length]; exact x.property)
    (fun x y _ _ e => Std.Array.ext _ _ (nats_inj e)) (fun _ _ => trivial) (fun _ _ => trivial) (by simp)
    (pack_inj (lt h.t) (lt h'.t) (by rw [t_length, t_length]) e6)
theorem cut4 (l : List U8) : bytes l = bytes (l.take 5) ++ bytes ((l.drop 5).take 128) ++ bytes ((l.drop 5).slice 128 160) ++
    bytes ((l.drop 5).drop 160) := by
  simp only [← bytes_append, List.slice]
  rw [List.append_assoc, List.append_assoc, ← List.append_assoc (List.take 128 _), ← List.take_add, List.take_append_drop, List.take_append_drop]
theorem group_decode_spec (W : Words64) (b : Slice U8) : Group.decode b ⦃ r => match r with
    | .Ok g => FitGroup g ∧ groupBytes g = bytes b.val
    | .Err e => (¬ ∃ g, FitGroup g ∧ groupBytes g = bytes b.val) ∧
        e = if b.val.length = 4581 ∧ ¬ ∃ p, Listed p ∧ profileBytes p = (bytes b.val).take 5 then .Order else .Malformed ⦄ := by
  have : Fact Words64 := ⟨W⟩
  unfold Group.decode
  have := max64 W
  have five := PROFILE_BYTES_val
  step with group_bytes_spec as ⟨n, hn⟩
  split
  · have : b.val.length ≠ 4581 := by scalar_tac
    refine (spec_ok _).2 ⟨fun ⟨g, hg, e⟩ => this ?_, by rw [if_neg (by omega)]⟩
    rw [← bytes_length, ← e, groupBytes_length hg]
  have hl : b.val.length = 4581 := by scalar_tac
  have parts {g : Group} (hg : FitGroup g) (e : groupBytes g = bytes b.val) : profileBytes g.profile = bytes (b.val.take 5) ∧
      rho g = bytes ((b.val.drop 5).slice 128 160) ∧ pack 23 (g.t.val.flatMap (nats ·.val)) = bytes ((b.val.drop 5).drop 160) := by
    rw [cut4 b.val, groupBytes] at e
    obtain ⟨e, r3⟩ := List.append_inj e (by simp [rho_length hg, List.slice, hl])
    obtain ⟨e, r2⟩ := List.append_inj e (by simp [hl])
    rw [List.append_assoc] at e
    exact ⟨(List.append_inj e (by simp [hl])).1, r2, r3⟩
  step as ⟨s, hs, hs'⟩
  have hs : s.val = b.val.take 5 := by simpa [five] using hs
  step with decode_spec s as ⟨o, ho⟩
  cases o with
  | none =>
    have no : ¬ ∃ p, Listed p ∧ profileBytes p = (bytes b.val).take 5 := by rwa [hs, bytes_take] at ho
    exact (spec_ok _).2 ⟨fun ⟨g, hg, e⟩ => no ⟨_, hg.row, by rw [(parts hg e).1, bytes_take]⟩, by rw [if_pos ⟨hl, no⟩]⟩
  | some p =>
    obtain ⟨row, hp⟩ := ho
    have yes : ¬ (b.val.length = 4581 ∧ ¬ ∃ p, Listed p ∧ profileBytes p = (bytes b.val).take 5) :=
      fun c => c.2 ⟨p, row, by rw [hp, hs, bytes_take]⟩
    simp only [lift, bind_tc_ok, Array.to_slice_mut, uncurry_apply_pair]
    step as ⟨b1, hb1, hb1'⟩
    rw [five] at hb1
    have l1 : b1.val.length = 4576 := by simp [hb1, hl]
    step with flattened_mut (Array.repeat 2#usize (Array.repeat 64#usize 0#u8)).to_slice (by simp; omega) as ⟨s2, back, l2, hback⟩
    step as ⟨s3, h3, h3'⟩
    step with core.slice.Slice.copy_from_slice.step_spec _ s2 s3 (by simp [Slice.length, l2, h3, l1]) as ⟨s4, h4⟩
    step as ⟨s6, h6, h6'⟩
    step as ⟨s7, h7⟩
    step with flattened_mut (Array.repeat 6#usize (Array.repeat 256#usize 0#u32)).to_slice (by simp; omega) as ⟨s9, back1, l9, hback1⟩
    step as ⟨s10, h10, h10'⟩
    step with take_residues_spec W s10 1536#usize (by simp) as ⟨r1, hr1⟩
    rcases Take.cases hr1 with ⟨rfl, no⟩ | ⟨v, l, rfl, some', hv⟩
    · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, Take.passed_on, spec_ok]
      refine ⟨fun ⟨g, hg, e⟩ => ?_, by rw [if_neg yes]⟩
      have := unpackQ_pack (reds.1 hg.t)
      rw [t_length, (parts hg e).2.2, ← hb1, ← h10] at this
      exact absurd (this.symm.trans no) (by simp)
    · obtain ⟨ll, lq, lp⟩ := unpackQ_some some'
      have hv : nats v.val = l := hv
      have lv : v.val.length = 1536 := by rw [← nats_length, hv]; simpa using ll
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
      step with core.slice.Slice.copy_from_slice.step_spec _ s9 v.deref (by simp [Slice.length, l9, lv]) as ⟨s12, h12⟩
      obtain ⟨k1, k2⟩ := hback s4 (by simp [h4, h3, l1])
      obtain ⟨t1, t2⟩ := hback1 s12 (by simp [h12, lv])
      generalize hN : (Array.repeat 2#usize (Array.repeat 64#usize 0#u8)).from_slice (back s4) = names
      have eN : names.val = (back s4).val := by rw [← hN, Array.from_slice_val _ _ (by simpa using k1)]
      generalize hT : (Array.repeat 6#usize (Array.repeat 256#usize 0#u32)).from_slice (back1 s12) = t
      have eT : t.val.flatMap (nats ·.val) = l := by
        rw [← nats_flat, ← hT, Array.from_slice_val _ _ (by simpa using t1), t2, h12, deref_val, hv]
      have er : ((Array.repeat 32#usize 0#u8).from_slice s7).val = (b.val.drop 5).slice 128 160 := by
        rw [h7, Array.from_slice_val _ _ (by simpa using h6'), h6, hb1]
      step as ⟨a2, e2⟩
      step as ⟨a3, e3⟩
      have en : [a2, a3] = names.val := by
        have l : names.val.length = 2 := names.property
        refine List.ext_getElem (by simp) fun i a b => ?_
        have : i < 2 := by simpa using a
        interval_cases i <;> simp [e2, e3]
      step with group_new_spec p _ _ t row (reds.2 (eT ▸ lq)) as ⟨o, ho⟩
      cases o with
      | none =>
        refine (spec_ok _).2 ⟨fun ⟨g, hg, e⟩ => ?_, by rw [if_neg yes]⟩
        have := hg.matrix.1
        rw [(parts hg e).2.1, ← er, ho] at this
        cases this
      | some g =>
        obtain ⟨hg, e1, e2, e4, e5⟩ := ho
        refine (spec_ok _).2 ⟨hg, ?_⟩
        have e3 : g.setup.val ++ g.kid.val = (b.val.drop 5).take 128 := by
          have : [g.setup, g.kid].flatMap (·.val) = s4.val := by rw [e2, ← k2, ← eN, ← en]; rfl
          simpa [h4, h3, hb1] using this
        rw [cut4 b.val, groupBytes, e1, e4, e5, hp, hs, er, eT, lp, h10, hb1, ← e3]
        simp

end Proof
end Refine.FrazilLarge
