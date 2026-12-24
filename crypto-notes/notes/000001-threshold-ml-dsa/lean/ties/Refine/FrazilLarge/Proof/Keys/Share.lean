import Refine.FrazilLarge.Proof.Keys.Vectors
import Refine.LargeEngine.Proof.Keys
import Refine.LargeEngine.Proof.Setup.Start
/-! New shares, their stored form and the test of keys. -/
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
open Refine.LargeEngine.Calls

theorem vector_bytes_spec : key.VECTOR_BYTES ⦃ r => r.val = 59744 ⦄ := by
  unfold key.VECTOR_BYTES
  have := BOTH_val
  have := GAMMA_val
  have := @usize_big
  step*
theorem storedOf_le (p : Profile) : storedOf p ≤ 2816 := by unfold storedOf; split <;> omega
theorem stored_length {sh : Share} (h : FitShare sh) : (storedShare sh).length = 4678 + (17 * storedOf sh.group.profile + 11872) := by
  simp [storedShare, groupBytes_length h.group, vectorBytes_length h.vectors]; omega
/-- The n bytes from place a on. -/
def part (b : Slice U8) (a n : ℕ) : Bytes := ((bytes b.val).drop a).take n
theorem part_length {b : Slice U8} {a n : ℕ} (h : a + n ≤ b.val.length) : (part b a n).length = n := by simp [part]; omega
theorem part_add (b : Slice U8) (a m n : ℕ) : part b a (m + n) = part b a m ++ part b (a + m) n := by
  rw [part, List.take_add, List.drop_drop]; rfl
theorem cut5 (b : Slice U8) : bytes b.val = part b 0 4581 ++ part b 4581 1 ++ part b 4582 32 ++ part b 4614 64 ++ (bytes b.val).drop 4678 := by
  rw [← part_add, ← part_add b 0 4582 32, ← part_add b 0 4614 64, part, List.drop_zero, List.take_append_drop]
theorem share_inj {sh sh' : Share} (h : FitShare sh) (h' : FitShare sh') (e : storedShare sh = storedShare sh') : sh = sh' := by
  obtain ⟨e1, e2, e3, e4, e5⟩ := five e (by rw [groupBytes_length h.group, groupBytes_length h'.group]) (by simp) (by simp) (by simp)
  have g := group_inj h.group h'.group e1
  have := h.group.row.sizes
  have := h'.group.row.sizes
  have me : sh.me = sh'.me := UScalar.eq_of_val_eq (le_inj (by have := h.me; omega) (by have := h'.me; omega) e2)
  have := vectors_inj h.vectors (g ▸ h'.vectors) e5
  have := Std.Array.ext _ _ (bytes_injective e3)
  have := Std.Array.ext _ _ (bytes_injective e4)
  cases sh; cases sh'; simp_all

variable [W : Fact Words64]
theorem fits_spec (p : Profile) (k : Keys) : Profile.fits p k ⦃ r => (r = true ↔ Serves k p) ⦄ := by
  unfold Profile.fits Serves
  step as ⟨t, ht⟩
  step as ⟨b, hb⟩
  split
  · step as ⟨c, hc⟩
    rw [← ht, ← hb, ← hc]
    cases c <;> cases p.groups <;> simp [*]
  · rw [spec_ok, ← ht, ← hb]; simp [*]
theorem bound_spec (sh : Share) (k : Keys) (h : FitGroup sh.group) (hv : FitVectors sh.group.profile sh.vectors) (hk : LargeEngine.Fit k) :
    Share.bound sh k ⦃ r => bytes r.val.val = keysDigest sh k ⦄ := by
  unfold Share.bound
  have := usize_big
  step with vector_bytes_spec as ⟨n, hn⟩
  step as ⟨m, hm⟩
  simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref,
    zeroize.Zeroizing.new, lift, bind_tc_ok, uncurry_apply_pair, full_slice]
  step with put_spec _ sh.vectors (alloc.vec.Vec.with_capacity U8 m) hv (by simp) as ⟨x, hx⟩
  step with group_encode_spec W.out _ h as ⟨v, hg, _⟩
  simp only [with_capacity_val, bytes_nil, List.nil_append] at hx
  step with Keys.encode_spec k hk as ⟨z, hz⟩
  step with digest_spec "frazil-large/keys" _ ⟨by decide +kernel, by decide +kernel⟩ as ⟨a, ha⟩
  rw [ha, keysDigest, ← hz, ← hg, ← hx, ← cast8]
  simp [joined, parts, Array.make]
theorem keys_digest_spec (k : Keys) (hk : LargeEngine.Fit k) : key.keys_digest k ⦃ r => bytes r.val.val = keptOf k ⦄ := by
  unfold key.keys_digest
  step with Keys.encode_spec k hk as ⟨a, ha⟩
  simp only [lift, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, zeroize.Zeroizing.new]
  refine spec_bind (digest_spec _ _ (by constructor <;> decide +kernel)) fun r hr => spec_bind (to_vec_spec _) fun v hv => (spec_ok _).2 ?_
  rw [hv, to_slice_val, hr, keptOf, ← ha]
  simp [joined, Rust.parts]
theorem listed_spec (k : Keys) (kems : Slice (alloc.vec.Vec U8)) (hk : LargeEngine.Fit k) :
    key.listed k kems ⦃ r => (r = true ↔ Recorded k (owned kems.val)) ⦄ := by
  have n := hk.terms.small
  unfold key.listed Recorded
  simp only [Keys.impl.terms, Keys.impl.holders, bind_tc_ok, LargeEngine.Proof.Setup.owned_length]
  split
  · exact (spec_ok _).2 (by simp only [Bool.false_eq_true, false_iff]; intro c; scalar_tac)
  have l : kems.val.length = k.terms.n.val := by scalar_tac
  refine spec_bind (LargeEngine.Proof.Setup.holders_spec kems (by omega)) fun o ho => ?_
  rw [← ho]
  cases o with
  | none => simp
  | some d =>
    simp only [array_eq, l, spec_ok, decide_eq_true_eq, true_and, Option.map_some, Option.some.injEq]
    exact ⟨fun e => e ▸ rfl, fun e => Std.Array.ext _ _ (bytes_injective e.symm)⟩
theorem share_new_spec (g : Group) (k : Keys) (v : Vectors) (fresh : Array U8 32#usize) (h : FitGroup g) (hk : LargeEngine.Fit k)
    (hv : FitVectors g.profile v) : Share.new g k v fresh ⦃ IsNew g k v (bytes fresh.val) ⦄ := by
  unfold Share.new
  have := usize_big
  step as ⟨me, hme⟩
  subst hme
  step with vector_bytes_spec as ⟨n, hn⟩
  step as ⟨m, hm⟩
  simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref,
    zeroize.Zeroizing.new, lift, bind_tc_ok, uncurry_apply_pair]
  step with put_spec _ v (alloc.vec.Vec.with_capacity U8 m) hv (by simp) as ⟨x, hx⟩
  step with keys_digest_spec k hk as ⟨z, hz⟩
  step with oracle_spec "frazil-large/own" _ ⟨by decide +kernel, by decide +kernel⟩ as ⟨s, hg⟩
  have e {T : Type} {N : Usize} (a : Array T N) : core.array.Array.index_mut (core.ops.index.IndexMutSlice
    (core.slice.index.SliceIndexRangeFullSlice T)) a () = .ok (a.to_slice, a.from_slice) := by
    simp [core.array.Array.index_mut, core.ops.index.IndexMutSlice, core.slice.index.Slice.index_mut, core.slice.index.SliceIndexRangeFullSlice,
      Array.to_slice_mut]
  rw [e]
  simp only [bind_tc_ok, uncurry_apply_pair]
  step with squeeze_array s _ hg as ⟨s', y, hy, _⟩
  step with bound_spec ⟨g, k.me, _, v, _⟩ k h hv hk as ⟨d, hd⟩
  refine ⟨rfl, rfl, rfl, hd, ?_⟩
  simp only [with_capacity_val, bytes_nil, List.nil_append] at hx
  rw [hy, ← cast8, ← hx, ← hz]
  simp [joined, parts, Array.make]
omit W in
theorem stored_bytes_spec (sh : Share) (h : FitShare sh) : Share.stored_bytes sh ⦃ r => r.val = (storedShare sh).length ⦄ := by
  unfold Share.stored_bytes
  have := usize_big
  have := BOTH_val
  have := storedOf_le sh.group.profile
  have : sh.vectors.ring.count.val = storedOf sh.group.profile := h.vectors.ring.1.count
  step with group_bytes_spec as ⟨a, ha⟩
  step as ⟨b, hb⟩
  step with vector_bytes_spec as ⟨c, hc⟩
  step as ⟨d, hd⟩
  step as ⟨e, he⟩
  step as ⟨f, hf⟩
  step as ⟨r, hr⟩
  rw [stored_length h]; omega
theorem share_encode_spec (sh : Share) (h : FitShare sh) : Share.encode sh ⦃ r => bytes r.val.val = storedShare sh ⦄ := by
  unfold Share.encode
  have := usize_big
  have := storedOf_le sh.group.profile
  step with stored_bytes_spec sh h as ⟨n, hn⟩
  rw [stored_length h] at hn
  step as ⟨m, hm⟩
  simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, zeroize.Zeroizing.new, lift, bind_tc_ok, uncurry_apply_pair, full_slice]
  step with group_encode_spec W.out _ h.group as ⟨g, hg, lg⟩
  step with extend_spec (alloc.vec.Vec.with_capacity U8 m) g.deref (by simp) as ⟨x1, h1⟩
  rw [with_capacity_val, List.nil_append, deref_val] at h1
  step with alloc.vec.Vec.push_spec x1 _ (by rw [h1]; omega) as ⟨x2, h2⟩
  step with extend_spec x2 sh.own.to_slice (by simp [h2, h1]; omega) as ⟨x3, h3⟩
  step with extend_spec x3 sh.keys.to_slice (by simp [h3, h2, h1]; omega) as ⟨x4, h4⟩
  have l4 : x4.val.length = 4678 := by simp [h4, h3, h2, h1, lg]
  step with put_spec _ sh.vectors x4 h.vectors (by omega) as ⟨x5, h5⟩
  rw [h5, h4, h3, h2, h1, storedShare, ← cast8, ← hg]
  simp
theorem share_fits_spec (sh : Share) (k : Keys) (h : FitShare sh) (hk : LargeEngine.Fit k) :
    Share.fits sh k ⦃ r => (r = true ↔ MadeOn sh k) ⦄ := by
  unfold Share.fits MadeOn
  step with fits_spec as ⟨b, hb⟩
  simp only [Keys.impl.name, Keys.impl.me, bind_tc_ok, array_eq, ← hb]
  by_cases c1 : b = true <;> by_cases c3 : k.«name» = sh.group.setup <;> by_cases c4 : k.me = sh.me <;>
    simp only [c1, c3, c4, decide_true, decide_false, bind_tc_ok, if_true, if_false, spec_ok, Bool.false_eq_true, false_and, and_false, true_and,
      full_slice, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref]
  step with bound_spec sh k h.group h.vectors hk as ⟨d, hd⟩
  refine spec_mono (same_spec _ _) fun r hr => ?_
  rw [hr, to_slice_val, to_slice_val, ← hd]
  exact ⟨fun e => by rw [e], fun e => bytes_injective e⟩
set_option maxHeartbeats 400000 in
theorem share_decode_spec (b : Slice U8) : Share.decode b ⦃ r => match r with
    | .Ok sh => FitShare sh ∧ storedShare sh = bytes b.val
    | .Err e => (¬ ∃ sh, FitShare sh ∧ storedShare sh = bytes b.val) ∧
        e = if 4678 ≤ b.val.length ∧ ¬ ∃ p, Listed p ∧ profileBytes p = (bytes b.val).take 5 then .Order else .Malformed ⦄ := by
  unfold Share.decode
  have := usize_big
  simp only [group_bytes_eq, bind_tc_ok]
  step as ⟨n1, hn1⟩
  split
  · have : b.val.length < 4678 := by scalar_tac
    refine (spec_ok _).2 ⟨fun ⟨sh, hs, e⟩ => ?_, by rw [if_neg (by omega)]⟩
    have := congrArg List.length e
    rw [stored_length hs, bytes_length] at this; omega
  have hl : 4678 ≤ b.val.length := by scalar_tac
  have parts {sh : Share} (hs : FitShare sh) (e : storedShare sh = bytes b.val) := five (e.trans (cut5 b))
    (by rw [groupBytes_length hs.group, part_length (by omega)]) (by rw [part_length (by omega)]; simp)
    (by rw [part_length (by omega)]; simp) (by rw [part_length (by omega)]; simp)
  step as ⟨s, hs, hs'⟩
  have es : bytes s.val = part b 0 4581 := by simp [hs, part, bytes_take]
  have ls : s.val.length = 4581 := by rw [← bytes_length, es, part_length (by omega)]
  have e5 : (bytes s.val).take 5 = (bytes b.val).take 5 := by rw [es, part, List.drop_zero, List.take_take]; rfl
  step with group_decode_spec W.out s as ⟨r, hr⟩
  cases r with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, Take.passed_on, spec_ok]
    exact ⟨fun ⟨sh, h, e⟩ => hr.1 ⟨_, h.group, (parts h e).1.trans es.symm⟩, by rw [hr.2, e5]; simp [ls, hl]⟩
  | Ok g =>
    obtain ⟨hg, eg⟩ := hr
    have yes : ¬ (4678 ≤ b.val.length ∧ ¬ ∃ p, Listed p ∧ profileBytes p = (bytes b.val).take 5) := fun c => c.2 ⟨_, hg.row, by
      rw [← e5, ← eg, groupBytes]; simp only [List.append_assoc]; rw [List.take_left' (length_profileBytes _)]⟩
    have same {sh : Share} (h : FitShare sh) (e : storedShare sh = bytes b.val) : sh.group = g :=
      group_inj h.group hg ((parts h e).1.trans (es.symm.trans eg.symm))
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, lift, Array.to_slice_mut, uncurry_apply_pair]
    step as ⟨x, hx⟩
    have me : (UScalar.cast .Usize x).val = x.val := by simp
    have ex : le 1 x.val = part b 4581 1 := by
      rw [le_one, part, List.take_one, List.head?_drop, hx]
      simp [bytes, List.getElem?_eq_getElem (show 4581 < b.val.length by omega)]
    split
    · refine (spec_ok _).2 ⟨fun ⟨sh, h, e⟩ => ?_, rfl⟩
      have := h.me
      have := le_inj (by have := h.group.row.sizes; omega) (by scalar_tac) ((parts h e).2.1.trans ex.symm)
      rw [same h e] at *
      scalar_tac
    have lt : x.val < g.profile.terms.n.val := by scalar_tac
    step as ⟨i7, h7⟩
    step as ⟨s1, hs1, _⟩
    have es1 : bytes s1.val = (bytes b.val).drop 4678 := by rw [hs1, bytes_drop, h7]
    step with take_spec as ⟨r1, hr1⟩
    cases r1 with
    | Err e =>
      simp only [bind_tc_ok, Take.passed_on, spec_ok]
      exact ⟨fun ⟨sh, h, e⟩ => hr1.2 ⟨_, same h e ▸ h.vectors, (parts h e).2.2.2.2.trans es1.symm⟩, hr1.1⟩
    | Ok v =>
      simp only [bind_tc_ok]
      obtain ⟨hv, ev⟩ := hr1
      clear parts same yes e5 hx hs hs1
      step as ⟨i9, h9⟩
      step as ⟨i11, h11⟩
      step as ⟨s2, h2, h2'⟩
      step as ⟨s3, h3⟩
      step as ⟨i13, h13⟩
      step as ⟨i15, h15⟩
      step as ⟨s5, h5, h5'⟩
      step as ⟨s6, h6⟩
      refine ⟨⟨hg, me ▸ lt, hv⟩, ?_⟩
      rw [cut5 b, storedShare]
      dsimp only
      rw [ev, es1, eg, es, me, ex, h3, h6, Array.from_slice_val _ _ (by simp only [Slice.length] at h2'; simp; omega),
        Array.from_slice_val _ _ (by simp only [Slice.length] at h5'; simp; omega), h2, h5, List.slice, List.slice, bytes_take, bytes_take,
        bytes_drop, bytes_drop, h9, h11, h13, h15]
      rfl

end Proof
end Refine.FrazilLarge
