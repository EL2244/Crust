import Refine.LargeEngine.Proof.Keys.Base
import Refine.LargeEngine.Proof.Layout
/-! # Layer keys, salts and requests -/
noncomputable section
namespace Refine.LargeEngine.Proof.Pairs
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust large_engine Classical Refine.SeedEngine Refine.SeedEngine.Proof
open large_engine.base (Ring Planes)
open large_engine.points (Terms)
open large_engine.keys (Keys Salt Request)
open large_engine.list (Part)
open seed_engine (Abort)
open Common (Bytes)
open Calls
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
variable [W : Fact Words64]

theorem layer_spec (k : Keys) (kid : Digest) (hk : Fit k) : Keys.layer k kid ⦃ r => keyList r.val = layerKeys k (bytes kid.val) ⦄ := by
  have := hk.pairs
  unfold Keys.layer Keys.layer_loop
  step with zero_arrays as ⟨v, hv, lv⟩
  simp only [zeroize.Zeroizing.new, bind_tc_ok]
  let f (l : ℕ) := if l = k.me.val then zeros 32 else
    short (pairAt k l) "large-engine/layer" (bytes k.«name».val ++ bytes kid.val ++ both k.terms k.me.val l)
  refine index_loop _ (fun i (y : zeroize.Zeroizing (alloc.vec.Vec (Array U8 32#usize))) => keyList y.val =
    (List.range k.terms.n.val).map fun l => if l < i then f l else zeros 32) _ _ _ _ (by simp) ?_ ?_ ?_
  · simp [keyList, hv, bytes, zeros]; exact .inr rfl
  · intro l it it' y hl e hy
    have ly : y.val.val.length = k.terms.n.val := by simpa [keyList] using congrArg List.length hy
    simp only [Keys.layer_loop.body, e, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, lift, bind_tc_ok, uncurry_apply_pair]
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    step with Calls.Terms.ends_spec k.terms a b as ⟨t, ht⟩
    have ea : a.val = min k.me.val l.val := by rw [ha]; simp
    have eb : b.val = max k.me.val l.val := by rw [hb]; simp
    split <;> rename_i c
    · have c : l.val ≠ k.me.val := by scalar_tac
      step as ⟨p, hp⟩
      step with short_spec p "large-engine/layer" _ ⟨by decide +kernel, by decide +kernel⟩ as ⟨z, hz⟩
      step as ⟨_, back, _, hb⟩
      refine ⟨_, rfl, ?_⟩
      rw [hb, keyList_set hy]
      refine List.map_congr_left fun j _ => ?_
      by_cases c' : j = l.val
      · subst c'
        rw [Function.update_self, if_pos (by omega), hz, hp, pair_at]
        simp [f, c, joined, parts, Array.make, ht, both, ea, eb]
      · rw [Function.update_of_ne c']; exact if_congr (by omega) rfl rfl
    · have c : l.val = k.me.val := by scalar_tac
      refine (spec_ok _).2 ⟨_, rfl, hy.trans (List.map_congr_left fun j _ => ?_)⟩
      by_cases c' : j = l.val
      · simp [f, c', c]
      · exact if_congr (by omega) rfl rfl
  · intro it it' y e hy
    simp only [Keys.layer_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hy.trans (List.map_congr_left fun i hi => if_pos (List.mem_range.1 hi))⟩
theorem draw_spec (k : Keys) (kid fresh : Digest) : Salt.draw k kid fresh ⦃ s => s.kid = kid ∧
    (s.setup = k.«name» ↔ ¬ Unfilled (bytes fresh.val)) ∧
    bytes s.bytes.val = saltFor k (bytes kid.val) (bytes fresh.val) ∧ Salt.impl.bytes s = .ok s.bytes ⦄ := by
  simp only [Salt.draw, lift, ct.open, bind_tc_ok]
  step as ⟨i, hi⟩
  step with digest_spec "large-engine/salt" _ ⟨by decide +kernel, by decide +kernel⟩ as ⟨d, hd⟩
  have ed : bytes d.val = saltFor k (bytes kid.val) (bytes fresh.val) := by
    rw [hd, saltFor, ← hi, ← byte_cast]
    simp [joined, parts, Array.make]
  step with blank_array as ⟨b, hb⟩
  split <;> rename_i c
  · step as ⟨x, hx⟩
    step as ⟨y, hy⟩
    refine ⟨⟨fun e => ?_, fun e => (e (hb.1 c)).elim⟩, ed, rfl⟩
    have := congrArg (fun a : Digest => (a.val[0]!).val) (hy.symm.trans e)
    have l := k.«name».property
    simp only [Array.set_val_eq] at this
    rw [getElem!_pos _ _ (by simp [l]), getElem!_pos _ _ (by simp [l])] at this
    simp [hx] at this
  · simp only [bind_tc_ok, spec_ok]
    exact ⟨trivial, ⟨fun _ e => c (hb.2 e), fun _ => trivial⟩, ed, rfl⟩

theorem digests_length (v : alloc.vec.Vec Digest) : (digests v).flatten.length = 64 * v.val.length := flat_size v.val
theorem request_length (r : Request) : (requestBytes r).length = 132 + r.body.val.length + 64 * r.salts.val.length := by
  simp only [requestBytes, List.length_append, digests_length, bytes_length, le_length, Array.property]; simp
theorem encode_request (r : Request) (h : r.body.val.length < 2 ^ 56) (h' : r.salts.val.length < 2 ^ 50) :
    Request.encode r ⦃ b => bytes b.val = requestBytes r ⦄ := by
  have := umax
  unfold Request.encode
  simp only [lift, bind_tc_ok]
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  step as ⟨c, hc⟩
  step with extend_spec (alloc.vec.Vec.with_capacity U8 c) r.kid.to_slice (by simp; omega) as ⟨x1, h1⟩
  step with extend_spec x1 r.setup.to_slice (by simp [h1]; omega) as ⟨x2, h2⟩
  step with extend_spec x2 (core.num.U32.to_le_bytes (UScalar.cast .U32 r.body.len)).to_slice (by simp [h2, h1]; omega) as ⟨x3, h3⟩
  have l3 : x3.val.length = 132 := by rw [h3, h2, h1]; simp
  step with extend_spec x3 r.body.deref (by simp [l3]; omega) as ⟨x4, h4⟩
  step with flattened r.salts.deref (by simp; omega) as ⟨f, hf⟩
  have lf : f.val.length = 64 * r.salts.val.length := by rw [hf, deref_val, flat_length fun x _ => x.property]; rfl
  refine spec_mono (extend_spec x4 f (by simp [h4, l3, lf]; omega)) fun x5 h5 => ?_
  rw [h5, h4, h3, h2, h1, hf, requestBytes, digests, ← flat_bytes, ← vec_len_val, ← le_four_cast]
  simp only [bytes_append, to_slice_val, deref_val, with_capacity_val, List.nil_append]
theorem name_request (r : Request) (P : program.Plan) (h : r.body.val.length < 2 ^ 56) (h' : r.salts.val.length < 2 ^ 50) (hP : Formed P) :
    Request.name r P ⦃ d => bytes d.val = ridOf r P ⦄ := by
  simp only [Request.name, lift, bind_tc_ok]
  step with (((Build.reading_holds W.out).1 P).2 hP).1 as ⟨a, ha⟩
  step with encode_request r h h' as ⟨b, hb⟩
  refine spec_mono (digest_spec _ _ ⟨by decide +kernel, by decide +kernel⟩) fun d hd => ?_
  rw [hd, ridOf, ← ha, ← hb]; simp [joined, parts, Array.make]
theorem request_inj (r r' : Request) (h : r.body.val.length < 2 ^ 32) (h' : r'.body.val.length < 2 ^ 32) (e : requestBytes r = requestBytes r') :
    r = r' := by
  simp only [requestBytes, List.append_assoc] at e
  obtain ⟨e1, e⟩ := List.append_inj e (by simp)
  obtain ⟨e2, e⟩ := List.append_inj e (by simp)
  obtain ⟨e3, e⟩ := List.append_inj e (by simp)
  have l := congrArg number e3
  rw [number_le, number_le, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at l
  obtain ⟨e4, e5⟩ := List.append_inj e (by simpa using l)
  cases r; cases r'
  simp only [Request.mk.injEq]
  exact ⟨array_inj e1, array_inj e2, (alloc.vec.Vec.eq_iff _ _).2 (bytes_injective e4), flat_eq (by simp) e5⟩
theorem le_number (x : Bytes) : le x.length (number x) = x := by
  induction x with
  | nil => rfl
  | cons a x ih =>
    have := a.isLt
    rw [List.length_cons, le_succ, number_cons, show (a.val + 256 * number x) / 256 = number x by omega, ih]
    congr 1
    exact Fin.ext (by simp only [Fin.val_ofNat]; omega)
theorem decode_request (b : Slice U8) (n : Usize) (h : n.val < 2 ^ 50) : Request.decode b n ⦃ r => match r with
    | .Ok r => r.salts.val.length = n.val ∧ r.body.val.length < 2 ^ 32 ∧ requestBytes r = bytes b.val
    | .Err e => e = .Malformed ∧ ¬ ∃ r : Request, r.salts.val.length = n.val ∧ r.body.val.length < 2 ^ 32 ∧ requestBytes r = bytes b.val ⦄ := by
  have := umax; have := b.property
  unfold Request.decode
  simp only [lift, bind_tc_ok]
  step as ⟨i1, h1⟩
  step as ⟨i2, h2⟩
  split
  · refine (spec_ok _).2 ⟨rfl, fun ⟨r, a, _, e⟩ => ?_⟩
    have := request_length r
    rw [e, bytes_length] at this; scalar_tac
  have long : 132 + 64 * n.val ≤ b.val.length := by scalar_tac
  step as ⟨x0, e0⟩
  step as ⟨x1, e1⟩
  step as ⟨x2, e2⟩
  step as ⟨x3, e3⟩
  have four : (b.val.drop 128).take 4 = [x0, x1, x2, x3] := by
    rw [e0, e1, e2, e3]
    refine List.ext_getElem (by simp; omega) fun i a c => ?_
    have : i < 4 := by simpa using c
    interval_cases i <;> simp
  generalize el : UScalar.cast .Usize (core.num.U32.from_le_bytes (Array.make 4#usize [x0, x1, x2, x3])) = len
  have hl : len.val = number (bytes ((b.val.drop 128).take 4)) := by
    rw [← el, four, U32.cast_Usize_val_eq, u32_from_le]; rfl
  have small : len.val < 2 ^ 32 := by rw [← el]; scalar_tac
  step as ⟨i9, h9⟩
  step as ⟨i10, h10⟩
  step as ⟨i11, h11⟩
  split
  · refine (spec_ok _).2 ⟨rfl, fun ⟨r, a, c, e⟩ => ?_⟩
    have := request_length r
    rw [e, bytes_length] at this
    have : len.val = r.body.val.length := by
      rw [hl, bytes_take, bytes_drop, ← e, requestBytes, List.append_assoc, List.append_assoc, List.drop_left' (by simp), List.take_left' (by simp),
        number_le, Nat.mod_eq_of_lt (by omega)]
    scalar_tac
  have whole : b.val.length = 132 + len.val + 64 * n.val := by scalar_tac
  step as ⟨i12, h12⟩
  step as ⟨s, hs, ls⟩
  step as ⟨body, hbody⟩
  step with zero_arrays as ⟨v, hv, lv⟩
  simp only [Array.to_slice_mut, alloc.vec.Vec.deref_mut, uncurry_apply_pair]
  step as ⟨s2, hs2, l2⟩
  step as ⟨c2, e2'⟩
  step as ⟨s5, hs5, l5⟩
  step as ⟨c5, e5'⟩
  have lv : v.slice.val.length = n.val := lv
  step with flattened_mut v.slice (by rw [lv]; simp; omega) as ⟨f, back, lf, hback⟩
  step as ⟨i13, h13⟩
  step as ⟨s9, hs9, l9⟩
  have l9' : s9.val.length = 64 * n.val := by simp only [Slice.length] at l9; omega
  step as ⟨c9, e9'⟩
  subst e2' e5' e9'
  obtain ⟨q1, q2⟩ := hback c9 (by rw [lv, l9'])
  have lb : body.val.length = len.val := by rw [hbody]; scalar_tac
  refine ⟨q1.trans lv, by omega, ?_⟩
  have := le_number (bytes ((b.val.drop 128).take 4))
  rw [← hl, show (bytes _).length = 4 by rw [four]; rfl] at this
  simp only [requestBytes, digests]
  rw [← flat_bytes, vec_mk_val (back c9), q2, filled _ _ (by scalar_tac), filled _ _ (by scalar_tac), lb, this, hbody, hs, hs2, hs5, hs9, h12, h13]
  simp only [← bytes_append, List.slice]
  congr 1
  conv_rhs => rw [← List.take_append_drop (132 + len.val) b.val, show 132 + len.val = 64 + 64 + 4 + len.val by omega, List.take_add, List.take_add,
    List.take_add]
  simp

end Refine.LargeEngine.Proof.Pairs
