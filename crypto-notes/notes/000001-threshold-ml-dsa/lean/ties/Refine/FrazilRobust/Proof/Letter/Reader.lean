import Refine.FrazilRobust.Statement.Letter
import Rust.Std.Spec
/-! The calls of a reader. -/
namespace Refine.FrazilRobust.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil_robust Refine.SeedEngine
open frazil_robust.letter (Reader)
open Common (Bytes)

theorem size_max (W : Words64) : Usize.max = 2 ^ 64 - 1 := by rw [Usize.max, Usize.numBits, UScalarTy.numBits, W]
@[simp] theorem branch_ok {T E : Type} (x : T) :
    core.result.Result.Insts.CoreOpsTry.branch (.Ok x : core.result.Result T E) = ok (.Continue x) := rfl
@[simp] theorem branch_err {T E : Type} (e : E) :
    core.result.Result.Insts.CoreOpsTry.branch (.Err e : core.result.Result T E) = ok (.Break (.Err e)) := rfl
@[simp] theorem residual_err {T E : Type} (e : E) :
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual T (core.convert.FromSame E) (.Err e) = ok (.Err e) := by
  simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]

theorem take_err (r : Reader) (b : Slice U8) (len : Usize) (h : b.val.length < r.val + len.val) :
    Reader.take r b len = ok (.Err .Malformed, r) := by
  unfold Reader.take
  by_cases c : r > b.len
  · simp only [if_pos c]
  · obtain ⟨i, e, hi⟩ := spec_imp_exists (Usize.sub_spec (x := b.len) (y := r) (by scalar_tac))
    simp only [if_neg c, e, bind_tc_ok]
    rw [if_pos (by scalar_tac)]
theorem take_ok (r : Reader) (b : Slice U8) (len : Usize) (h : r.val + len.val ≤ b.val.length) :
    ∃ y r', Reader.take r b len = ok (.Ok y, r') ∧ y.val = (b.val.drop r.val).take len.val ∧ r'.val = r.val + len.val := by
  have : Reader.take r b len ⦃ x r' => ∃ y, x = .Ok y ∧ y.val = (b.val.drop r.val).take len.val ∧ r'.val = r.val + len.val ⦄ := by
    unfold Reader.take
    have := b.property
    simp only []
    rw [if_neg (by scalar_tac)]
    step as ⟨i, hi⟩
    rw [if_neg (by scalar_tac)]
    step as ⟨j, hj⟩
    step as ⟨k, hk⟩
    step as ⟨s, hs⟩
    exact ⟨s, rfl, by rw [hs, List.slice, hk]; simp, hj⟩
  obtain ⟨⟨x, r'⟩, e, y, rfl, h⟩ := spec_imp_exists this
  exact ⟨y, r', e, h⟩

theorem number_concat (x : Bytes) (a : Fin 256) : number (x ++ [a]) = number x + a.val * 256 ^ x.length := by
  simp [number, Nat.ofDigits_append, Nat.mul_comm]
theorem number_loop (W : Words64) (x : Slice U8) (len : Usize) (h : x.val.length = len.val) (h8 : len.val ≤ 8) :
    Reader.number_loop ⟨0#usize, len⟩ x 0#usize ⦃ r => r.val = number (bytes x.val) ⦄ := by
  have hm := size_max W
  unfold Reader.number_loop
  refine index_loop _ (fun k (o : Usize) => o.val = number (bytes (x.val.take k))) _ _ _ _ (by simp) (by simp [number]) ?_ ?_
  · intro i it it' o hi e ho
    simp only [Reader.number_loop.body, e, bind_tc_ok, lift]
    step as ⟨a, ha⟩
    step as ⟨s, hs⟩
    have hb : Usize.numBits = 64 := by rw [Usize.numBits, UScalarTy.numBits, W]
    have hlt := number_lt (bytes (x.val.take i.val))
    have hl : (x.val.take i.val).length = i.val := by simp; omega
    have ha8 : a.val < 256 := by scalar_tac
    have hp : (256 : ℕ) ^ i.val = 2 ^ s.val := by rw [hs, pow_mul]; rfl
    have hq : a.val * 2 ^ s.val < 2 ^ 64 := calc
      _ < 2 ^ 8 * 2 ^ s.val := Nat.mul_lt_mul_of_pos_right ha8 (by positivity)
      _ ≤ 2 ^ 64 := by rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
    step as ⟨t, ht⟩
    refine ⟨_, rfl, ?_⟩
    have hc : (UScalar.cast .Usize a).val = a.val := by scalar_tac
    rw [bytes_length, hl, hp] at hlt
    rw [Scalar.or_high (k := s.val) (v := a.val) (by omega) (by
      rw [ht, hc, Nat.shiftLeft_eq, Nat.mod_eq_of_lt]; simpa [Usize.size, hb] using hq),
      List.take_succ_eq_append_getElem (by omega), bytes_append, bytes_cons, bytes_nil, number_concat, ho, bytes_length, hl, hp, ha]
    rfl
  · intro it it' o e ho
    simpa [Reader.number_loop.body, e, ← h] using ho

theorem number_err (r : Reader) (b : Slice U8) (len : Usize) (h : b.val.length < r.val + len.val) :
    Reader.number r b len = ok (.Err .Malformed, r) := by simp [Reader.number, take_err r b len h]
theorem number_ok (W : Words64) (r : Reader) (b : Slice U8) (len : Usize) (h : r.val + len.val ≤ b.val.length) (h8 : len.val ≤ 8) :
    ∃ y r', Reader.number r b len = ok (.Ok y, r') ∧ y.val = number (((bytes b.val).drop r.val).take len.val) ∧ r'.val = r.val + len.val := by
  obtain ⟨y, r', e, hy, hr⟩ := take_ok r b len h
  obtain ⟨z, e', hz⟩ := spec_imp_exists (number_loop W y len (by rw [hy]; simp; omega) h8)
  exact ⟨z, r', by simp [Reader.number, e, e'], by rw [hz, hy, bytes_take, bytes_drop], hr⟩
theorem digest_err (r : Reader) (b : Slice U8) (h : b.val.length < r.val + 64) : Reader.digest r b = ok (.Err .Malformed, r) := by
  simp [Reader.digest, take_err r b 64#usize h, lift, Array.to_slice_mut]
theorem digest_ok (r : Reader) (b : Slice U8) (h : r.val + 64 ≤ b.val.length) :
    ∃ y r', Reader.digest r b = ok (.Ok y, r') ∧ y.val = (b.val.drop r.val).take 64 ∧ r'.val = r.val + 64 := by
  obtain ⟨y, r', e, hy, hr⟩ := take_ok r b 64#usize h
  have : Reader.digest r b ⦃ x r'' => ∃ z, x = .Ok z ∧ z.val = y.val ∧ r'' = r' ⦄ := by
    have hl : y.val.length = 64 := by rw [hy]; simp; omega
    unfold Reader.digest
    simp only [e, lift, bind_tc_ok, branch_ok, Array.to_slice_mut, uncurry_apply_pair]
    refine spec_bind (core.slice.Slice.copy_from_slice.step_spec _ _ y (by simp [Slice.length, hl])) fun s hs => ?_
    exact (spec_ok _).2 ⟨_, rfl, by rw [Array.from_slice_val _ _ (by rw [hs]; simpa using hl), hs], rfl⟩
  obtain ⟨⟨x, r''⟩, e2, z, rfl, h, rfl⟩ := spec_imp_exists this
  exact ⟨z, _, e2, h.trans hy, hr⟩
theorem rest_spec (r : Reader) (b : Slice U8) (h : r.val ≤ b.val.length) : Reader.rest r b ⦃ x => x.val = b.val.drop r.val ⦄ := by
  unfold Reader.rest
  step as ⟨s, hs⟩
  exact hs
theorem end_eq (r : Reader) (b : Slice U8) : Reader.end r b = ok (if r.val = b.val.length then .Ok () else .Err .Malformed) := by
  unfold Reader.end
  by_cases c : r.val = b.val.length
  · simp only [if_pos c]; rw [if_pos (by scalar_tac)]
  · simp only [if_neg c]; rw [if_neg (by scalar_tac)]

theorem readers : Readers := by
  intro W r b h rest
  have hl : rest.length = b.val.length - r.val := by simp [rest]
  refine ⟨spec_mono (rest_spec r b h) fun x hx => by rw [hx, bytes_drop], ?_, fun len => ⟨?_, fun h8 => ?_⟩, ?_⟩
  · rw [end_eq, spec_ok]
    exact if_congr (by rw [← List.length_eq_zero_iff]; omega) rfl rfl
  · by_cases c : len.val ≤ rest.length
    · obtain ⟨y, r', e, hy, hr⟩ := take_ok r b len (by omega)
      simp only [e, spec_ok, if_pos c]
      exact ⟨⟨y, rfl, by rw [hy, bytes_take, bytes_drop]⟩, hr⟩
    · simp [take_err r b len (by omega), c]
  · by_cases c : len.val ≤ rest.length
    · obtain ⟨y, r', e, hy, hr⟩ := number_ok W r b len (by omega) h8
      simp only [e, spec_ok, if_pos c]
      exact ⟨⟨y, rfl, hy⟩, hr⟩
    · simp [number_err r b len (by omega), c]
  · by_cases c : 64 ≤ rest.length
    · obtain ⟨y, r', e, hy, hr⟩ := digest_ok r b (by omega)
      simp only [e, spec_ok, if_pos c]
      exact ⟨⟨y, rfl, by rw [hy, bytes_take, bytes_drop]⟩, hr⟩
    · simp [digest_err r b (by omega), c]

end Refine.FrazilRobust.Proof
