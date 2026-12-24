import Refine.Glaze.Proof.Reader.Read
/-! # Writing messages -/
noncomputable section
namespace Refine.Glaze
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze Classical
open Common (Bytes Fq q)
open Fips204 (R)
open Mldsa (Gives Took read intProduct par ri)
open glaze_proof.field (Fp)
open Rd

theorem Rd.le_take (n m k : ℕ) (h : m ≤ n) : (le n k).take m = le m k := by
  simp only [le, ← List.map_take, List.take_range, Nat.min_eq_left h]
theorem Rd.le_mod (n k : ℕ) : le n (k % 256 ^ n) = le n k := by
  induction n generalizing k with
  | zero => simp [le]
  | succ n ih =>
    rw [le_succ, le_succ, pow_succ', Nat.mod_mul_right_div_self, ih]
    congr 1
    exact Fin.ext (Nat.mod_mul_right_mod _ _ _)
/-- The two bytes of a number cast to 16 bits. -/
theorem Rd.two_cast (x : Usize) : bytes (core.num.U16.to_le_bytes (UScalar.cast .U16 x)).val = two x.val := by
  rw [u16_to_le, UScalar.cast_val_eq, two, ← le_mod 2 x.val]; rfl
theorem Rd.putF_append (x y : List F) : putF (x ++ y) = putF x ++ putF y := List.flatMap_append
theorem putF_length (x : List F) : (putF x).length = 6 * x.length := by
  induction x with
  | nil => rfl
  | cons a x ih => rw [putF, List.flatMap_cons, List.length_append, le_length, ← putF, ih, List.length_cons]; omega
theorem Rd.text_length (v : Vec U8) : (text v).length = v.length := bytes_length _

@[step] theorem put_fp_spec (hw : Words64) (out : Vec U8) (x : Fp) (hx : Canon x) (h : out.length < 2 ^ 60) :
    session.put_fp out x ⦃ v => text v = text out ++ putF [fp x] ⦄ := by
  have big := hw.max
  have six := FP_val
  unfold session.put_fp
  step as ⟨i, hi⟩
  simp only [lift, bind_tc_ok]
  step as ⟨s, hs1, hs2⟩
  step as ⟨v, hv⟩
  rw [text, hv, bytes_append, hs1, List.slice, bytes_take, six, List.drop_zero, to_slice_val, u64_to_le, hi, le_take _ _ _ (by omega)]
  simp [putF, text]

@[step] theorem put_fps_spec (hw : Words64) (out : Vec U8) (x : Slice Fp) (hx : Canons x.val) (h : out.length + 6 * x.length < 2 ^ 60) :
    session.put_fps out x ⦃ v => text v = text out ++ putF (x.val.map fp) ⦄ := by
  unfold session.put_fps session.put_fps_loop
  refine index_loop _ (fun k (v : Vec U8) => text v = text out ++ putF ((x.val.take k).map fp)) _ _ _ _ (by simp)
    (by simp [putF]) ?_ ?_
  · intro i it it' v hi e hv
    have hi : i.val < x.val.length := by simpa using hi
    have hl : v.length = out.length + 6 * i.val := by
      have := congrArg List.length hv
      rw [List.length_append, text_length, text_length, putF_length, List.length_map, List.length_take] at this
      omega
    simp only [session.put_fps_loop.body, e, bind_tc_ok]
    step as ⟨f, hf⟩
    have hc : Canon f := hf ▸ hx _ (List.getElem_mem hi)
    step with put_fp_spec hw v f hc (by scalar_tac) as ⟨w, hw⟩
    refine ⟨w, rfl, ?_⟩
    rw [hw, hv, List.take_add_one, List.getElem?_eq_getElem hi, List.map_append, putF_append, List.append_assoc, hf]; rfl
  · intro it it' v e hv
    simp only [session.put_fps_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [hv, List.take_of_length_le (by simp)]⟩

@[step] theorem put_digests_spec (hw : Words64) (out : Vec U8) (x : Slice (Std.Array U8 64#usize))
    (h : out.length + 64 * x.length < 2 ^ 60) : session.put_digests out x ⦃ v => text v = text out ++ (strs x.val).flatten ⦄ := by
  have big := hw.max
  unfold session.put_digests session.put_digests_loop
  refine index_loop _ (fun k (v : Vec U8) => text v = text out ++ (strs (x.val.take k)).flatten ∧ v.length = out.length + 64 * k)
    _ _ _ _ (by simp) (by simp [strs]) ?_ ?_
  · rintro i it it' v hi e ⟨hv, hl⟩
    have hi : i.val < x.val.length := by simpa using hi
    simp only [session.put_digests_loop.body, e, bind_tc_ok]
    step as ⟨a, ha⟩
    step as ⟨s, hs⟩
    have sl : s.val.length = 64 := by rw [hs]; simp
    step as ⟨w, hw⟩
    refine ⟨w, rfl, ?_, ?_⟩
    · rw [text, hw, bytes_append, ← text, hv, List.take_add_one, List.getElem?_eq_getElem hi, strs, strs, List.map_append,
        List.flatten_append, List.append_assoc, hs, ha]
      simp
    · have : w.val.length = v.val.length + 64 := by rw [hw, List.length_append, sl]
      scalar_tac
  · rintro it it' v e ⟨hv, -⟩
    simp only [session.put_digests_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [hv, List.take_of_length_le (by simp)]⟩

@[step] theorem block_context_spec (pool : Seed) (party block : Usize) : session.block_context pool party block ⦃ v =>
    text v = context (bytes pool.val) party.val block.val ∧ v.length = 36 ⦄ := by
  have big := @usize_big
  unfold session.block_context
  simp only [lift, bind_tc_ok]
  step as ⟨c, hc⟩
  have l0 : c.val.length = 32 := by rw [hc]; simp
  step as ⟨c1, hc1⟩
  have l1 : c1.val.length = 34 := by rw [hc1, List.length_append, l0]; simp
  step as ⟨c2, hc2⟩
  refine ⟨?_, ?_⟩
  · rw [text, hc2, hc1, hc, bytes_append, bytes_append, to_slice_val, to_slice_val, to_slice_val, two_cast, two_cast, context]
  · show c2.val.length = 36
    rw [hc2, List.length_append, l1]; simp

@[step] theorem view_of_spec (hw : Words64) (content) (k : Usize) (x : Fp) (hx : Canon x) : session.view_of content k x ⦃ v =>
    text v = Pool.view (bytes content.val) k.val (fp x) ∧ v.length = 72 ⦄ := by
  have big := @usize_big
  unfold session.view_of
  simp only [lift, bind_tc_ok]
  step as ⟨c, hc⟩
  have l0 : c.val.length = 64 := by rw [hc]; simp
  step as ⟨c1, hc1⟩
  have l1 : c1.val.length = 66 := by rw [hc1, List.length_append, l0]; simp
  step with put_fp_spec hw c1 x hx (by scalar_tac) as ⟨v, hv⟩
  refine ⟨?_, ?_⟩
  · rw [hv, text, hc1, hc, bytes_append, to_slice_val, to_slice_val, two_cast, Pool.view]
  · rw [← text_length, hv, List.length_append, text_length, putF_length]
    simpa using l1

theorem Rd.ip_toList (c : Ints) : (ip c).toList = ints c.val := by
  have hl : c.val.length = 256 := by simp
  refine List.ext_getElem (by simp) fun j h1 h2 => ?_
  simp [ip, ints]
theorem Rd.small_at {e : ℕ} {c : Ints} (h : Small e (ip c)) (j : ℕ) (hj : j < 256) : |(c.val[j]!).val| < 2 ^ e :=
  h _ (by rw [Vector.mem_iff_getElem]; exact ⟨j, hj, by simp only [ip, Vector.getElem_ofFn]⟩)

@[step] theorem challenge_i8_spec (c : Ints) (h : Small 1 (ip c)) : session.challenge_i8 c ⦃ r => ints r.val = (ip c).toList ⦄ := by
  unfold session.challenge_i8 session.challenge_i8_loop
  refine WP.spec_mono (fill_loop _ (fun j (v : I8) => v.val = (c.val[j]!).val) _ _ _ (by simp) (by simp) ?_ ?_) ?_
  · intro i it it' x _ hi e _ _
    have hi : i.val < 256 := hi
    have hb := abs_lt.1 (small_at h i.val hi)
    simp only [session.challenge_i8_loop.body, e, bind_tc_ok]
    step as ⟨u, hu⟩
    have hu' : u = c.val[i.val]! := by rw [hu]; simp_lists
    step as ⟨v, hv⟩
    step as ⟨y, hy⟩
    refine ⟨v, ?_, by rw [hy]⟩
    rw [← hu'] at hb ⊢
    rw [hv, IScalar.cast_val_eq]
    exact Int.bmod_eq_of_le (by simp; omega) (by simp; omega)
  · intro it it' x e
    simp [session.challenge_i8_loop.body, e]
  · intro r hr
    rw [ip_toList]
    refine List.ext_getElem (by simp) fun j h1 h2 => ?_
    have hj : j < 256 := by simpa using h1
    have := hr.1 j (by simp) hj
    rw [getElem!_pos r.val j (by simpa using hj), getElem!_pos c.val j (by simpa using hj)] at this
    simpa [ints] using this

end Refine.Glaze
