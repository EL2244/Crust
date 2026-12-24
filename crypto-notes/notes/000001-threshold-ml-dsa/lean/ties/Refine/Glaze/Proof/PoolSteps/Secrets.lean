import Refine.Glaze.Proof.PoolSteps.Base
/-! # The secrets of a toss -/
noncomputable section
namespace Refine.Glaze
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze Classical
open Common (Bytes Fq q)
open Fips204 (R)
open Mldsa (Gives Took read intProduct par ri)
open glaze_proof.field (Fp)
open PoolSteps

theorem secrets_loop_spec {s l} (hn : Named s l) (p : session.Pool) (x : Vec Seed) (t : Usize) (ht : t.val = p.set.val.length)
    (hx : x.val.length = t.val) (made : Vec (Std.Array U8 64#usize)) (h0 : made.val = []) :
    session.Pool.secrets_loop ⟨0#usize, t⟩ p.id p.set s x made ⦃ v => strs v.val = (List.range t.val).map fun i =>
      digest cshake l [(poolOf p).id, two (poolOf p).set[i]!, (strs x.val)[i]!] ⦄ := by
  unfold session.Pool.secrets_loop
  refine index_loop _ (fun k (v : Vec (Std.Array U8 64#usize)) => strs v.val = (List.range k).map fun i =>
      digest cshake l [(poolOf p).id, two (poolOf p).set[i]!, (strs x.val)[i]!]) _ _ _ _ (by simp) (by simp [h0, strs]) ?_ ?_
  · intro i it it' v hi e hv
    have lv : v.val.length = i.val := by simpa [strs_length] using congrArg List.length hv
    have := t.hBounds
    simp only [session.Pool.secrets_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    step as ⟨s0, e0⟩
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    step as ⟨a1, e3⟩
    step as ⟨s1, e4⟩
    step as ⟨a2, e5⟩
    step as ⟨s2, e6⟩
    step as ⟨s3, e7⟩
    have e8 : s3.val = [s0, s1, s2] := by rw [e7]; simp
    step with digest_spec hn s3 (by rw [e8, e0, e4, e6]; simp) as ⟨a3, e9⟩
    step as ⟨v1, e10⟩
    refine ⟨_, rfl, ?_⟩
    rw [List.range_succ, List.map_append, ← hv, e10]
    simp only [strs, List.map_append, List.map_cons, List.map_nil, e9, parts, e8, e0, e4, e6, to_slice_val, two_of e2 e3]
    rw [show (poolOf p).set[i.val]! = i1.val by rw [e1]; exact nats_get _ _ (by omega),
      show (List.map (fun a => bytes a.val) x.val)[i.val]! = bytes a2.val by rw [e5]; exact strs_get _ _ (by omega)]
    rfl
  · intro it it' v e hv
    simp only [session.Pool.secrets_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, hv⟩

/-- The secrets of all members, tested against their commitments. -/
theorem secrets_spec (hw : Words64) {O : Outside} (hH : O.H = cshake) {s l} (hn : Named s l) (p : session.Pool)
    (ht : p.set.val.length < 2 ^ 16) (msg : Slice U8) (hm : msg.length < 2 ^ 32) (commits : Slice (Std.Array U8 64#usize))
    (hc : commits.val.length = p.set.val.length) : session.Pool.secrets p msg s commits ⦃ r =>
      Res (fun a y => strs a.val = y ∧ a.val.length = p.set.val.length) r
        ((poolOf p).secrets O l (strs commits.val) (bytes msg.val)) ⦄ := by
  unfold session.Pool.secrets
  step with reader_new_spec msg hm as ⟨r, _, _, hr⟩
  step with arrays_spec hw hr 32#usize p.set.len (by simp; omega) as ⟨r1, r2, hx⟩
  rw [vec_len_val, ← set_length] at hx
  rcases read_whole hx with ⟨e, rfl | ⟨a, rfl, e'⟩⟩ | ⟨a, y, rfl, rfl, e0, e, e'⟩
  · simp only [branch_err, residual_err, bind_tc_ok, spec_ok, Pool.secrets, e]; rfl
  · simp only [branch_ok, show r2.done = _ from e', branch_err, residual_err, bind_tc_ok, spec_ok, Pool.secrets, e]; rfl
  · have ha : a.val.length = p.set.val.length := by simpa [strs_length, set_length] using (many_length e0).1
    simp only [branch_ok, show r2.done = _ from e', bind_tc_ok]
    step with secrets_loop_spec hn p a p.set.len (by simp) (by simpa using ha) _ (with_capacity_val _) as ⟨made, hmade⟩
    have lm : made.val.length = p.set.val.length := by simpa [strs_length] using congrArg List.length hmade
    step with first_miss_spec p made.deref commits p.set.len (by simp) (by simpa using lm) (by simpa using hc)
      as ⟨miss, m1, m2, m3⟩
    rw [deref_val, hmade, vec_len_val, ← set_length, ← hH] at m2 m3
    split
    · rename_i c
      step with m3 (by rw [set_length]; simpa using c) as ⟨b, hb⟩
      simp only [Pool.secrets, e, ok_bind, hb]; rfl
    · rename_i c
      simp only [spec_ok, Pool.secrets, e, ok_bind, m2 (by rw [set_length]; simp at c m1; omega)]
      exact ⟨rfl, ha⟩

end Refine.Glaze
