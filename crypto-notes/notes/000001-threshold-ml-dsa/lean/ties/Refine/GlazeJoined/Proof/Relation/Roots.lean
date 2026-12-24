import Refine.GlazeJoined.Proof.Ntt
import Refine.GlazeJoined.Proof.Relation.Has
/-! # Values at the roots of X^256 + 1 -/
noncomputable section
namespace Refine.GlazeJoined.Rel
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_joined Classical Finset
open Common (Bytes)
open Mldsa (Gives read)
open Glaze (F Four Flow Runs Words64 Holds Canon cshake fp fourOf ip text strs stream digest two eight)
open Glaze.Argument (Rows After At InterpIs Fps used eval)
open glaze_proof.field (Fp)
open ControlFlow Glaze.Argument

theorem from_any (x : I64) : glaze_proof.field.Fp.from_i64 x ⦃ r => Canon r ⦄ := by
  unfold glaze_proof.field.Fp.from_i64
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  have v : i.val = x.val := by rw [hi]; simp
  have v1 : i1.val = 16476570255361 := by rw [hi1, UScalar.hcast_val_eq, Glaze.P_val]; rfl
  step as ⟨i2, hi2⟩
  have v2 : i2.val = 16476570255361 * 2 ^ 19 := by rw [hi2, v1]; simp only [I128.size, I128.numBits]; decide +kernel
  step as ⟨i3, hi3⟩
  step as ⟨i4, hi4⟩
  step as ⟨r, c, hr⟩
  exact c
theorem residues_spec' (x : Slice I64) (h : ∀ v ∈ x.val, |v.val| < 2 ^ 62) : relation.residues x ⦃ r => Holds r.val (residues (ints x.val)) ⦄ := by
  unfold relation.residues relation.residues_loop
  have := @usize_big
  refine spec_mono (push_loop _ (fun i => ((x.val[i]!).val : F)) _ _ rfl ?_ ?_) fun r hr => ?_
  · intro i it it' w hi e hw
    have hi : i.val < x.val.length := by simpa using hi
    simp only [relation.residues_loop.body, e, bind_tc_ok]
    step as ⟨u, hu⟩
    step with Glaze.from_i64_spec u (hu ▸ h _ (List.getElem_mem hi)) as ⟨f, c, hf⟩
    step as ⟨w', hw'⟩
    exact ⟨f, w', c, by rw [hf, hu, getElem!_pos x.val _ hi], hw', rfl⟩
  · intro it it' w e
    simp [relation.residues_loop.body, e]
  · convert hr using 1
    refine List.ext_getElem (by simp [residues]) fun i h1 h2 => ?_
    have : i < x.val.length := by simpa [residues] using h1
    simp [residues, ints, List.getElem?_eq_getElem this]
theorem residues_any' (x : Slice I64) : relation.residues x ⦃ r => r.length = x.length ∧ Words r.val ⦄ := by
  unfold relation.residues relation.residues_loop
  refine index_loop _ (fun k (w : Fps) => w.val.length = k ∧ Words w.val) _ _ _ _ (by simp) ⟨rfl, nofun⟩ ?_ ?_
  · rintro i it it' w hi e ⟨h1, h2⟩
    have hi : i.val < x.val.length := by simpa using hi
    simp only [relation.residues_loop.body, e, bind_tc_ok]
    step as ⟨u, hu⟩
    step with from_any u as ⟨f, c⟩
    step as ⟨w', hw'⟩
    refine ⟨w', rfl, by simp [hw', h1], fun y m => ?_⟩
    rw [hw', List.mem_append, List.mem_singleton] at m
    exact m.elim (h2 y) fun q => q ▸ c
  · rintro it it' w e ⟨h1, h2⟩
    simp only [relation.residues_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨w, rfl, by simpa using h1, h2⟩

/-- The root of order 512. -/
def psi : F := 148483674554 ^ 256
theorem psi_half : psi ^ 256 = -1 := by rw [psi, ← pow_mul]; exact Glaze.root_half
theorem zeta_pow' (j : ℕ) : zeta j ^ 256 = -1 := by
  show (psi ^ (2 * j + 1)) ^ 256 = -1
  rw [← pow_mul, mul_comm, pow_mul, psi_half, pow_succ, pow_mul]; simp
theorem zeta_inv' (j : ℕ) (h : j < 256) : zeta (255 - j) = (zeta j)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  show psi ^ (2 * (255 - j) + 1) * psi ^ (2 * j + 1) = 1
  rw [← pow_add, show 2 * (255 - j) + 1 + (2 * j + 1) = 256 * 2 by omega, pow_mul, psi_half]; simp
theorem psi_spec : glaze_proof.field.Fp.root_of_unity 512#usize ⦃ w => Canon w ∧ fp w = psi ∧ IsPrimitiveRoot (psi * psi) (2 ^ 8) ⦄ := by
  refine spec_mono (root_spec 512#usize 9 ⟨by norm_num, rfl⟩) fun w ⟨c, e, p⟩ => ⟨c, e, ?_⟩
  rw [e] at p
  rw [← sq]
  exact p.pow (by norm_num) (by norm_num)
/-- The loop that scales entry t by psi^t. -/
theorem twist_loop (w : Fp) (hw : Canon w ∧ fp w = psi) (v : Fps) (f : ℕ → F) (h : Has v.val 256 f) :
    relation.at_roots_loop ⟨0#usize, 256#usize⟩ v w glaze_proof.field.Fp.ONE ⦃ r => Has r.val 256 fun t => f t * psi ^ t ⦄ := by
  unfold relation.at_roots_loop
  refine index_loop _ (fun k (s : Fps × Fp) => Has s.1.val 256 (fun t => if t < k then f t * psi ^ t else f t) ∧ Canon s.2 ∧ fp s.2 = psi ^ k)
    _ _ _ _ (by simp) ⟨by simpa using h, Glaze.one_canon, by simpa using Glaze.one_fp⟩ ?_ ?_
  · rintro i it it' ⟨u, x⟩ hi e ⟨h1, h2, h3⟩
    have hi : i.val < 256 := hi
    simp only [relation.at_roots_loop.body, e, bind_tc_ok]
    step with vec_at u i h1 hi as ⟨y, back, o⟩
    obtain ⟨c, ey, -, put⟩ := o
    step with Glaze.mul_assign_spec y x c h2 as ⟨y', c', ey'⟩
    step with Glaze.mul_assign_spec x w h2 hw.1 as ⟨x', c'', ex⟩
    refine ⟨_, rfl, (put y' c').congr fun t _ => ?_, c'', by rw [ex, h3, hw.2, pow_succ]⟩
    by_cases q : t = i.val
    · subst q; simp [ey', ey, h3]
    · rw [Function.update_of_ne q]; split_ifs <;> first | rfl | omega
  · rintro it it' ⟨u, x⟩ e ⟨h1, -⟩
    simp only [relation.at_roots_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨u, rfl, h1.congr fun t ht => if_pos ht⟩
theorem eval_range (n : ℕ) (f : ℕ → F) (x : F) : eval ((List.range n).map f) x = ∑ t ∈ range n, f t * x ^ t := by
  unfold eval
  rw [List.length_map, List.length_range]
  exact sum_congr rfl fun t m => by rw [getD_map_range _ (mem_range.1 m)]
theorem at_roots_spec' (v : Fps) (V : List F) (hv : Holds v.val V) (hl : V.length = 256) :
    relation.at_roots v ⦃ r => Holds r.val ((List.range 256).map fun j => eval V (zeta j)) ⦄ := by
  unfold relation.at_roots
  step with psi_spec as ⟨w, c, e, p⟩
  step with twist_loop w ⟨c, e⟩ v _ (Has.of_holds' hv hl) as ⟨u, hu⟩
  simp only [lift, alloc.vec.Vec.deref_mut, bind_tc_ok]
  step as ⟨w2, c2, e2⟩
  step with ntt_spec _ _ hu 8 ⟨by norm_num, by simp⟩ w2 c2 (by rw [e2, e]; exact p) as ⟨s, hs⟩
  refine (Has.congr (n := 256) hs fun j _ => ?_ :)
  rw [eval_range, e2, e, eval, hl]
  refine sum_congr rfl fun t _ => ?_
  show _ = _ * (psi ^ (2 * j + 1)) ^ t
  ring
theorem back_from_roots_spec' (v : Fps) (V : List F) (hv : Holds v.val V) (hl : V.length = 256) :
    relation.back_from_roots v ⦃ r => Holds r.val ((List.range 256).map fun t => ∑ j ∈ range 256, V.getD j 0 * zeta j ^ t) ⦄ := by
  unfold relation.back_from_roots
  step with psi_spec as ⟨w, c, e, p⟩
  simp only [lift, alloc.vec.Vec.deref_mut, bind_tc_ok]
  step as ⟨w2, c2, e2⟩
  step with ntt_spec v.slice V hv 8 ⟨by norm_num, hl⟩ w2 c2 (by rw [e2, e]; exact p) as ⟨s, hs⟩
  refine spec_mono (twist_loop w ⟨c, e⟩ ⟨s⟩ _ hs) fun r hr => (Has.congr hr fun t _ => ?_ :)
  rw [eval, hl, e2, e, sum_mul]
  refine sum_congr rfl fun j _ => ?_
  show _ = _ * (psi ^ (2 * j + 1)) ^ t
  ring

theorem whole_spec' (κ : Std.Array I32 128#usize) : relation.whole κ ⦃ r => ip r.val = adjoined (ints κ.val) ⦄ := by
  unfold relation.whole relation.whole_loop
  have hk : κ.val.length = 128 := by simp
  let k (t : ℕ) : ℤ := (ints κ.val)[t]!
  have kv : ∀ t (h : t < κ.val.length), k t = κ.val[t].val := fun t h => by simp [k, ints, List.getElem?_eq_getElem h]
  simp only [zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, bind_tc_ok]
  step as ⟨x, hx⟩
  step as ⟨y, hy⟩
  step as ⟨a, ha⟩
  refine index_loop _ (fun n (z : zeroize.Zeroizing (Std.Array I64 256#usize)) => 1 ≤ n ∧ ∀ t < 256,
    (z.val.val[t]!).val = if t < n then k t else if 256 - n < t then -k (256 - t) else 0) _ _ _ _ (by simp) ?_ ?_ ?_
  · refine ⟨by simp, fun t ht => ?_⟩
    rw [ha]
    show ((Std.Array.set _ _ y).val[t]!).val = if t < 1 then _ else if 255 < t then _ else _
    rw [Array.set_val_eq, Array.repeat_val, List.getElem!_eq_getElem?_getD]
    by_cases q : t = 0
    · subst q
      rw [show (0#usize).val = 0 from rfl, List.getElem?_set_self (by rw [List.length_replicate]; decide), Option.getD_some, if_pos (by omega),
        kv 0 (by omega), hy, hx]
      simp
    · rw [show (0#usize).val = 0 from rfl, List.getElem?_set_ne (Ne.symm q), List.getElem?_replicate, if_pos (by exact ht), if_neg (by omega), if_neg (by omega)]
      rfl
  · rintro i it it' z hi e ⟨h1, h2⟩
    have hi : i.val < 128 := hi
    simp only [relation.whole_loop.body, e, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut]
    step as ⟨u, hu⟩
    step as ⟨u1, hu1⟩
    step as ⟨a1, ha1⟩
    step as ⟨u2, hu2⟩
    step as ⟨u3, hu3⟩
    have b : |u2.val| ≤ 2 ^ 31 := by rw [abs_le]; constructor <;> scalar_tac
    have v3 : u3.val = k i.val := by rw [hu3, kv _ (by omega), ← hu2]; simp
    have v1 : u1.val = k i.val := by rw [hu1, kv _ (by omega), ← hu]; simp
    have neg : core.num.I64.wrapping_neg u3 ⦃ r => r.val = -u3.val ⦄ := by
      have : u3.val = u2.val := by rw [hu3]; simp
      simp only [core.num.I64.wrapping_neg, spec_ok, IScalar.val]
      have t : u3.bv.toInt = u2.bv.toInt := this
      have b' : -2 ^ 31 ≤ u2.bv.toInt ∧ u2.bv.toInt ≤ 2 ^ 31 := abs_le.1 b
      rw [BitVec.toInt_neg]
      show Int.bmod _ (2 ^ 64) = _
      rw [Int.bmod_eq_of_le] <;> omega
    step with neg as ⟨u4, hu4⟩
    step as ⟨j, hj⟩
    step as ⟨a3, ha3⟩
    refine ⟨_, rfl, by omega, fun t ht => ?_⟩
    have l : z.val.val.length = 256 := by simp
    simp only [ha3, ha1, Array.set_val_eq]
    by_cases q : t = 256 - i.val
    · rw [q, ← hj, List.getElem!_eq_getElem?_getD, List.getElem?_set_self (by simp; omega), Option.getD_some, hu4, v3, hj, if_neg (by omega), if_pos (by omega)]
      congr 2; omega
    · rw [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (by omega)]
      by_cases q' : t = i.val
      · rw [q', List.getElem?_set_self (by omega), Option.getD_some, v1, if_pos (by omega)]
      · rw [List.getElem?_set_ne (by omega), ← List.getElem!_eq_getElem?_getD, h2 t ht]
        split_ifs <;> first | rfl | omega
  · rintro it it' z e ⟨-, h2⟩
    simp only [relation.whole_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨z, rfl, Vector.ext fun t ht => ?_⟩
    have := h2 t ht
    simp only [ip, adjoined, Vector.getElem_ofFn, this]
    show (if t < 128 then _ else if 256 - 128 < t then _ else _) = _
    split_ifs <;> first | rfl | omega
theorem adjoined_small (κ : Std.Array I32 128#usize) : ∀ v ∈ (adjoined (ints κ.val)).toList, |v| ≤ 2 ^ 31 := by
  have one : ∀ t : ℕ, |(ints κ.val)[t]!| ≤ 2 ^ 31 := fun t => by
    by_cases h : t < κ.val.length
    · simp only [ints, getElem!_pos (κ.val.map _) t (by simpa using h), List.getElem_map, abs_le]
      constructor <;> scalar_tac
    · rw [getElem!_neg (ints κ.val) t (by simpa using h)]; simp [default]
  intro v m
  simp only [adjoined, Vector.toList_ofFn, List.mem_ofFn] at m
  obtain ⟨t, rfl⟩ := m
  split_ifs
  exacts [one _, by norm_num, by rw [abs_neg]; exact one _]
theorem ip_toList (a : Std.Array I64 256#usize) : (ip a).toList = ints a.val := by
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp [ip, ints]
theorem kappa_hat_spec' (κ : Std.Array I32 128#usize) : relation.kappa_hat κ ⦃ r => r.val.length = 256 ∧ Words r.val.val ∧
    (r.val.val.take 128).map fp = hat (ints κ.val) ⦄ := by
  unfold relation.kappa_hat
  step with whole_spec' κ as ⟨z, hz⟩
  step as ⟨a, ha⟩
  rw [show core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeFullSlice I64)) a () = ok a.to_slice from rfl, bind_tc_ok]
  generalize hs : a.to_slice = s
  have e : ints s.val = (adjoined (ints κ.val)).toList := by rw [← hz, ip_toList, ← hs, ha]; simp
  step with residues_spec' s (fun v m => lt_of_le_of_lt (adjoined_small κ v.val (e ▸ List.mem_map_of_mem m)) (by norm_num)) as ⟨v, hv⟩
  step with at_roots_spec' v _ hv (by simp [residues, e]) as ⟨w, hw⟩
  step as ⟨r, hr⟩
  rw [hr]
  refine ⟨by simpa using hw.length, hw.1, ?_⟩
  rw [List.map_take, hw.2, ← List.map_take, List.take_range, e]; rfl

end Refine.GlazeJoined.Rel
