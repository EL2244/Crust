import Refine.Yedoma.Proof.Batch.Loops
import Refine.Mldsa.Proof.Ntt
import Refine.Mldsa.Proof.Wipe
import Rust.YedomaEngine.Funs.Batch
/-! # The product with the matrix -/
namespace Refine.Yedoma.Proof.Batch
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow Rust yedoma Refine.Yedoma.Points
open Common (q)
open Refine.Mldsa (Poly AllRed vq rq)

/-- The coefficients of n polynomials, end to end. -/
theorem flat_range {n : ℕ} (M : Vector Fips204.Rq n) (g : Fips204.Fq → ℕ) :
    M.toList.flatMap (fun w => w.toList.map g) = (List.range (256 * n)).map fun l => g (M[l / 256]!)[l % 256]! := by
  obtain ⟨⟨l⟩, rfl⟩ := M
  simp only [Vector.toList_mk, List.size_toArray]
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l w ih =>
    rw [List.flatMap_append, ih, List.length_append, List.length_singleton, Nat.mul_succ, List.range_add, List.map_append]
    congr 1
    · refine List.map_congr_left fun i hi => ?_
      have : i / 256 < l.length := by simp at hi; omega
      simp [this, List.getElem_append_left, show i / 256 < l.length + 1 by omega]
    · refine List.ext_getElem (by simp) fun i h h' => ?_
      simp at h'
      simp [show (256 * l.length + i) / 256 = l.length by omega, show (256 * l.length + i) % 256 = i by omega, h']
theorem times_facts {A : Matrix} {k f l} (h : times A k f = some l) : Residues q 1536 l := by
  obtain ⟨-, rfl⟩ := given_eq.1 h
  rw [flat_range]
  refine ⟨by simp, fun x hx => ?_⟩
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
  exact ZMod.val_lt _
/-- Five polynomials that hold the list x, 256 words each. -/
theorem rows_facts (v : List Poly) (x : List U32) (hv : v.length = 5) (hx : Residues q 1280 (nats x))
    (h : ∀ i < 5, (v[i]!).val = (x.drop (256 * i)).take 256) : AllRed v 5 ∧ vq v 5 = polys 5 (nats x) := by
  have len : x.length = 1280 := by simpa using hx.1
  have at' : ∀ i < 5, ∀ j < 256, ((v[i]!).val[j]!).val = (nats x)[256 * i + j]! := fun i hi j hj => by
    rw [h i hi, nats_get _ _ (by omega)]
    simp [hj, show j < x.length - 256 * i by omega]
  refine ⟨⟨hv.ge, fun i hi => ?_⟩, ?_⟩
  · intro j hj
    rw [at' i hi j hj, nats_get _ _ (by omega)]
    exact under_nats hx.2 _ _
  · ext i hi j hj
    simp only [vq, rq, polys, Vector.getElem_ofFn, at' i hi j hj]

theorem times_spec {A : Matrix} {l} (a : mldsa.ring.Matrix) (kept fresh : Slice U32) (out : alloc.vec.Vec U32) (ha : Mldsa.IsMatrix a A)
    (h : times A (nats kept.val) (nats fresh.val) = some l) (room : out.val.length < 2 ^ 31) :
    batch.times a kept fresh out ⦃ r => nats r.val = nats out.val ++ l ⦄ := by
  obtain ⟨⟨hk, hf⟩, rfl⟩ := given_eq.1 h
  have lk : kept.val.length = 768 := by simpa using hk.1
  have lf : fresh.val.length = 512 := by simpa using hf.1
  unfold batch.times
  have hx : Residues q 1280 (nats (kept.val ++ fresh.val)) :=
    ⟨by simp [lk, lf], fun y hy => by rw [nats, List.map_append] at hy; exact (List.mem_append.1 hy).elim (hk.2 y) (hf.2 y)⟩
  step*
  all_goals
    have fs : ∀ (a : Poly) (s : Slice U32), s.length = 256 → (a.from_slice s).val = s.val := fun a s h => by
      simp [Array.from_slice, show s.val.length = 256 from h]
    have five : ∀ z a b c d e : Poly, ((((((Array.repeat 5#usize z).set 0#usize a).set 1#usize b).set 2#usize c).set 3#usize d).set
        4#usize e).val = [a, b, c, d, e] := fun _ _ _ _ _ _ => by simp [Array.repeat, List.replicate]
    have e15 : s15.val = [a3.from_slice s1, a5.from_slice s4, a7.from_slice s7, a9.from_slice s10, a11.from_slice s13] := by
      rw [s15_post, to_slice_val, index_mut_back4_post, index_mut_back3_post, index_mut_back2_post, index_mut_back1_post,
        index_mut_back_post, five, to_slice_mut_back_post, to_slice_mut_back1_post, to_slice_mut_back2_post, to_slice_mut_back3_post,
        to_slice_mut_back4_post, s2_post, s5_post, s8_post, s11_post, s14_post]
    have rows := rows_facts s15.val _ (by simp [e15]) hx fun i hi => by
      have f1 := fs a3 s1 s1_post1
      have f2 := fs a5 s4 s4_post1
      have f3 := fs a7 s7 (by simp [s7_post, lk])
      have f4 := fs a9 s10 s10_post1
      have f5 := fs a11 s13 (by simp [s13_post, lf])
      rw [e15]
      interval_cases i <;> simp [f1, f2, f3, f4, f5, List.slice, List.take_append, List.drop_append, lk, lf, s1_post, s4_post, s7_post,
        s10_post, s13_post, List.take_of_length_le, List.drop_of_length_le]
  · exact rows.1
  have e : (to_slice_mut_back5 s17).val = s17.val := by
    have := s17_post2.1
    simp [to_slice_mut_back5_post, Array.from_slice, this, s16_post]
  generalize to_slice_mut_back5 s17 = o at e
  rw [flat_range, show nats kept.val ++ nats fresh.val = nats (kept.val ++ fresh.val) by simp [nats], ← rows.2, ← s17_post1, ← e]
  rw [← e] at s17_post
  have hq := Mldsa.Q_val
  have big := usize_big
  have low : profile.LOW.val = 256 * 6 := by unfold profile.LOW; rfl
  have run : batch.times_loop ⟨0#usize, profile.LOW⟩ out o ⦃ r => nats r.val = nats out.val ++
      (List.range (256 * 6)).map fun l => (-16 * ((vq o.val 6)[l / 256]!)[l % 256]!).val ⦄ := by
    unfold batch.times_loop
    refine push_loop _ _ _ _ low ?_ fun it it' y e => by simp [batch.times_loop.body, e]
    intro l it it' y hl e hy
    simp only [batch.times_loop.body, e, bind_tc_ok]
    step as ⟨i, hi⟩
    step as ⟨j, hj⟩
    step as ⟨w, hw⟩
    step as ⟨x, hx⟩
    step as ⟨c, hc⟩
    have hi6 : i.val < 6 := by omega
    have hw' : w = o.val[i.val]! := by rw [hw, getElem!_pos]
    have hxq : x.val < Fips204.q := by
      have := s17_post.2 _ hi6 j.val (by omega)
      rwa [← hw', getElem!_pos _ _ (by simp; omega), ← hx] at this
    step with Mldsa.mul_spec x c hxq (by rw [Mldsa.q_val]; omega) as ⟨m, hm, hm'⟩
    step as ⟨y', hy'⟩
    refine ⟨_, rfl, m, hy', ?_⟩
    have : ((vq o.val 6)[l.val / 256]!)[l.val % 256]! = x.val := by
      have hj' : j.val < 256 := by omega
      rw [← hi, ← hj, getElem!_pos (vq o.val 6) _ hi6, getElem!_pos (vq o.val 6)[i.val] _ hj']
      simp only [vq, rq, Vector.getElem_ofFn, ← hw', hx]
      rw [getElem!_pos]
    rw [this, ← ZMod.val_cast_of_lt hm, hm', hc, hq, mul_comm]
    rfl
  step with run as ⟨r, hr⟩
  step*

end Refine.Yedoma.Proof.Batch
