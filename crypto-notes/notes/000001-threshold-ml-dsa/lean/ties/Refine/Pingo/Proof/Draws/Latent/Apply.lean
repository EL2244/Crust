import Refine.Pingo.Proof.Draws.Latent.Math
import Refine.Pingo.Proof.Draws.Wide
import Refine.Pingo.Proof.Rows
import Refine.Glaze.Proof.Rotation.Loops
/-! # The rotation of a direction -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Refine.Glaze (Runs firstKept draws retry)
open _root_.Pingo.Squares (Vectors horner variance)
open _root_.Pingo.Relation (spin adjoint)
namespace La
open Finset Glaze.Fx
open Refine.Glaze.Rotation (bmod_small shl128)

def place (t : ℕ) : ℕ := t * (515 - t) / 2
theorem place_succ : ∀ t < 257, place (t + 1) = place t + (257 - t) ∧ place (t + 1) ≤ 33153 := by decide +kernel
theorem start_spec (t : Usize) (h : t.val ≤ 257) : latent.rotation.start t ⦃ r => r.val = place t.val ⦄ := by
  unfold latent.rotation.start
  have := DIM_val
  have big := @usize_big
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  step as ⟨c, hc⟩
  have : t.val * c.val ≤ 257 * 515 := Nat.mul_le_mul h (by omega)
  step as ⟨d, hd⟩
  step as ⟨e, he⟩
  rw [he, hd, place]; congr 2; omega
/-- A list of words holds the values y. -/
def Has (z : List I128) (y : Fin 257 → ℤ) : Prop := z.length = 257 ∧ ∀ i : Fin 257, (z[i.val]!).val = y i
theorem are_iff {n : ℕ} {z : List I128} {y : Fin n → ℤ} : IntsAre z y ↔ z.length = n ∧ ∀ i : Fin n, (z[i.val]!).val = y i := by
  constructor
  · intro h
    have l : z.length = n := by simpa [ints] using congrArg List.length h
    refine ⟨l, fun i => ?_⟩
    have := congrArg (·[i.val]!) h
    simpa [ints, getElem!_pos, l, i.2] using this
  · rintro ⟨h1, h2⟩
    refine List.ext_getElem (by simp [ints, h1]) fun i _ hi => ?_
    have hi : i < n := by simpa using hi
    have := h2 ⟨i, hi⟩
    rw [getElem!_pos _ _ (by rw [h1]; exact hi)] at this
    simpa [ints] using this
theorem Has.of {z y} (h : IntsAre z y) : Has z y := are_iff.1 h
theorem Has.are {z y} (h : Has z y) : IntsAre z y := are_iff.2 h
theorem set_at (z : List I128) (k j : ℕ) (v : I128) (h : k < z.length) : (z.set k v)[j]! = if j = k then v else z[j]! := by
  split
  · subst j; simp [h]
  · simp only [List.getElem!_eq_getElem?_getD]; rw [List.getElem?_set_ne (by omega)]

variable {r : latent.rotation.Rotation} {T : Vectors} (h : IsRotation r T)
include h
theorem reflection_spec (t : Usize) (ht : t.val < 257) : latent.rotation.Rotation.reflection r t ⦃ v => v.length = 257 - t.val ∧
    ∀ i : Fin 257, t.val ≤ i.val → (v.val[i.val - t.val]!).val = T.mirror ⟨t.val, ht⟩ i ⦄ := by
  obtain ⟨-, -, -, h4, h5⟩ := h
  obtain ⟨p1, p2⟩ := place_succ t.val ht
  have big := @usize_big
  unfold latent.rotation.Rotation.reflection
  step with start_spec t ht.le as ⟨a, ha⟩
  step as ⟨b, hb⟩
  step with start_spec b (by omega) as ⟨c, hc⟩
  rw [hb] at hc
  step as ⟨v, v1, v2⟩
  refine ⟨by scalar_tac, fun i hi => ?_⟩
  rw [← h5 ⟨t.val, ht⟩ i hi, v1, List.getElem!_slice _ _ _ _ (by have := i.2; scalar_tac), ha]; rfl

omit h in
theorem dot_loop (z : alloc.vec.Vec I128) (y) (hz : Has z.val y) (t : Usize) (ht : t.val < 257) (v : Slice I64) (w : Fin 257 → ℤ)
    (lv : v.length = 257 - t.val) (hv : ∀ i : Fin 257, t.val ≤ i.val → (v.val[i.val - t.val]!).val = w i) (w0 : ∀ i : Fin 257, i.val < t.val → w i = 0)
    (small : |∑ j, w j * y j| < 2 ^ 127) :
    latent.rotation.Rotation.apply_loop1_loop0 ⟨0#usize, v.len⟩ z t v 0#i128 ⦃ d => d.val = ∑ j, w j * y j ⦄ := by
  have big := @usize_big
  unfold latent.rotation.Rotation.apply_loop1_loop0
  refine index_loop _ (fun k (d : I128) => d.val = Int.bmod (∑ j : Fin 257 with j.val < t.val + k, w j * y j) (2 ^ 128)) _ _ _ _ (by simp) ?_ ?_ ?_
  · rw [sum_eq_zero fun j hj => by rw [w0 j (by simpa using hj), zero_mul]]; rfl
  · intro i it it' d hi e hd
    have hi : i.val < 257 - t.val := by simpa [lv] using hi
    have := hz.1
    simp only [latent.rotation.Rotation.apply_loop1_loop0.body, e, bind_tc_ok, lift]
    step as ⟨a, ha⟩
    step as ⟨k, hk⟩
    step as ⟨b, hb⟩
    refine ⟨_, rfl, ?_⟩
    let j : Fin 257 := ⟨t.val + i.val, by omega⟩
    have va : (IScalar.cast .I128 a).val = w j := by
      rw [← hv j (by simp [j]), show j.val - t.val = i.val by simp [j], getElem!_pos _ _ (by scalar_tac), ← ha]; simp
    have vb : b.val = y j := by rw [← hz.2 j, hb, getElem!_pos _ _ (by simp only [j]; omega)]; simp [j, hk]
    have s : (univ.filter fun x : Fin 257 => x.val < t.val + (i.val + 1)) = insert j (univ.filter fun x : Fin 257 => x.val < t.val + i.val) := by
      ext x; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff, j]; omega
    rw [core.num.I128.wrapping_add_val_eq, core.num.I128.wrapping_mul_val_eq, va, vb, hd, s, sum_insert (by simp [j])]
    simp only [Int.bmod_add_bmod, Int.add_bmod_bmod, add_comm]
  · intro it it' d e hd
    simp only [latent.rotation.Rotation.apply_loop1_loop0.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [hd, filter_true_of_mem fun j _ => by have := j.2; simp only [Slice.len_val, lv]; omega]
    exact bmod128 small

omit h in
theorem move_loop (z : alloc.vec.Vec I128) (y) (hz : Has z.val y) (t : Usize) (ht : t.val < 257) (v : Slice I64) (w : Fin 257 → ℤ)
    (lv : v.length = 257 - t.val) (hv : ∀ i : Fin 257, t.val ≤ i.val → (v.val[i.val - t.val]!).val = w i) (w0 : ∀ i : Fin 257, i.val < t.val → w i = 0)
    (A : I128) (b1 : ∀ i, |A.val * w i| ≤ 2 ^ 122) (b2 : ∀ i, |y i| ≤ 2 ^ 81) :
    latent.rotation.Rotation.apply_loop1_loop1 ⟨0#usize, v.len⟩ z t v A ⦃ r => Has r.val fun i => y i - (A.val * w i + 2 ^ 39) / 2 ^ 40 ⦄ := by
  have big := @usize_big
  unfold latent.rotation.Rotation.apply_loop1_loop1
  refine index_loop _ (fun k (x : alloc.vec.Vec I128) => Has x.val fun i => if i.val < t.val + k then y i - (A.val * w i + 2 ^ 39) / 2 ^ 40 else y i)
    _ _ _ _ (by simp) ⟨hz.1, fun i => ?_⟩ ?_ ?_
  · rw [hz.2 i]; dsimp only; split
    · rw [w0 i (by simpa using ‹_›)]; simp
    · rfl
  · intro i it it' x hi e hx
    have hi : i.val < 257 - t.val := by simpa [lv] using hi
    have := hx.1
    simp only [latent.rotation.Rotation.apply_loop1_loop1.body, e, bind_tc_ok, lift]
    step as ⟨k, hk⟩
    step as ⟨b, hb⟩
    step as ⟨a, ha⟩
    step as ⟨c, hc⟩
    step as ⟨s, hs⟩
    step as ⟨k', hk'⟩
    step as ⟨_, back, _, hback⟩
    refine ⟨_, rfl, by simp [hback, this], fun n => ?_⟩
    let j : Fin 257 := ⟨t.val + i.val, by omega⟩
    have va : (IScalar.cast .I128 a).val = w j := by
      rw [← hv j (by simp [j]), show j.val - t.val = i.val by simp [j], getElem!_pos _ _ (by scalar_tac), ← ha]; simp
    have vb : b.val = y j := by
      have := hx.2 j
      dsimp only at this
      rw [if_neg (by simp [j])] at this
      rw [← this, hb, getElem!_pos _ _ (by simp only [j]; omega)]; simp [j, hk]
    have vc : c.val = 2 ^ 39 := by rw [hc, size128i]; decide
    have m1 := abs_le.1 (b1 j); have m2 := abs_le.1 (b2 j)
    rw [core.num.I128.wrapping_add_val_eq, core.num.I128.wrapping_mul_val_eq, va, vc, bmod128 (x := A.val * w j) (by rw [abs_lt]; omega),
      bmod128 (by rw [abs_lt]; omega), Int.shiftRight_eq_div_pow] at hs
    rw [hback, alloc.vec.Vec.set_val_eq, set_at _ _ _ _ (by omega)]
    dsimp only
    by_cases c : n.val = k'.val
    · have : n = j := Fin.ext (by simp only [j]; omega)
      subst this
      rw [if_pos c, if_pos (by simp only [j]; omega), core.num.I128.wrapping_sub_val_eq, vb, hs]
      exact bmod128 (by rw [abs_lt]; push_cast; omega)
    · rw [if_neg c, hx.2 n]
      exact if_congr (by omega) rfl rfl
  · intro it it' x e hx
    simp only [latent.rotation.Rotation.apply_loop1_loop1.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, hx.1, fun i => ?_⟩
    rw [hx.2 i]
    exact if_pos (by have := i.2; simp only [Slice.len_val, lv]; omega)

theorem apply_spec (y : Slice I128) (hat) (hy : Has y.val hat) (hh : ∑ t, hat t ^ 2 ≤ (2 ^ 80 + 18) ^ 2) :
    latent.rotation.Rotation.apply r y ⦃ z => Has z.val (T.turned hat) ⦄ := by
  have big := @usize_big
  have D := DIM_val
  have sqs := Has.of h.2.2.1
  unfold latent.rotation.Rotation.apply
  have one : latent.rotation.Rotation.apply_loop0 ⟨0#usize, params.DIM⟩ r y (alloc.vec.Vec.with_capacity I128 params.DIM) ⦃ r' z =>
      r' = r ∧ Has z.val (after T hat []) ⦄ := by
    unfold latent.rotation.Rotation.apply_loop0
    refine index_loop _ (fun k (z : alloc.vec.Vec I128) => z.val.length = k ∧ ∀ i : Fin 257, i.val < k → (z.val[i.val]!).val = -T.sign i * hat i)
      _ _ _ _ (by simp) ⟨rfl, by simp⟩ ?_ ?_
    · intro i it it' z hi e ⟨z1, z2⟩
      have hi : i.val < 257 := by omega
      obtain ⟨p1, p2⟩ := place_succ i.val hi
      have := hy.1; have : 33153 ≤ r.vectors.val.length := h.2.2.2.1
      let j : Fin 257 := ⟨i.val, hi⟩
      have m := abs_le.1 (entry_le (by positivity) hh j)
      have sg := mirror_sign h.1 j
      have s2 : T.sign j = 1 ∨ T.sign j = -1 := by unfold Vectors.sign; split <;> simp
      have push (u : I128) (hu : u.val = -T.sign j * hat j) (z' : alloc.vec.Vec I128) (e : z'.val = z.val ++ [u]) :
          z'.val.length = i.val + 1 ∧ ∀ n : Fin 257, n.val < i.val + 1 → (z'.val[n.val]!).val = -T.sign n * hat n := by
        refine ⟨by simp [e, z1], fun n hn => ?_⟩
        rw [e]
        by_cases c : n.val < i.val
        · rw [← z2 n c, List.getElem!_append_left _ _ _ (by omega)]
        · have : n = j := Fin.ext (by simp only [j]; omega)
          subst this
          rw [List.getElem!_append_right _ _ _ (by simp only [j]; omega), ← hu]; simp [j, z1]
      simp only [latent.rotation.Rotation.apply_loop0.body, e, bind_tc_ok]
      step with start_spec i hi.le as ⟨a, ha⟩
      step as ⟨v, hv⟩
      have vv : v.val = T.mirror j j := by
        rw [← h.2.2.2.2 j j le_rfl, hv, getElem!_pos _ _ (by simp only [j]; unfold place at *; omega)]; simp [j, ha, place]
      have vy : (y.val[i.val]'(by omega)).val = hat j := by rw [← hy.2 j, getElem!_pos _ _ (by simp only [j]; omega)]
      split
      · step as ⟨b, hb⟩
        step as ⟨c, hc⟩
        step as ⟨z', hz'⟩
        exact ⟨_, rfl, push c (by rw [hc, hb, vy, sg.1 (by scalar_tac)]; ring) z' hz'⟩
      · step as ⟨b, hb⟩
        step as ⟨z', hz'⟩
        refine ⟨_, rfl, push b ?_ z' hz'⟩
        rw [hb, vy, s2.resolve_left fun c => by have := sg.2 c; scalar_tac]; ring
    · intro it it' z e ⟨z1, z2⟩
      simp only [latent.rotation.Rotation.apply_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, rfl, by omega, fun i => z2 i (by have := i.2; omega)⟩
  step with one as ⟨r', z, e1, hz⟩
  subst e1
  simp only [core.iter.traits.iterator.Iterator.rev.trait_default, core.iter.traits.iterator.Iterator.rev.default, bind_tc_ok]
  unfold latent.rotation.Rotation.apply_loop1
  refine Glaze.Rotation.down_loop _ (fun k (x : alloc.vec.Vec I128) => Has x.val (after T hat ((List.finRange 257).drop k))) _ _ _
    (by rwa [D, List.drop_eq_nil_of_le (by simp)]) ?_ ?_
  · intro t it it' x ht e hx
    have ht : t.val < 257 := by omega
    have n := after_sq h.2.1 hh ((List.finRange 257).drop (t.val + 1)) (by rw [List.length_drop, List.length_finRange]; omega)
    have dr : (List.finRange 257).drop t.val = ⟨t.val, ht⟩ :: (List.finRange 257).drop (t.val + 1) := by
      rw [List.drop_eq_getElem_cons (by simpa using ht)]; simp
    rw [dr, show ∀ a l, after T hat (a :: l) = reflect T a (after T hat l) from fun _ _ => rfl]
    generalize after T hat _ = y at n hx
    have n' : ∑ i, y i ^ 2 ≤ (2 ^ 81) ^ 2 := n.trans (by norm_num)
    obtain ⟨s1, s2, s3⟩ := step_sizes h.1 h.2.1 ⟨t.val, ht⟩ n'
    have pos := mirror_pos h.1 ⟨t.val, ht⟩
    have low (i : Fin 257) (hi : i.val < t.val) : T.mirror ⟨t.val, ht⟩ i = 0 := T.mirror_low (by simpa [Fin.le_def] using hi)
    have := sqs.1
    simp only [latent.rotation.Rotation.apply_loop1.body, e, bind_tc_ok, lift]
    step with reflection_spec h t ht as ⟨v, v1, v2⟩
    step with dot_loop x y hx t ht v _ v1 v2 low (s1.trans_lt (by norm_num)) as ⟨d, hd⟩
    step as ⟨c, hc⟩
    step as ⟨q, hq⟩
    have vc : c.val = 2 ^ 40 := by rw [hc, size128i]; decide
    have vq : q.val = ∑ j, T.mirror ⟨t.val, ht⟩ j ^ 2 := by
      refine Eq.trans ?_ (sqs.2 ⟨t.val, ht⟩)
      rw [hq, getElem!_pos _ _ (by simp only; omega)]
    have v2' : (core.num.I128.wrapping_add d d).val * c.val = 2 ^ 41 * ∑ j, T.mirror ⟨t.val, ht⟩ j * y j := by
      have := abs_le.1 s1
      rw [core.num.I128.wrapping_add_val_eq, hd,
        bmod128 (by rw [abs_lt]; omega), vc]; ring
    step with Glaze.mul_div_spec _ c q (by omega) (by rw [v2', vq]; exact s2.trans_lt (by norm_num)) as ⟨A, hA⟩
    rw [v2', vq] at hA
    step with move_loop x y hx t ht v _ v1 v2 low A (by rw [hA]; exact s3) (entry_le (by positivity) n') as ⟨x', hx'⟩
    exact ⟨_, rfl, by rw [hA] at hx'; exact hx'⟩
  · intro it it' x e hx
    simp only [latent.rotation.Rotation.apply_loop1.body, e, bind_tc_ok]
    rw [List.drop_zero, ← turned_eq] at hx
    exact (spec_ok _).2 ⟨_, rfl, hx⟩
end La

end Refine.Pingo
