import Refine.Mldsa.Proof.Ring
import Refine.Mldsa.Proof.NttLayers
/-! # The transform, and products through it -/
namespace Refine.Mldsa
open Aeneas Aeneas.Std Aeneas.Std.WP Result mldsa Fips204 Fips204.Keccak Rust

@[step] theorem ntt_spec (a : Poly) (ha : Red a) : ring.ntt a ⦃ r => Red r ∧ rq r = ntt (rq a) ⦄ :=
  spec_mono (ntt_layers a ha) fun _ ⟨r0, r1⟩ => ⟨r0, rq_ext fun j => by rw [ntt_get, rq_get, r1]⟩
@[step] theorem intt_spec (a : Poly) (ha : Red a) : ring.intt a ⦃ r => Red r ∧ rq r = intt (rq a) ⦄ := by
  unfold ring.intt
  refine spec_bind (intt_layer a _ _ (by decide) (v := fun i => fv a i) ⟨ha, fun i => by simp [Ntt.blockEval_one]⟩) fun _ h => ?_
  iterate 6 refine spec_bind (intt_layer _ _ _ (by decide) h) fun _ h => ?_
  refine spec_bind (intt_layer _ _ _ (by decide) h) fun b ⟨b0, b1⟩ => ?_
  refine spec_bind (zeroize_u32_spec _) fun _ _ => ?_
  refine spec_mono (scale_spec b 8347681#u32 b0 (by decide)) fun r ⟨r0, r1⟩ => ⟨r0, get_ext ?_⟩
  have e := Ntt.intt_of_blocks (w := fv b) (v := (rq a).get) (c := 256) (f := 8347681)
    (fun i => by rw [rq_get]; exact b1 i) (by decide +kernel)
  rw [intt_get, ← e, r1]
  funext k
  show ((rq b).map _)[k.val] = _
  rw [Vector.getElem_map, rq, Vector.getElem_ofFn]
  simp [fv]
@[step] theorem multiply_spec (a b : Poly) (ha : Red a) (hb : Red b) :
    ring.multiply a b ⦃ r => Red r ∧ rq r = ringProduct (rq a) (rq b) ⦄ := by
  unfold ring.multiply
  step with ntt_spec as ⟨a1, a10, a11⟩
  step with ntt_spec as ⟨b1, b10, b11⟩
  step as ⟨c, c0, c1⟩
  step with zeroize_u32_spec
  step with zeroize_u32_spec
  step as ⟨r, r0, r1⟩
  exact ⟨r0, by rw [r1, c1, a11, b11, intt_multiply]⟩
@[step] theorem multiply_out_spec (a b : Poly) (ha : Red a) (hb : Red b) :
    ring.multiply_out a b ⦃ r => Red r ∧ rq r = intt (multiplyNTT (rq a) (rq b)) ⦄ := by
  unfold ring.multiply_out
  step as ⟨c, c0, c1⟩
  step as ⟨r, r0, r1⟩
  exact ⟨r0, by rw [r1, c1]⟩
theorem slice_set_get {T : Type} [Inhabited T] (s : Slice T) (i : Usize) (x : T) (j : ℕ) (h : i.val < s.val.length) :
    (s.set i x).val[j]! = if j = i.val then x else s.val[j]! := by
  simp only [Slice.set_val_eq]
  split_ifs with c
  · subst c; simp_lists
  · simp_lists
/-- The invariant of a loop that maps f over the first n polynomials of v, in place. -/
def Mapped (f : Rq → Rq) (v : Slice Poly) (k : ℕ) (s : Slice Poly) : Prop :=
  s.val.length = v.val.length ∧ (∀ j < k, Red s.val[j]! ∧ rq s.val[j]! = f (rq v.val[j]!)) ∧ ∀ j, k ≤ j → s.val[j]! = v.val[j]!
theorem Mapped.start (f : Rq → Rq) (v : Slice Poly) : Mapped f v 0 v := ⟨rfl, fun j hj => by simp at hj, fun j _ => rfl⟩
theorem Mapped.next {f : Rq → Rq} {v s : Slice Poly} {i : Usize} {a : Poly} (h : Mapped f v i.val s) (hi : i.val < v.val.length)
    (ha : Red a) (ha' : rq a = f (rq v.val[i.val]!)) : Mapped f v (i.val + 1) (s.set i a) := by
  obtain ⟨h0, h1, h2⟩ := h
  have hs : i.val < s.val.length := by omega
  refine ⟨by simp [h0], fun j hj => ?_, fun j hj => ?_⟩
  · rw [slice_set_get _ _ _ _ hs]
    by_cases c : j = i.val
    · rw [if_pos c, c]; exact ⟨ha, ha'⟩
    · rw [if_neg c]; exact h1 j (by omega)
  · rw [slice_set_get _ _ _ _ hs, if_neg (by omega), h2 j (by omega)]
theorem Mapped.last {f : Rq → Rq} {v s : Slice Poly} {n : ℕ} (h : Mapped f v n s) (hv : AllRed v.val n) :
    AllRed s.val n ∧ vq s.val n = (vq v.val n).map f ∧ SameFrom n s.val v.val := by
  obtain ⟨h0, h1, h2⟩ := h
  refine ⟨⟨by have := hv.1; omega, fun j hj => (h1 j hj).1⟩, Vector.ext fun j hj => ?_, sameFrom_of h0 fun j hj _ => h2 j hj⟩
  simp only [vq, Vector.getElem_ofFn, Vector.getElem_map]
  exact (h1 j hj).2

@[step] theorem vector_ntt_spec (v : Slice Poly) (n : Usize) (hv : AllRed v.val n.val) :
    ring.vector_ntt v n ⦃ r => AllRed r.val n.val ∧ vq r.val n.val = (vq v.val n.val).map ntt ∧ SameFrom n.val r.val v.val ⦄ := by
  unfold ring.vector_ntt ring.vector_ntt_loop
  refine index_loop _ (Mapped ntt v) _ _ _ _ (by simp) (Mapped.start ntt v) ?_ ?_
  · intro i it it' s hi en h
    have hl : i.val < s.val.length := by have := h.1; have := hv.1; omega
    unfold ring.vector_ntt_loop.body
    simp only [en, bind_tc_ok]
    step as ⟨a, back, a0, b0⟩
    have ha : Red a := by rw [a0, ← getElem!_pos, h.2.2 _ le_rfl]; exact hv.2 _ hi
    step with ntt_spec as ⟨a1, a10, a11⟩
    refine ⟨_, rfl, ?_⟩
    rw [b0]
    refine h.next (by have := hv.1; omega) a10 ?_
    rw [a11, a0, ← getElem!_pos, h.2.2 _ le_rfl]
  · intro it it' s en h
    unfold ring.vector_ntt_loop.body
    simp only [en, bind_tc_ok]
    exact ⟨_, rfl, h.last hv⟩
@[step] theorem vector_intt_spec (v : Slice Poly) (n : Usize) (hv : AllRed v.val n.val) :
    ring.vector_intt v n ⦃ r => AllRed r.val n.val ∧ vq r.val n.val = (vq v.val n.val).map intt ∧ SameFrom n.val r.val v.val ⦄ := by
  unfold ring.vector_intt ring.vector_intt_loop
  refine index_loop _ (Mapped intt v) _ _ _ _ (by simp) (Mapped.start intt v) ?_ ?_
  · intro i it it' s hi en h
    have hl : i.val < s.val.length := by have := h.1; have := hv.1; omega
    unfold ring.vector_intt_loop.body
    simp only [en, bind_tc_ok]
    step as ⟨a, back, a0, b0⟩
    have ha : Red a := by rw [a0, ← getElem!_pos, h.2.2 _ le_rfl]; exact hv.2 _ hi
    step with intt_spec as ⟨a1, a10, a11⟩
    refine ⟨_, rfl, ?_⟩
    rw [b0]
    refine h.next (by have := hv.1; omega) a10 ?_
    rw [a11, a0, ← getElem!_pos, h.2.2 _ le_rfl]
  · intro it it' s en h
    unfold ring.vector_intt_loop.body
    simp only [en, bind_tc_ok]
    exact ⟨_, rfl, h.last hv⟩
/-- The loop of times copies the first l polynomials of v. -/
theorem copy_rows_spec (v : Slice Poly) (l : Usize) (hat : Array Poly 7#usize) (hl : l.val ≤ 7) (hv : l.val ≤ v.val.length) :
    ring.Matrix.times_loop { start := 0#usize, «end» := l } v hat ⦃ r => ∀ j < l.val, r.val[j]! = v.val[j]! ⦄ := by
  refine spec_mono (fill_loop _ (fun j x => x = v.val[j]!) 0#usize l hat (by simp) (by simpa using hl) ?_ ?_)
    fun r h j hj => h.1 j (by simp) hj
  · intro i it it' x _ hi en _ _
    unfold ring.Matrix.times_loop.body
    simp only [en, bind_tc_ok]
    step as ⟨y, hy⟩
    step as ⟨z, hz⟩
    rw [hz, hy, getElem!_pos]
  · intro it it' x en
    unfold ring.Matrix.times_loop.body
    simp only [en, bind_tc_ok]
    simp
@[step] theorem times_spec {k l : ℕ} (m : ring.Matrix) (A : Vector (Vector Rq l) k) (v out : Slice Poly)
    (hm : IsMatrix m A) (hv : AllRed v.val l) (ho : k ≤ out.val.length) :
    ring.Matrix.times m v out ⦃ r => AllRed r.val k ∧ vq r.val k = (matrixVectorNTT A ((vq v.val l).map ntt)).map intt ∧
      SameFrom k r.val out.val ⦄ := by
  unfold ring.Matrix.times
  have ⟨hk, hl, hk8, hl7, hrows⟩ := hm
  subst hk hl
  have hlv := hv.1
  apply spec_bind (copy_rows_spec v m.l _ hl7 hlv)
  intro hat1 h1
  step as ⟨s, back, s0, b0⟩
  have hs : AllRed s.val m.l.val := by
    rw [s0]
    exact ⟨by have := hat1.property; simp at this ⊢; omega, fun j hj => by rw [h1 j hj]; exact hv.2 j hj⟩
  have hvs : vq s.val m.l.val = vq v.val m.l.val := by
    rw [s0]; exact Vector.ext fun j hj => by simp only [vq, Vector.getElem_ofFn]; rw [h1 j hj]
  step with vector_ntt_spec as ⟨s1, s10, s11, s12⟩
  step as ⟨s2, e2⟩
  have hs2 : s2.val = s1.val := by rw [e2, b0, to_slice_val, Array.from_slice_val _ _ (by rw [s12.1, s0]; simp)]
  have h2 : AllRed s2.val m.l.val := by rw [hs2]; exact s10
  apply spec_bind (times_ntt_spec m A s2 out hm h2 ho)
  rintro o1 ⟨o10, o11, o12⟩
  refine spec_bind (zeroize_polys_spec _) fun _ _ => ?_
  apply spec_mono (vector_intt_spec o1 m.k o10)
  rintro r ⟨r0, r1, r2⟩
  exact ⟨r0, by rw [r1, o11, hs2, s11, hvs], r2.trans o12⟩

end Refine.Mldsa
