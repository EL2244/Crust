import Refine.SeedEngine.Proof.Ring.Cross1
/-! # The 256 entries of one place -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngine.Polys.Ring
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine Refine.SeedEngine.Proof _root_.SeedEngine
open Finset hiding fold
open seed_engine.program hiding Ring Unit
open Refine.SeedEngine.Batch.Check (upto)
variable {W R : Type} [CommRing R] {I : lam.Word W} {φ : W → R} {x : R}
open Refine.SeedEngine.Batch.Check.Proof (upto_le)

theorem coefficients_spec (u : Slice (Poly W)) (a : Usize) (ha : a.val < 256) (vs : Slice W) (h : vs.val.length ≤ u.val.length) :
    check.ring.coefficients I u a vs ⦃ r => r.val.length = vs.val.length ∧ ∀ j < vs.val.length, rd φ r.val j = rd (cell φ a.val) u.val j ⦄ := by
  unfold check.ring.coefficients check.ring.coefficients_loop
  refine index_loop _ (fun k (r : Slice W) => r.val.length = vs.val.length ∧ ∀ j < k, rd φ r.val j = rd (cell φ a.val) u.val j) _ _ _ _
    (by simp) ⟨rfl, fun _ h => by simp at h⟩ ?_ ?_
  · rintro k it it' r hk e ⟨lr, g⟩
    have hk : k.val < vs.val.length := by simpa using hk
    simp only [check.ring.coefficients_loop.body, e, bind_tc_ok]
    refine spec_bind (slice_at u k (by omega)) fun p hp => spec_bind (array_at p a ha) fun t ht => ?_
    refine spec_bind (slice_put r k t (by omega)) fun s es => (spec_ok _).2 ⟨_, rfl, by rw [es]; simpa using lr, fun j hj => ?_⟩
    rw [es, rd_set]
    split
    · next c => rw [c.1, hp.rd, cell, ht.rd]
    · next c => exact g j (by omega)
  · rintro it it' r e g
    simp only [check.ring.coefficients_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using g⟩

/-- new is old and then the first K values of g. -/
def Grown (f : Poly W → R) (old new : List (Poly W)) (K : ℕ) (g : ℕ → R) : Prop :=
  new.length = old.length + K ∧ (∀ k < old.length, rd f new k = rd f old k) ∧ ∀ a < K, rd f new (old.length + a) = g a
theorem Grown.push {f : Poly W → R} {old new K g} (h : Grown f old new K g) {p} (hp : f p = g K) : Grown f old (new ++ [p]) (K + 1) g := by
  refine ⟨by simp [h.1, Nat.add_assoc], fun k hk => ?_, fun a ha => ?_⟩
  · rw [rd_push, if_neg (by have := h.1; omega), h.2.1 k hk]
  · rw [rd_push, h.1]
    split
    · rw [hp, show a = K by omega]
    · exact h.2.2 a (by omega)

variable (w64' : Words64) (L : Laws I φ)
include w64' L

theorem rights_spec (y plain : Slice (Poly W)) (vs : Slice W) (h1 : vs.val.length ≤ y.val.length) (h2 : vs.val.length ≤ plain.val.length)
    (out : alloc.vec.Vec (Poly W)) (ho : out.val.length < 2 ^ 62) : check.ring.rights I y plain vs out ⦃ vs' r => vs'.val.length = vs.val.length ∧
      Grown (ev φ x) out.val r.val 256 fun a => ∑ j ∈ range vs.val.length, rd (cell φ a) y.val j * rd (ev φ x) plain.val j ⦄ := by
  unfold check.ring.rights check.ring.rights_loop
  refine index_loop _ (fun K (r : Slice W × alloc.vec.Vec (Poly W)) => r.1.val.length = vs.val.length ∧
    Grown (ev φ x) out.val r.2.val K fun a => ∑ j ∈ range vs.val.length, rd (cell φ a) y.val j * rd (ev φ x) plain.val j) _ _ _ _
    (by simp) ⟨rfl, rfl, fun _ _ => rfl, fun _ h => by simp at h⟩ ?_ ?_
  · rintro a it it' ⟨t, r⟩ ha e ⟨lt, g⟩
    dsimp only at lt g
    have ha : a.val < 256 := ha
    simp only [check.ring.rights_loop.body, e, bind_tc_ok]
    refine spec_bind (coefficients_spec (φ := φ) y a ha t (by omega)) fun t1 ⟨l1, c1⟩ => ?_
    refine spec_bind (combine_spec L plain t1 (by omega)) fun p hp => spec_bind (push_ok w64' r p (by have := g.1; omega)) fun r1 e1 => ?_
    refine (spec_ok _).2 ⟨_, rfl, l1.trans lt, e1 ▸ g.push ?_⟩
    rw [ev_combine hp, l1, lt]
    exact sum_congr rfl fun j hj => by rw [c1 j (by have := mem_range.1 hj; omega)]
  · rintro it it' ⟨t, r⟩ e g
    simp only [check.ring.rights_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, g⟩

theorem lefts_spec (root : modulusK x = 0) (u weighed : Slice (Poly W)) (vs : Slice W) (h1 : vs.val.length ≤ u.val.length)
    (h2 : vs.val.length ≤ weighed.val.length) (wide : Array W 512#usize) (out : alloc.vec.Vec (Poly W)) (ho : out.val.length < 2 ^ 62) :
    check.ring.lefts I u weighed vs wide out ⦃ vs' _ r => vs'.val.length = vs.val.length ∧
      Grown (ev φ x) out.val r.val 256 fun a => x ^ a * ∑ j ∈ range vs.val.length, rd (cell φ a) u.val j * rd (ev φ x) weighed.val j ⦄ := by
  unfold check.ring.lefts check.ring.lefts_loop
  refine index_loop _ (fun K (r : Slice W × Array W 512#usize × alloc.vec.Vec (Poly W)) => r.1.val.length = vs.val.length ∧
    Grown (ev φ x) out.val r.2.2.val K fun a => x ^ a * ∑ j ∈ range vs.val.length, rd (cell φ a) u.val j * rd (ev φ x) weighed.val j) _ _ _ _
    (by simp) ⟨rfl, rfl, fun _ _ => rfl, fun _ h => by simp at h⟩ ?_ ?_
  · rintro a it it' ⟨t, wide, r⟩ ha e ⟨lt, g⟩
    dsimp only at lt g
    have ha : a.val < 256 := ha
    simp only [check.ring.lefts_loop.body, e, bind_tc_ok]
    refine spec_bind (coefficients_spec (φ := φ) u a ha t (by omega)) fun t1 ⟨l1, c1⟩ => spec_bind L.zero fun d hd => ?_
    refine spec_bind (add_ok w64' a 256#usize (by simp; omega)) fun i ei => ?_
    have ei : i.val = a.val + 256 := by simpa using ei
    have : Inhabited W := ⟨d⟩
    refine spec_bind (Array.index_mut_SliceIndexRangeUsizeSlice.step _ ⟨a, i⟩ (by scalar_tac) (by scalar_tac)) ?_
    rintro ⟨s, back⟩ ⟨-, ls, hb⟩
    have ls : s.val.length = 256 := by have : s.val.length = i.val - a.val := ls; omega
    refine spec_bind (combine_spec L weighed t1 (by omega)) fun p hp => ?_
    have lp : p.val.length = 256 := len_array p
    simp only [lift, bind_tc_ok]
    refine spec_bind (copy_spec _ s p.to_slice (by rw [to_slice_val, ls, lp])) fun s2 e2 => spec_bind (reduce_spec L root _) fun q hq => ?_
    refine spec_bind (push_ok w64' r q (by have := g.1; omega)) fun r1 e1 => (spec_ok _).2 ⟨_, rfl, l1.trans lt, e1 ▸ g.push ?_⟩
    have lw : (Array.repeat 512#usize d).val = List.replicate (512#usize).val d := Array.repeat_val ..
    rw [hq, ev_congr (f := fun j => if a.val ≤ j ∧ j < a.val + 256 then rd φ p.val (j - a.val) else 0) fun j _ => by
      rw [hb, e2, to_slice_val, lw, rd_setSlice _ _ _ _ (by rw [lp, List.length_replicate]; exact (by omega : a.val + 256 ≤ 512)), lp, rd_replicate _ hd],
      sm_window _ (show a.val + 256 ≤ (512#usize).val from (by omega : a.val + 256 ≤ 512))]
    refine congrArg _ ((ev_combine hp).trans ?_)
    rw [l1, lt]
    exact sum_congr rfl fun j hj => by rw [c1 j (by have := mem_range.1 hj; omega)]
  · rintro it it' ⟨t, wide, r⟩ e g
    simp only [check.ring.lefts_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, g⟩

theorem weigh_spec (root : modulusK x = 0) {m K : ℕ} (h0 : 0 < m) (es : Slice check.Entry) (ws plain : Slice (Poly W)) (hl : es.val.length < 2 ^ 40)
    (he : ∀ e ∈ es.val, e.weight.val < ws.val.length) (M i : Usize) (hM : M.val = m) (hK : ∀ k < K, k * upto es.val.length 8 + i.val < es.val.length)
    (out : Slice (Poly W)) (ho : out.val.length = m * K) (hp : m * K ≤ plain.val.length) :
    check.ring.weigh I es ws plain (M, i) out ⦃ r => r.val.length = m * K ∧ ∀ j < m * K, rd (ev φ x) r.val j =
      rd (ev φ x) plain.val j * weightAt (rd (ev φ x) ws.val) es.val (j / m * upto es.val.length 8 + i.val) ⦄ := by
  unfold check.ring.weigh
  refine spec_bind (ceil_ok _ 8#usize (by simp)) fun size e1 => ?_
  have e1 : size.val = upto es.val.length 8 := by simpa [upto] using e1
  unfold check.ring.weigh_loop
  refine index_loop _ (fun k (r : Slice (Poly W)) => r.val.length = m * K ∧ ∀ j < k, rd (ev φ x) r.val j =
      rd (ev φ x) plain.val j * weightAt (rd (ev φ x) ws.val) es.val (j / m * upto es.val.length 8 + i.val)) _ _ _ _
    (by simp) ⟨ho, fun _ h => by simp at h⟩ ?_ ?_
  · rintro j it it' r hj e ⟨lr, g⟩
    have hj : j.val < m * K := by simpa [ho] using hj
    have lt := hK (j.val / m) (Nat.div_lt_of_lt_mul hj)
    simp only [check.ring.weigh_loop.body, e, bind_tc_ok]
    refine spec_bind (slice_at plain j (by omega)) fun a ha => spec_bind (div_ok j M (by omega)) fun i1 f1 => ?_
    rw [hM] at f1
    refine spec_bind (mul_ok w64' i1 size (by rw [f1, e1]; omega)) fun i2 f2 => spec_bind (add_ok w64' i2 i (by rw [f2, f1, e1]; omega)) fun i3 f3 => ?_
    rw [f2, f1, e1] at f3
    refine spec_bind (slice_at es i3 (by omega)) fun en hen => spec_bind (slice_at ws en.weight (he en hen.mem)) fun a1 h1 => ?_
    refine spec_bind (times_spec L root a a1) fun a2 h2 => spec_bind (slice_put r j a2 (by omega)) fun s es' => ?_
    refine (spec_ok _).2 ⟨_, rfl, by rw [es']; simpa using lr, fun k hk => ?_⟩
    rw [es', rd_set]
    split
    · next c => rw [c.1, h2, ← f3, weightAt, hen.rd, ha.rd, h1.rd]
    · next c => exact g k (by omega)
  · rintro it it' r e g
    simp only [check.ring.weigh_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa [ho] using g⟩

end Refine.SeedEngine.Polys.Ring
