import Refine.SeedEngine.Proof.Ring.Cross
import Refine.SeedEngine.Proof.Ring.Spread1
import Refine.SeedEngine.Proof.Ring.Star
/-! # The entries of the groups at a coin -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngine.Polys.Ring
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine Refine.SeedEngine.Proof _root_.SeedEngine
open Finset hiding fold
open seed_engine.program hiding Ring Unit
open Refine.SeedEngine.Batch.Check (upto)
variable {W R : Type} [CommRing R] {I : lam.Word W} {φ : W → R} {x : R}
open Refine.SeedEngine.Batch.Check.Proof (upto_le)

theorem Grown.upto {f : Poly W → R} {old new : List (Poly W)} {g t : ℕ → R} {i : ℕ} (h : Grown f old new 256 g) (hl : old.length = 256 * i)
    (h1 : ∀ k < 256 * i, rd f old k = t k) (h2 : ∀ a < 256, g a = t (i * 256 + a)) :
    new.length = 256 * (i + 1) ∧ ∀ k < 256 * (i + 1), rd f new k = t k := by
  refine ⟨by have := h.1; omega, fun k hk => ?_⟩
  by_cases c : k < 256 * i
  · rw [h.2.1 k (by omega), h1 k c]
  · obtain ⟨a, rfl⟩ : ∃ a, k = old.length + a := ⟨k - old.length, by omega⟩
    rw [h.2.2 a (by omega), h2 a (by omega), hl, Nat.mul_comm]

variable (w64' : Words64) (L : Laws I φ) (root : modulusK x = 0)
include w64' L root

theorem spread_out_spec {z : R} {m : ℕ} (c : check.ring.Side W) (hp : Powers φ x z m c.e c.powers.val) (s : store.Store) (cnt : ℕ → ℕ)
    (h0 : c.entries.val ≠ []) (hl : c.entries.val.length < 2 ^ 40) (he : ∀ e ∈ c.entries.val, Named s m cnt c.weights.val.length e)
    (a : Slice (Poly W)) (ha : a.val.length = 8) (u v : alloc.vec.Vec (Poly W)) (hu : u.val = []) (hv : v.val = []) :
    check.ring.Side.spread_out I c s a u v ⦃ u' v' => let B := 256 * upto c.entries.val.length 8
      u'.val.length = B ∧ v'.val.length = B ∧ ∀ k < B,
        rd (ev φ x) u'.val k = ∑ j ∈ range 8, rd (ev φ x) a.val j * leftAt x (rd (ev φ x) c.weights.val) (pts z m cnt s) c.entries.val (j * B + k) ∧
        rd (ev φ x) v'.val k = ∑ j ∈ range 8, rd (ev φ x) a.val j * rightAt (pts z m cnt s) c.entries.val (j * B + k) ⦄ := by
  have hm : 2 ≤ m ∧ m ≤ 8 := by rcases hp.small.1 with h | h | h <;> omega
  have em := hp.small.2.1
  have sz := upto_le c.entries.val.length (b := 8) (by norm_num)
  have eight : (8#usize * c.e.m : Result Usize) ⦃ r => r.val = 8 * m ⦄ :=
    spec_mono (mul_ok w64' 8#usize _ (by simp; omega)) fun r h => by simpa [em] using h
  unfold check.ring.Side.spread_out
  refine spec_bind (ceil_ok _ 8#usize (by simp)) fun size e1 => ?_
  have e1 : size.val = upto c.entries.val.length 8 := by simpa [upto] using e1
  refine spec_bind (zero_spec L) fun a0 z0 => spec_bind eight fun i1 f1 => zeros_ok L i1 (fun p lp _ => ?_) a0 z0
  refine spec_bind (zero_spec L) fun a1 z1 => spec_bind eight fun i2 f2 => zeros_ok L i2 (fun q lq _ => ?_) a1 z1
  refine spec_bind (by_powers_spec w64' L root a c.powers.deref 8#usize (by simp [hp.length]; omega) (by simp [hp.length]; omega) (by simp [ha])
    (by simp)) fun plain ⟨l3, g3⟩ => ?_
  simp only [deref_val, hp.length, show (8#usize).val = 8 from rfl] at l3 g3
  refine spec_bind (zero_spec L) fun a2 z2 => spec_bind eight fun i3 f3 => zeros_ok L i3 (fun wd lw _ => ?_) a2 z2
  refine spec_bind L.zero fun t _ => spec_bind L.zero fun t1 _ => ?_
  refine spec_bind (Pₘ := fun r => (r.1.val.length = 256 * size.val ∧ ∀ k < 256 * size.val, rd (ev φ x) r.1.val k = ∑ j ∈ range 8, rd (ev φ x) a.val j *
      leftAt x (rd (ev φ x) c.weights.val) (pts z m cnt s) c.entries.val (j * (256 * upto c.entries.val.length 8) + k)) ∧
    r.2.1.val.length = 256 * size.val ∧ ∀ k < 256 * size.val, rd (ev φ x) r.2.1.val k = ∑ j ∈ range 8, rd (ev φ x) a.val j *
      rightAt (pts z m cnt s) c.entries.val (j * (256 * upto c.entries.val.length 8) + k)) ?_ ?_
  swap
  · rintro ⟨u', v', p', q', vs, wide⟩ ⟨⟨l1, g1⟩, l2, g2⟩
    refine spec_bind (L.wipes.array vs) fun _ _ => spec_bind (wipe_polys L p') fun _ _ => spec_bind (wipe_polys L q') fun _ _ => ?_
    refine spec_bind (L.wipes.array wide) fun _ _ => (spec_ok _).2 ?_
    rw [e1] at l1 l2 g1 g2
    exact ⟨l1, l2, fun k hk => ⟨g1 k hk, g2 k hk⟩⟩
  unfold check.ring.Side.spread_out_loop
  refine index_loop _ (fun i (r : alloc.vec.Vec (Poly W) × alloc.vec.Vec (Poly W) × alloc.vec.Vec (Poly W) × alloc.vec.Vec (Poly W) ×
      alloc.vec.Vec (Poly W) × Array W 64#usize × Array W 512#usize) =>
    r.2.2.1.val.length = 8 * m ∧ r.2.2.2.1.val.length = 8 * m ∧ r.2.2.2.2.1.val.length = 8 * m ∧
    (r.1.val.length = 256 * i ∧ ∀ k < 256 * i, rd (ev φ x) r.1.val k = ∑ j ∈ range 8, rd (ev φ x) a.val j *
      leftAt x (rd (ev φ x) c.weights.val) (pts z m cnt s) c.entries.val (j * (256 * upto c.entries.val.length 8) + k)) ∧
    r.2.1.val.length = 256 * i ∧ ∀ k < 256 * i, rd (ev φ x) r.2.1.val k = ∑ j ∈ range 8, rd (ev φ x) a.val j *
      rightAt (pts z m cnt s) c.entries.val (j * (256 * upto c.entries.val.length 8) + k)) _ _ _ _ (by simp)
    ⟨lp.trans f1, lq.trans f2, lw.trans f3, ⟨by simp [hu], fun _ h => by simp at h⟩, by simp [hv], fun _ h => by simp at h⟩ ?_ ?_
  · rintro i it it' ⟨u, v, p, q, wd, vs, wide⟩ hi nx ⟨lp, lq, lw, ⟨lu, gu⟩, lv, gv⟩
    dsimp only at lp lq lw lu gu lv gv
    simp only [check.ring.Side.spread_out_loop.body, nx, bind_tc_ok]
    refine spec_bind (lend_vec p) ?_
    rintro ⟨s1, bp⟩ ⟨e1', hbp⟩
    refine spec_bind (lend_vec q) ?_
    rintro ⟨s2, bq⟩ ⟨e2', hbq⟩
    refine spec_bind (column_spec w64' L (by omega) hm.2 c.entries.deref s cnt (by simpa using hl) (by simpa using he) c.e.m i em
      (by simp; omega) s1 s2 (e1' ▸ lp) (e2' ▸ lq)) ?_
    rintro ⟨here, s3, s4⟩ ⟨eh, l3', l4', cl, cr⟩
    simp only [deref_val] at eh cl cr
    have h8' : here.val ≤ 8 := eh ▸ here_le (by omega)
    have iff (k : ℕ) : k < here.val ↔ k * upto c.entries.val.length 8 + i.val < c.entries.val.length := eh ▸ lt_here (by omega) (by omega)
    have b1 : m * here.val ≤ 8 * m := by nlinarith
    refine spec_bind (mul_ok w64' _ here (by rw [em]; omega)) fun count ec => ?_
    rw [em] at ec
    refine spec_bind (alloc.vec.Vec.index_mut_RangeTo_spec wd ⟨count⟩ (by simp; omega)) ?_
    rintro ⟨s8, bw⟩ ⟨-, l8, hbw⟩
    refine spec_bind (weigh_spec w64' L root (K := here.val) (by omega) c.entries.deref c.weights.deref plain.deref (by simpa using hl)
      (by simpa using fun e h => (he e h).2.2.2.2) c.e.m i em (by simpa using fun k hk => (iff k).1 hk) s8 (l8.trans ec) (by simp; omega))
      fun s9 ⟨l9, g9⟩ => ?_
    simp only [deref_val] at g9
    have lw' : (bw s9).val.length = 8 * m := by rw [hbw, len_setSlice _ _ _ (by omega), lw]
    have lvs : vs.val.length = 64 := len_array vs
    refine spec_bind (Array.index_mut_SliceIndexRangeToUsizeSlice vs ⟨count⟩ (by scalar_tac)) ?_
    rintro ⟨s12, bv⟩ ⟨-, l12, -⟩
    have l12 : s12.val.length = m * here.val := l12.trans ec
    refine spec_bind (lefts_spec w64' L root (bp s3).deref (bw s9).deref s12 (by simp [hbp]; omega) (by simp; omega) wide u (by omega)) ?_
    rintro ⟨s13, wide1, u1⟩ ⟨-, g13⟩
    refine spec_bind (Array.index_mut_SliceIndexRangeToUsizeSlice (bv s13) ⟨count⟩ (by scalar_tac)) ?_
    rintro ⟨s16, bv'⟩ ⟨-, l16, -⟩
    have l16 : s16.val.length = m * here.val := l16.trans ec
    refine spec_bind (rights_spec (x := x) w64' L (bq s4).deref plain.deref s16 (by simp [hbq]; omega) (by simp; omega) v (by omega)) ?_
    rintro ⟨s17, v1⟩ ⟨-, g17⟩
    simp only [deref_val, hbp, hbq, l12, l16] at g13 g17
    have pl (j : ℕ) (hj : j < m * here.val) : rd (ev φ x) plain.val j = rd (ev φ x) a.val (j / m) * z ^ (j % m) := by
      rw [g3 j (by omega), hp.each _ (Nat.mod_lt _ (by omega))]
    refine (spec_ok _).2 ⟨_, rfl, by rw [hbp]; exact l3', by rw [hbq]; exact l4', lw', g13.upto lu gu fun b hb => ?_, g17.upto lv gv fun b hb => ?_⟩
    · rw [sum_planes (z := z) (by omega) _ b (fun k => rd (ev φ x) a.val k * weightAt (rd (ev φ x) c.weights.val) c.entries.val
        (k * upto c.entries.val.length 8 + i.val)) _ fun j hj => ?_, mul_sum]
      · refine sum_here h8' (fun k hk => ?_) fun k hk => ?_
        · rw [leftAt_eq _ _ _ _ _ _ hb, cl.left hk hb]; ring
        · rw [leftAt_eq _ _ _ _ _ _ hb, laneL, rd_past (l := c.entries.val) (by have := iff k; omega), mul_zero, mul_zero]
      · rw [hbw, rd_setSlice _ _ _ _ (by omega), if_pos (by omega), Nat.sub_zero, g9 j hj, pl j hj]; ring
    · rw [sum_planes (z := z) (by omega) _ b _ _ pl]
      refine sum_here h8' (fun k hk => ?_) fun k hk => ?_
      · rw [rightAt_eq _ _ _ _ _ hb, cr.right hk hb]
      · rw [rightAt_eq _ _ _ _ _ hb, laneR, rd_past (l := c.entries.val) (by have := iff k; omega), mul_zero]
  · rintro it it' ⟨u, v, p, q, wd, vs, wide⟩ nx ⟨-, -, -, g⟩
    simp only [check.ring.Side.spread_out_loop.body, nx, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, g⟩

end Refine.SeedEngine.Polys.Ring
