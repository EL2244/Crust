import Refine.SeedEngineFirm.Proof.Slots.Lam.Base
import Refine.SeedEngine.Proof.Ring.Pairs
/-! # Inner products of any length -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Slots
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine _root_.SeedEngine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Proof Refine.SeedEngine.Polys Refine.SeedEngine.Polys.Ring
open Finset hiding fold
open Refine.SeedEngine.Batch.Check (upto)
variable {n : ℕ} {W R : Type} [CommRing R] {I : lam.Word W} {φ : W → R} {x : R}

section
variable (L : Polys.Laws I φ)
include L
theorem places_one (v : Slice (Ring.Poly W)) (size block i : Usize) (t : Eight W) (hb : block.val = 0) (hi : i.val + 7 ≤ Usize.max) :
    check.ring.places I v size block i t ⦃ r => ∀ l < 8, ev (cell φ l) x r = blk (rd (ev φ x) v.val) size.val 0 (i.val + l) ⦄ := by
  unfold check.ring.places check.ring.places_loop
  refine index_loop _ (fun k (r : Eight W) => ∀ l < k, ev (cell φ l) x r = blk (rd (ev φ x) v.val) size.val 0 (i.val + l)) _ _ _ _
    (by simp) (by simp) ?_ ?_
  · intro k it it' r hk e hr
    have hk : k.val < 8 := hk
    simp only [check.ring.places_loop.body, e, bind_tc_ok]
    refine spec_bind (Usize.mul_spec (by simp [hb])) fun i1 e1 => ?_
    have e1 : i1.val = 0 := by simp [e1, hb]
    refine spec_bind (Usize.add_spec (by omega)) fun i2 e2 => spec_bind (Usize.add_spec (by omega)) fun j ej => ?_
    refine spec_bind (Usize.add_spec (by omega)) fun i3 e3 => ?_
    have fin : ∀ a : Ring.Poly W, ev φ x a = blk (rd (ev φ x) v.val) size.val 0 (i.val + k.val) →
        (do let to1 ← lam.eight.put I r k a; ok (cont (it', to1)) : Result (ControlFlow (Span × Eight W) (Eight W))) ⦃ y => ∃ s', y = cont (it', s') ∧
          ∀ l < k.val + 1, ev (cell φ l) x s' = blk (rd (ev φ x) v.val) size.val 0 (i.val + l) ⦄ := fun a ha =>
      spec_bind (put_ev (φ := φ) (x := x) r k a) fun r' h' => (spec_ok _).2 ⟨_, rfl, fun l hl => by
        rw [h' l (by omega), Nat.mod_eq_of_lt hk]
        split
        · next c => rw [ha, c]
        · next c => exact hr l (by omega)⟩
    have ej' : j.val = 0 * size.val + (i.val + k.val) := by omega
    split
    · next c =>
      have c : i.val + k.val < size.val := by scalar_tac
      split
      · next c' => exact spec_bind (slice_at v j (by scalar_tac)) fun a ea => fin a (by rw [blk, if_pos c, ← ej', ea.rd])
      · next c' => exact spec_bind (zero_ev (x := x) L) fun a ea => fin a (by rw [blk, if_pos c, ← ej', ea, rd_past (by scalar_tac)])
    · next c => exact spec_bind (zero_ev (x := x) L) fun a ea => fin a (by rw [blk, if_neg (by scalar_tac), ea])
  · intro it it' r e hr
    simp only [check.ring.places_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hr⟩
theorem all_places_one (v : Slice (Ring.Poly W)) (size i : Usize) (t : Slice (Eight W)) (ht : t.val.length = 1) (hi : i.val + 7 ≤ Usize.max) :
    check.ring.all_places I v size i t ⦃ r => r.val.length = 1 ∧
      ∀ l < 8, rd (ev (cell φ l) x) r.val 0 = blk (rd (ev φ x) v.val) size.val 0 (i.val + l) ⦄ := by
  unfold check.ring.all_places check.ring.all_places_loop
  refine index_loop _ (fun k (r : Slice (Eight W)) => r.val.length = 1 ∧
    (0 < k → ∀ l < 8, rd (ev (cell φ l) x) r.val 0 = blk (rd (ev φ x) v.val) size.val 0 (i.val + l))) _ _ _ _ (by simp) (by simp [ht]) ?_ ?_
  · rintro k it it' r hk e ⟨h1, -⟩
    have hk : k.val = 0 := by simpa [ht] using hk
    simp only [check.ring.all_places_loop.body, e, bind_tc_ok]
    refine spec_bind (slice_lend r k (by omega)) ?_
    rintro ⟨a, back⟩ ⟨-, eb⟩
    refine spec_bind (places_one (x := x) L v size k i a hk hi) fun a1 e1 => (spec_ok _).2 ⟨_, rfl, by simp [eb, h1], fun _ l hl => ?_⟩
    rw [eb, rd_set, if_pos (by omega), e1 l hl]
  · rintro it it' r e h
    simp only [check.ring.all_places_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h.1, h.2 (by simp [ht])⟩
theorem pairs_one (w64' : Words64) (root : modulusK x = 0) (u v : Slice (Ring.Poly W)) :
    check.ring.pairs I u v 1#usize ⦃ r => r.val.length = 1 ∧
      rd (ev φ x) r.val 0 = ∑ k ∈ range u.val.length, rd (ev φ x) u.val k * rd (ev φ x) v.val k ⦄ := by
  have top := big w64'
  unfold check.ring.pairs check.ring.pairs_loop0
  refine spec_bind (ceil_ok _ _ (by simp)) fun size es => ?_
  have es : size.val = u.val.length := by simpa using es
  have hs : size.val ≤ Usize.max := by scalar_tac
  rw [← es]
  refine spec_bind (lanes_default L) fun z hz => spec_bind (mul_ok w64' _ _ (by simp)) fun i1 e1 => longs_ok (x := x) L i1 (fun sums l4 h0 => ?_) z hz
  refine spec_bind (room_new L) fun room hr => eights_ok L _ fun left l1 => eights_ok L _ fun right l2 => eights_ok L 2#usize fun both l3 => ?_
  refine spec_bind (ceil_ok size 8#usize (by simp)) fun runs er => ?_
  have er : runs.val = (size.val + 8 - 1) / 8 := er
  let F (k : ℕ) : R := blk (rd (ev φ x) u.val) size.val 0 k * blk (rd (ev φ x) v.val) size.val 0 k
  refine spec_bind (index_loop _ (fun k (s : alloc.vec.Vec (Long W) × lam.eight.Room W × alloc.vec.Vec (Eight W) × alloc.vec.Vec (Eight W) ×
    alloc.vec.Vec (Eight W)) => Roomy s.2.1 ∧ s.2.2.1.val.length = 1 ∧ s.2.2.2.1.val.length = 1 ∧ s.2.2.2.2.val.length = 2 ∧
      s.1.val.length = 1 ∧ ∀ l < 8, rd (ev (cell φ l) x) s.1.val 0 = ∑ t ∈ range k, F (8 * t + l))
    (fun s => s.1.val.length = 1 ∧ ∀ l < 8, rd (ev (cell φ l) x) s.1.val 0 = ∑ t ∈ range runs.val, F (8 * t + l)) _ _ _ (by simp)
    ⟨hr, l1, l2, l3, l4.trans e1, fun l _ => (h0 l _).trans (by simp)⟩ ?_ ?_) ?_
  · rintro t it it' ⟨s, room, left, right, both⟩ ht e ⟨g1, g2, g3, g4, g5, g6⟩
    dsimp only at g1 g2 g3 g4 g5 g6
    simp only [check.ring.pairs_loop0.body, e, bind_tc_ok]
    refine spec_bind (Usize.mul_spec (by simp; omega)) fun i ei => spec_bind (lend_vec left) ?_
    have ei : i.val = 8 * t.val := ei
    rintro ⟨s0, back⟩ ⟨e0, eb⟩
    refine spec_bind (all_places_one (x := x) L u size i s0 (by rw [e0, g2]) (by omega)) fun s1 h1 => ?_
    refine spec_bind (Usize.mul_spec (by simp; omega)) fun i' ei' => spec_bind (lend_vec right) ?_
    have ei' : i'.val = 8 * t.val := ei'
    rintro ⟨s2, back'⟩ ⟨e2, eb'⟩
    refine spec_bind (all_places_one (x := x) L v size i' s2 (by rw [e2, g3]) (by omega)) fun s3 h3 => ?_
    refine spec_bind (pairs_run (x := x) w64' L 1#usize (by simp) room g1 (back s1) (back' s3) both s (by rw [eb, h1.1]; rfl)
      (by rw [eb', h3.1]; rfl) g4 g5) ?_
    rintro ⟨s', room', both'⟩ ⟨k1, k2, k3, k4⟩
    refine (spec_ok _).2 ⟨_, rfl, k1, by rw [eb, h1.1], by rw [eb', h3.1], k2, k3, fun l hl => ?_⟩
    have := k4 l hl 0 (by simp) 0 (by simp)
    simp only [zero_mul, add_zero, pairTerm, if_true] at this
    dsimp only
    rw [this, g6 l hl, sum_range_succ, eb, eb', h1.2 l hl, h3.2 l hl, ei, ei']
  · rintro it it' ⟨s, room, left, right, both⟩ e ⟨-, -, -, -, g5, g6⟩
    simp only [check.ring.pairs_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, g5, g6⟩
  rintro ⟨s, left, right, both⟩ ⟨g5, g6⟩
  refine spec_bind (totals_spec w64' L root s.deref 1#usize (by simp) (by simpa using g5)) fun out ho => ?_
  refine spec_bind (wipe_eights L _) fun _ _ => spec_bind (wipe_eights L _) fun _ _ => spec_bind (wipe_eights L _) fun _ _ =>
    spec_bind (wipe_eights L _) fun _ _ => (spec_ok _).2 ⟨ho.1, ?_⟩
  have := ho.2 0 (by simp) 0 (by simp)
  simp only [zero_mul, add_zero, le_refl, if_true] at this
  rw [this, deref_val, sum_congr rfl fun l hl => g6 l (mem_range.1 hl), er, sum_runs F fun k hk => by simp [F, blk, not_lt.2 hk]]
  exact sum_congr rfl fun k hk => by simp only [F, blk, if_pos (mem_range.1 hk), zero_mul, zero_add]
end

theorem dot_spec (W : Words64) (h : n ≤ 32) (a b : Slice lam.Lam) (hl : a.val.length ≤ b.val.length) :
    lam.Lam.Insts.Seed_engineCheckWhole.dot a b ⦃ r => elL n r = ∑ k ∈ range a.val.length, rd (elL n) a.val k * rd (elL n) b.val k ⦄ := by
  have L := laws32 h
  unfold lam.Lam.Insts.Seed_engineCheckWhole.dot
  refine spec_bind (narrow_spec h a) fun u hu => spec_bind (slice_to b _ (by simpa using hl)) fun s es => spec_bind (narrow_spec h s) fun v hv => ?_
  have ls : s.val.length = a.val.length := by simp [es, hl]
  refine spec_bind (Pₘ := fun r : alloc.vec.Vec P32 => r.val.length = 1 ∧ rd (el32 n) r.val 0 = ∑ k ∈ range u.val.length, rd (el32 n) u.val k * rd (el32 n) v.val k) ?_ ?_
  · split
    · refine spec_bind (Polys.dot_spec L (root_L n) _ _ (by simp [hu.1, hv.1, ls])) fun p hp => ?_
      simp only [lift, bind_tc_ok, spec_ok]
      exact ⟨rfl, by simpa [alloc.slice.Slice.into_vec, rd] using hp⟩
    · exact spec_mono (pairs_one L W (root_L n) _ _) fun r hr => by simpa using hr
  rintro sum ⟨l1, e1⟩
  refine spec_bind (vec_at sum 0#usize (by simp [l1])) fun p hp => spec_bind (of_spec h p) fun out ho => ?_
  refine spec_bind (wipe_polys L _) fun _ _ => spec_bind (wipe_polys L _) fun _ _ => spec_bind (wipe_polys L _) fun _ _ => (spec_ok _).2 ?_
  rw [ho, ← hp.rd (el32 n), show (0#usize).val = 0 from rfl, e1, hu.1]
  exact sum_congr rfl fun k hk => by rw [hu.2, hv.2, es, rd_take, if_pos (by simpa using hk)]

end Refine.SeedEngineFirm.Slots
