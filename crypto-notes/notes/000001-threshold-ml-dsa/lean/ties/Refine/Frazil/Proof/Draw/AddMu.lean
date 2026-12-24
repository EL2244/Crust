import Refine.Frazil.Proof.Draw.Kernels
/-! # The pieces of μ added to the sums -/
noncomputable section
namespace Refine.Frazil.Draw
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil Refine.SeedEngine Classical
open frazil.profile (Profile)
open frazil.items (Order)
open _root_.MoulinTables.Two (scaled near)
open Refine.SeedEngine.Large (P room IsP pointP)
open Refine.Mldsa (read)
open Rust.Scalar
open Refine.SeedEngine.Proof.Roots (sget vget vmut vmut' set_same set_other rewrite_loop)
open Refine.SeedEngine.Proof.Gr (nats_at aget each_loop)
variable [X : Ext] {aes : Cipher} {σ : Source} {p : Profile}

omit X in
/-- The place of lane s and bundle t among the strings. -/
theorem muString_lane (p : Profile) (y t s : ℕ) (hs : s < lanes p) :
    muString p y (lanes p * t + s) = 4 * attemptAt y + (laneStart (lanes p) s + t) := by
  rw [muString, Nat.mul_add_mod, Nat.mod_eq_of_lt hs, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hs, Nat.add_zero, laneStart, Nat.add_assoc]

theorem add_mu_spec (R : Real X aes) (ha : σ.aes = aes) (G : Good σ p) (t : draw.Task) (ht : Ready σ p t) (a : Usize)
    (h : a.val < σ.keys.sets.val.length) {τ y c slot : ℕ} (hy : y < 2 ^ 20) (hc : c < 2 ^ 14) (words : Slice U64) (w : draw.Weights) (s : draw.Sums)
    (hw : IsWeights σ p slot a.val (lanes p + 1) w) (hn : Named p τ y s) (hs : SumMu σ p y a.val c s.mask.val s.packed.val)
    (hx : Holds σ a.val words.val (attemptAt y) 320) : draw.Task.add_mu t a words w s ⦃ t' s' =>
      Ready σ p t' ∧ s' = { s with mask := s'.mask, packed := s'.packed } ∧ SumMu σ p y (a.val + 1) (c + 1) s'.mask.val s'.packed.val ⦄ := by
  have top := Refine.SeedEngine.Proof.usize_max R.words
  obtain ⟨l2, l9, -⟩ := G.sizes
  have hl := Proof.lanes_on G.listed
  have first := hn.first
  have xl : t.x.slice.val.length = 640 := ht.x
  have cq : c * q ^ 2 ≤ 2 ^ 14 * q ^ 2 := Nat.mul_le_mul_right _ hc.le
  have cq9 : c * (11 * q ^ 2) + 11 * q ^ 2 ≤ 2 ^ 14 * (11 * q ^ 2) := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hc
  have wq : ∀ j ≤ lanes p, nth w.q.val j < q ∧ (nth w.q.val j : Fq) = factor p j σ.me * weightOf σ σ.signed pointQ (-(j : Fq)) a.val :=
    fun j hj => by rw [nth, nats_at]; exact hw.q j (by omega)
  unfold attemptAt at first
  unfold draw.Task.add_mu
  step as ⟨i, hi⟩
  have hi : i.val = 2 ^ 23 := by rw [hi]; simp [U32.size, U32.numBits, Nat.shiftLeft_eq]
  step as ⟨i1, hi1⟩
  simp only [alloc.vec.Vec.deref_mut, lift, bind_tc_ok, Std.uncurry_apply_pair]
  refine spec_bind (split_spec words i1 _ 23 (by omega) (by omega) (by rw [xl, hx.1])) fun u ⟨ul, hu⟩ => ?_
  step as ⟨i2, e2⟩
  have e2 : i2.val = 4 * attemptAt y := by unfold attemptAt; omega
  refine spec_bind (mend_q_spec R σ ha G.fit t.pieces ht.pieces a i2 h (by omega) u (by omega) fun j hj => ?_) fun v ⟨vl, hv⟩ => ?_
  · rw [hu j (by rw [hx.1]; omega), hx.2 _ (by omega), half_word _ _ _ _ (by omega), e2, string]
  have dv : (alloc.vec.Vec.deref (⟨v⟩ : alloc.vec.Vec _)).val = v.val := by simp
  refine spec_bind (flat_spec _ (by rw [dv]; omega)) fun x hx' => ?_
  rw [dv] at hx'
  have xn : x.val.length = 1280 := by rw [hx', flat_length, vl]
  have xv : ∀ j < 1280, nth x.val j = σ.residue a.val (4 * attemptAt y + j) := fun j hj => by rw [hx', hv j hj, e2]
  have xq : ∀ j < 1280, nth x.val j < q := fun j hj => by rw [xv j hj]; exact residue_lt ..
  rw [aget w.q 0#usize (by simp)]
  simp only [bind_tc_ok]
  have w0 : (w.q.val[(0#usize : Usize).val]!).val = nth w.q.val 0 := by rw [nth, nats_at]; rfl
  have ml : s.mask.slice.val.length = 1280 := hs.mask.1
  have small : ∀ j < 1280, nth x.val j * nth w.q.val 0 ≤ q ^ 2 := fun j hj => by
    rw [pow_two]; exact Nat.mul_le_mul (xq j hj).le (wq 0 (by omega)).1.le
  refine spec_bind (add_scaled_spec s.mask.slice x _ (by omega) fun j hj => ?_) fun m ⟨mlen, hm⟩ => ?_
  · have := small j (by omega)
    have : nth s.mask.slice.val j ≤ q + c * q ^ 2 := (hs.mask.2 j (by omega)).2
    rw [w0]; simp only [q] at *; omega
  refine spec_bind (flat_spec _ (by rw [dv]; omega)) fun x2 hx2 => ?_
  obtain rfl : x2 = x := Slice.ext _ _ (by rw [hx2, dv, hx'])
  rw [ht.fixed.1]
  refine spec_bind hl fun L hL => ?_
  have pl : s.packed.slice.val.length = bundles p := hs.packed.1
  refine spec_bind (add_lanes_spec s.packed.slice x2 L w.q (by omega) (by rw [pl, hL]; rfl) ⟨xn, xq⟩
    (fun j hj => (wq _ (by omega)).1) fun j hj => ?_) fun k ⟨kl, hk⟩ => ?_
  · have : nth s.packed.slice.val j ≤ q + c * (11 * q ^ 2) := (hs.packed.2 j (by omega)).2
    simp only [q] at *; omega
  refine (spec_ok _).2 ⟨⟨⟨rfl, ht.fixed.2⟩, ht.pieces, ht.m, ht.large, ht.weights, vl⟩, rfl, ⟨mlen.trans ml, fun j hj => ?_⟩, kl.trans pl, fun j hj => ?_⟩
  · obtain ⟨o1, o2⟩ := hs.mask.2 j hj
    have e : nth m.val j = nth s.mask.val j + nth x2.val j * nth w.q.val 0 := by rw [hm j, if_pos (by omega), w0]; rfl
    have := small j hj
    refine ⟨?_, by show nth m.val j ≤ _; rw [e, Nat.succ_mul]; omega⟩
    show ((nth m.val j : ℕ) : Fq) = _
    rw [e, formTo_succ, if_pos (Nat.and_zero _), Nat.cast_add, Nat.cast_mul, o1, (wq 0 (by omega)).2, xv j hj]
    simp [factor]
  · obtain ⟨o1, o2⟩ := hs.packed.2 j hj
    have e : nth k.val j = nth s.packed.val j +
        ∑ i ∈ Finset.range (lanes p) with lanes p * j + i < 1280, nth x2.val (laneStart (lanes p) i + j) * nth w.q.val (1 + i) := by
      rw [hk j (by omega), hL]; rfl
    have inside : ∀ i < lanes p, lanes p * j + i < 1280 → laneStart (lanes p) i + j < 1280 := fun i hi hp => by
      have := lane_place (lanes p) _ ⟨l2, l9⟩ hp
      rwa [Nat.mul_add_mod, Nat.mod_eq_of_lt hi, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hi, Nat.add_zero] at this
    refine ⟨?_, ?_⟩
    · show ((nth k.val j : ℕ) : Fq) = _
      rw [e, Nat.cast_add, o1, Nat.cast_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hi
      have h1 := Finset.mem_range.1 h1
      rw [formTo_succ, if_pos (Nat.and_zero _), Nat.cast_mul, (wq _ (by omega)).2, xv _ (inside i h1 h2), muString_lane p y j i h1, factor,
        if_neg (by omega), Nat.add_sub_cancel_left, Nat.add_comm 1 i]
      ring
    · show nth k.val j ≤ _
      have : ∑ i ∈ Finset.range (lanes p) with lanes p * j + i < 1280, nth x2.val (laneStart (lanes p) i + j) * nth w.q.val (1 + i) ≤ 11 * q ^ 2 := by
        refine (Finset.sum_le_card_nsmul _ _ (q ^ 2) fun i hi => ?_).trans (Nat.mul_le_mul_right _ ?_)
        · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hi
          have h1 := Finset.mem_range.1 h1
          rw [pow_two]; exact Nat.mul_le_mul (xq _ (inside i h1 h2)).le (wq _ (by omega)).1.le
        · exact (Finset.card_filter_le ..).trans (by simpa using l9)
      rw [e, Nat.succ_mul]; omega

end Refine.Frazil.Draw
