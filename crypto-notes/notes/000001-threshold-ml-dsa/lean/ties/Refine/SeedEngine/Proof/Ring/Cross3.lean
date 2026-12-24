import Refine.SeedEngine.Proof.Ring.Cross2
/-! # The sums over all pairs of blocks -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngine.Polys.Ring
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine Refine.SeedEngine.Proof _root_.SeedEngine
open Finset hiding fold
open seed_engine.program hiding Ring Unit
open Refine.SeedEngine.Batch.Check (upto)
variable {W R : Type} [CommRing R] {I : lam.Word W} {φ : W → R} {x : R}

/-- The cells before place (k, K) have their gain. -/
def Gains (φ : W → R) (x : R) (G : ℕ → ℕ → ℕ → R) (old new : List (Long W)) (k K : ℕ) : Prop := new.length = old.length ∧ ∀ l < 8, ∀ a < 8, ∀ b < 8,
  rd (ev (cell φ l) x) new (a * 8 + b) = rd (ev (cell φ l) x) old (a * 8 + b) + if a < k ∨ (a = k ∧ b < K) then G l a b else 0
theorem row_sum {m : ℕ} {z c : R} (row : List (Poly W)) (f : ℕ → R) (h : ∀ i < m, f i = c * z ^ i) :
    ∑ i ∈ range m, f i * rd (ev φ x) row i = c * sm x 256 fun a => sm z m (rd (cell φ a) row) := by
  rw [← sm_swap z m 256 fun i a => rd (cell φ a) row i, sm, mul_sum]
  exact sum_congr rfl fun i hi => by rw [h i (mem_range.1 hi), rd_ev]; simp only [show (256#usize).val = 256 from rfl]; ring
theorem point_slice {m k a : ℕ} {z : R} (l : List (Poly W)) :
    sm z m (rd (cell φ a) (l.slice (m * k) (m * (k + 1)))) = pointAt φ z m l k a :=
  sm_congr fun c hc => by rw [rd_slice, if_pos (by rw [Nat.mul_succ]; omega)]

variable (w64' : Words64) (L : Laws I φ) {m : ℕ} {z : R} (hz : modulusE m z = 0) {e : small.Small} (he : IsSmall e m)
  {u v fs : Slice (Eight W)} (hu : u.val.length = 8 * m) (hv : v.val.length = 8 * m) (hf : fs.val.length = 8 * m) {ω : ℕ → ℕ → R}
  (hω : ∀ l < 8, ∀ k < 8, ∀ c < m, rd (ev (cell φ l) x) fs.val (m * k + c) = ω l k * z ^ c) (sq : Bool)
include w64' L hz he hu hv hf hω

theorem blocks_row (old : List (Long W)) (h64 : 64 ≤ old.length) (k a : Usize) (hk : k.val < 8) (ha : a.val = sq.toNat * k.val)
    (room : lam.eight.Room W) (hr : Roomy room) (sums : Slice (Long W)) (row both : alloc.vec.Vec (Eight W)) (l1 : row.val.length = 2 * m - 1)
    (l2 : both.val.length = 1) (g : Gains φ x (fun l => laneGain sq (ω l) (meet (cell φ l) x z m u.val v.val)) old sums.val k.val 0) :
    check.ring.add_blocks_loop0_loop0 I ⟨a, 8#usize⟩ e.m e.low room u v fs sq sums row both k ⦃ room' s row' both' => Roomy room' ∧
      row'.val.length = 2 * m - 1 ∧ both'.val.length = 1 ∧
      Gains φ x (fun l => laneGain sq (ω l) (meet (cell φ l) x z m u.val v.val)) old s.val (k.val + 1) 0 ⦄ := by
  have hm : 2 ≤ m ∧ m ≤ 8 := by rcases he.1 with h | h | h <;> omega
  have em := he.2.1
  have a1 : a.val ≤ k.val := by cases sq <;> simp at ha <;> omega
  unfold check.ring.add_blocks_loop0_loop0
  refine index_loop _ (fun K (r : lam.eight.Room W × Slice (Long W) × alloc.vec.Vec (Eight W) × alloc.vec.Vec (Eight W)) => a.val ≤ K ∧ Roomy r.1 ∧
    r.2.2.1.val.length = 2 * m - 1 ∧ r.2.2.2.val.length = 1 ∧
    Gains φ x (fun l => laneGain sq (ω l) (meet (cell φ l) x z m u.val v.val)) old r.2.1.val k.val K) _ _ _ _ (by simp; omega)
    ⟨le_rfl, hr, l1, l2, g.1, fun l hl p hp q hq => ?_⟩ ?_ ?_
  · rw [g.2 l hl p hp q hq]
    by_cases c : p = k.val ∧ q < a.val
    · rw [if_neg (by omega), if_pos (.inr c)]
      dsimp only
      rw [laneGain, if_pos ⟨by cases sq <;> simp at ha ⊢; omega, by omega⟩]
    · exact congrArg _ (if_congr (by omega) rfl rfl)
  · rintro o it it' ⟨room, s, row, both⟩ ho nx ⟨o0, r0, l1, l2, g⟩
    dsimp only at r0 l1 l2 g
    have ho : o.val < 8 := ho
    have b1 : m * (k.val + 1) ≤ 8 * m := by nlinarith
    have b2 : m * (o.val + 1) ≤ 8 * m := by nlinarith
    have b3 : m * (k.val + 1) = m * k.val + m := Nat.mul_succ ..
    have b4 : m * (o.val + 1) = m * o.val + m := Nat.mul_succ ..
    simp only [check.ring.add_blocks_loop0_loop0.body, nx, bind_tc_ok]
    refine spec_bind (mul_ok w64' _ k (by rw [em]; omega)) fun i1 f1 => spec_bind (add_ok w64' k 1#usize (by simp; omega)) fun i2 f2 => ?_
    have f2 : i2.val = k.val + 1 := by simpa using f2
    refine spec_bind (mul_ok w64' _ i2 (by rw [em, f2]; omega)) fun i3 f3 => ?_
    rw [em] at f1 f3; rw [f2] at f3
    refine spec_bind (range_read u i1 i3 (by omega) (by omega)) fun p ⟨ep, lp⟩ => ?_
    refine spec_bind (mul_ok w64' _ o (by rw [em]; omega)) fun i4 f4 => spec_bind (add_ok w64' o 1#usize (by simp; omega)) fun i5 f5 => ?_
    have f5 : i5.val = o.val + 1 := by simpa using f5
    refine spec_bind (mul_ok w64' _ i5 (by rw [em, f5]; omega)) fun i6 f6 => ?_
    rw [em] at f4 f6; rw [f5] at f6
    refine spec_bind (range_read v i4 i6 (by omega) (by omega)) fun q ⟨eq, lq⟩ => ?_
    refine spec_bind (lend_vec row) ?_
    rintro ⟨s2, back⟩ ⟨e2, hb⟩
    refine spec_bind (product_spec L hz e he p q s2 (by omega) (by omega) (e2 ▸ l1)) fun s3 ⟨l3, g3⟩ => ?_
    refine spec_bind (alloc.vec.Vec.index_RangeTo_spec (back s3) ⟨e.m⟩ (by simp [hb, em]; omega)) fun s4 ⟨e4, l4⟩ => ?_
    have l4 : s4.val.length = m := l4.trans em
    refine spec_bind (vec_lend both 0#usize (by simp; omega)) ?_
    rintro ⟨b0, back1⟩ ⟨-, hb1⟩
    refine spec_bind (mul_ok w64' 8#usize k (by simp; omega)) fun i7 f7 => spec_bind (add_ok w64' i7 o (by simp at f7; omega)) fun i8 f8 => ?_
    have f8 : i8.val = k.val * 8 + o.val := by simp at f7; omega
    refine spec_bind (slice_lend s i8 (by have := g.1; omega)) ?_
    rintro ⟨t, back2⟩ ⟨ht, hb2⟩
    refine spec_bind (add_row_spec (x := x) w64' L hm.2 room r0 fs s4 hf l4 k o hk ho _ b0 t) ?_
    rintro ⟨room1, b1', t1⟩ ⟨r1, g1⟩
    refine (spec_ok _).2 ⟨_, rfl, by omega, r1, by rw [hb]; exact l3, by rw [hb1]; simpa using l2, by rw [hb2]; simpa using g.1,
      fun l hl p' hp q' hq => ?_⟩
    dsimp only
    rw [hb2, rd_set, f8]
    by_cases c : p' = k.val ∧ q' = o.val
    · obtain ⟨rfl, rfl⟩ := c
      have old' := g.2 l hl _ hp _ hq
      rw [← f8, ht.rd, if_neg (by omega), add_zero, f8] at old'
      have no : ¬ (sq = true ∧ o.val < k.val) := by rintro ⟨rfl, c⟩; simp at ha; omega
      rw [if_pos ⟨rfl, by have := g.1; omega⟩, if_pos (by omega), g1 l hl, old']
      beta_reduce
      rw [laneGain, if_neg no, row_sum (z := z) (c := ω l k.val + if sq = true ∧ k.val < o.val then ω l o.val else 0) _ _ fun i hi => ?_]
      · refine congrArg _ (congrArg _ (sm_congr fun i _ => ?_))
        rw [← point_slice, ← point_slice, ← f1, ← f3, ← f4, ← f6, ← ep, ← eq, ← g3 l hl i]
        exact sm_congr fun j hj => by rw [e4, hb, rd_slice, if_pos (by simp [em]; omega), Nat.zero_add]
      · rw [hω l hl _ hk i hi, hω l hl _ ho i hi]
        by_cases d : sq = true ∧ k.val < o.val
        · rw [if_pos d, if_pos (by simpa using d), add_mul]
        · rw [if_neg d, if_neg (by simpa using d), add_zero, add_zero]
    · rw [if_neg (by omega), g.2 l hl p' hp q' hq]
      exact congrArg _ (if_congr (by omega) rfl rfl)
  · rintro it it' ⟨room, s, row, both⟩ nx ⟨-, r0, l1, l2, g⟩
    simp only [check.ring.add_blocks_loop0_loop0.body, nx, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, r0, l1, l2, g.1, fun l hl p hp q hq => ?_⟩
    rw [g.2 l hl p hp q hq]
    exact congrArg _ (if_congr (by simp; omega) rfl rfl)

theorem add_blocks_spec (room : lam.eight.Room W) (hr : Roomy room) (sums : Slice (Long W)) (h64 : 64 ≤ sums.val.length) :
    check.ring.add_blocks I e room u v fs sq sums ⦃ room' s => Roomy room' ∧ s.val.length = sums.val.length ∧ ∀ l < 8, ∀ a < 8, ∀ b < 8,
      rd (ev (cell φ l) x) s.val (a * 8 + b) =
        rd (ev (cell φ l) x) sums.val (a * 8 + b) + laneGain sq (ω l) (meet (cell φ l) x z m u.val v.val) a b ⦄ := by
  have hm : 2 ≤ m ∧ m ≤ 8 := by rcases he.1 with h | h | h <;> omega
  have em := he.2.1
  unfold check.ring.add_blocks
  refine spec_bind (zero8 L) fun a _ => spec_bind (mul_ok w64' 2#usize _ (by simp; omega)) fun i f => ?_
  refine spec_bind (sub_ok i 1#usize (by simp at f ⊢; omega)) fun i1 f1 => spec_bind (copies_ok _ a (eights_clone L a) i1) fun row e1 => ?_
  refine spec_bind (zero8 L) fun a1 _ => spec_bind (copies_ok _ a1 (eights_clone L a1) 1#usize) fun both e2 => ?_
  refine spec_bind (Pₘ := fun r => Roomy r.1 ∧
    Gains φ x (fun l => laneGain sq (ω l) (meet (cell φ l) x z m u.val v.val)) sums.val r.2.1.val 8 0) ?_ ?_
  · unfold check.ring.add_blocks_loop0
    refine index_loop _ (fun K (r : lam.eight.Room W × Slice (Long W) × alloc.vec.Vec (Eight W) × alloc.vec.Vec (Eight W)) => Roomy r.1 ∧
      r.2.2.1.val.length = 2 * m - 1 ∧ r.2.2.2.val.length = 1 ∧
      Gains φ x (fun l => laneGain sq (ω l) (meet (cell φ l) x z m u.val v.val)) sums.val r.2.1.val K 0) _ _ _ _ (by simp)
      ⟨hr, by simp [e1] at f f1 ⊢; omega, by simp [e2], rfl, by simp⟩ ?_ ?_
    · rintro k it it' ⟨room, s, row, both⟩ hk nx ⟨r0, l1, l2, g⟩
      simp only [check.ring.add_blocks_loop0.body, nx, bind_tc_ok, lift]
      have hk : k.val < 8 := hk
      refine spec_bind (mul_ok w64' _ k (by rw [UScalar.cast_fromBool_val_eq]; cases sq <;> simp; omega)) fun i2 f2 => ?_
      rw [UScalar.cast_fromBool_val_eq] at f2
      refine spec_bind (blocks_row w64' L hz he hu hv hf hω sq sums.val h64 k i2 hk f2 room r0 s row both l1 l2 g) ?_
      rintro ⟨room1, s1, row1, both1⟩ h
      exact (spec_ok _).2 ⟨_, rfl, h⟩
    · rintro it it' ⟨room, s, row, both⟩ nx ⟨r0, -, -, g⟩
      simp only [check.ring.add_blocks_loop0.body, nx, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, r0, g⟩
  · rintro ⟨room1, s1, row1⟩ ⟨r1, g⟩
    refine spec_bind (wipe_eights L row1) fun _ _ => (spec_ok _).2 ⟨r1, g.1, fun l hl p hp q hq => ?_⟩
    rw [g.2 l hl p hp q hq, if_pos (.inl hp)]

end Refine.SeedEngine.Polys.Ring
