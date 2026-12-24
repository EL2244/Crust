import Refine.SeedEngine.Proof.CheckBits.Column
import Refine.SeedEngine.Proof.CheckBits.Wipe
/-! # The inner loops of cross -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.Bits
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Finset Refine.SeedEngine.Proof
open seed_engine.program hiding Ring Unit

theorem pt_same {m : ℕ} {a b : List k.K} {s t : ℕ} (h : ∀ c < m, a[s + c]! = b[t + c]!) (l : ℕ) : pt m a s l = pt m b t l :=
  sum_congr rfl fun c hc => by rw [h c (mem_range.1 hc)]
theorem place_lt {M i n c : ℕ} (h : i < n) (hc : c < M) : M * i + c < M * n :=
  lt_of_lt_of_le (by rw [Nat.mul_succ]; omega) (Nat.mul_le_mul_left M h)
theorem eight_le {M D i m : ℕ} (hD : M * D = 32) (hi : i < D) (hm : m < 8) : M * (i + 1) ≤ 32 ∧ M * (8 * i + m + 1) ≤ 256 := by
  have b1 : M * (i + 1) ≤ 32 := hD ▸ Nat.mul_le_mul_left _ hi
  have b2 : M * (8 * i + m + 1) ≤ M * (8 * (i + 1)) := Nat.mul_le_mul_left _ (by omega)
  exact ⟨b1, by rw [Nat.mul_left_comm] at b2; omega⟩
/-- A block of M entries written at place M i keeps the blocks below it. -/
theorem put_block {M i : ℕ} (a b : List k.K) (hb : b.length = M) (ha : M * (i + 1) ≤ a.length) {j c : ℕ} (hj : j < i + 1) (hc : c < M) :
    (a.setSlice! (M * i) b)[M * j + c]! = if j = i then b[c]! else a[M * j + c]! := by
  rw [Nat.mul_succ] at ha
  split
  · subst j
    rw [List.getElem!_setSlice!_middle _ _ _ _ (by omega), Nat.add_sub_cancel_left]
  · exact List.getElem!_setSlice!_prefix _ _ _ _ (place_lt (by omega) hc)
theorem sum_runs (f : ℕ → K) (M D : ℕ) : ∑ j ∈ range (M * D), f j = ∑ i ∈ range D, ∑ c ∈ range M, f (M * i + c) := by
  induction D with
  | zero => simp
  | succ D ih => rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ]

theorem crossFactors_spec {M : Usize} (h0 : 0 < M.val) (h8 : M.val ≤ 8) (n : Usize) (hn : n.val = 8 * M.val) (z : Array k.K M)
    (f : Array k.K 64#usize) : check.bits.cross_loop0 ⟨0#usize, n⟩ z f ⦃ r => ∀ j < 8 * M.val, r.val[j]! = z.val[j % M.val]! ⦄ := by
  unfold check.bits.cross_loop0
  refine spec_mono (fill_loop _ (fun j v => v = z.val[j % M.val]!) _ _ f (by simp) (by simp; omega) ?_ ?_)
    fun r h j hj => h.1 j (by simp) (by omega)
  · intro j it it' x _ hj e _ _
    simp only [check.bits.cross_loop0.body, e, bind_tc_ok]
    step as ⟨i, hi⟩
    have := Nat.mod_lt j.val h0
    step with Gaps.read_array as ⟨u, hu⟩
    step as ⟨y, hy⟩
    rw [hy, hu, hi]
  · intro it it' x e
    simp [check.bits.cross_loop0.body, e]

theorem crossLeft_spec (M D : Usize) (h0 : 0 < M.val) (hD : M.val * D.val = 32) (w : Array k.K 256#usize) (left : Array k.K 32#usize)
    (m : Usize) (hm : m.val < 8) : check.bits.cross_loop1_loop1_loop0 M ⟨0#usize, D⟩ w left m
      ⦃ r => ∀ i < D.val, ∀ c < M.val, r.val[M.val * i + c]! = w.val[M.val * (8 * i + m.val) + c]! ⦄ := by
  unfold check.bits.cross_loop1_loop1_loop0
  refine index_loop _ (fun t r => ∀ i < t, ∀ c < M.val, r.val[M.val * i + c]! = w.val[M.val * (8 * i + m.val) + c]!) _ _ _ _
    (by simp) (by simp) ?_ ?_
  · intro i it it' r hi e I
    obtain ⟨b1, b2⟩ := eight_le hD hi hm
    have b3 : i.val + 1 ≤ M.val * (i.val + 1) := Nat.le_mul_of_pos_left _ h0
    have b4 : M.val * (i.val + 1) = M.val * i.val + M.val := Nat.mul_succ ..
    simp only [check.bits.cross_loop1_loop1_loop0.body, e, bind_tc_ok, lift]
    step as ⟨i1, h1⟩
    step as ⟨i2, h2⟩
    step as ⟨i3, h3⟩
    rw [h2] at h3
    step as ⟨u, back, hu, lu, hb⟩
    step as ⟨i4, h4⟩
    step as ⟨i5, h5⟩
    step with block_spec as ⟨a, ha⟩
    have lu' : u.length = a.to_slice.length := by rw [lu]; simp; omega
    step as ⟨v, hv⟩
    refine ⟨_, rfl, fun j hj c hc => ?_⟩
    rw [hb, hv, h1, put_block _ _ (by simp) (by simpa using b1) hj hc]
    split
    · subst j
      rw [Array.val_to_slice, ha c hc, h5, h4, Array.val_to_slice]
    · exact I j (by omega) c hc
  · intro it it' r e I
    simp only [check.bits.cross_loop1_loop1_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, I⟩

theorem crossProducts_spec (M D : Usize) (hM : Degree M.val) (hD : M.val * D.val = 32) (a b : Array k.K 256#usize)
    (p : Array k.K 32#usize) (m n : Usize) (hm : m.val < 8) (hn : n.val < 8) :
    check.bits.cross_loop1_loop1_loop1_loop0 M ⟨0#usize, D⟩ a b p m n ⦃ r => ∀ i < D.val, ∀ l, pt M.val r.val (M.val * i) l =
      pt M.val a.val (M.val * (8 * i + m.val)) l * pt M.val b.val (M.val * (8 * i + n.val)) l ⦄ := by
  have h0 : 0 < M.val := by rcases hM with h | h | h <;> omega
  unfold check.bits.cross_loop1_loop1_loop1_loop0
  refine index_loop _ (fun t r => ∀ i < t, ∀ l, pt M.val r.val (M.val * i) l =
      pt M.val a.val (M.val * (8 * i + m.val)) l * pt M.val b.val (M.val * (8 * i + n.val)) l) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' r hi e I
    obtain ⟨b1, b2⟩ := eight_le hD hi hm
    obtain ⟨-, b2'⟩ := eight_le hD hi hn
    have b3 : i.val + 1 ≤ M.val * (i.val + 1) := Nat.le_mul_of_pos_left _ h0
    have b4 : M.val * (i.val + 1) = M.val * i.val + M.val := Nat.mul_succ ..
    simp only [check.bits.cross_loop1_loop1_loop1_loop0.body, e, bind_tc_ok, lift]
    step as ⟨i1, h1⟩
    step as ⟨i2, h2⟩
    step as ⟨i3, h3⟩
    rw [h2] at h3
    step as ⟨u, back, hu, lu, hb⟩
    step as ⟨i4, h4⟩
    step as ⟨i5, h5⟩
    have b6 : M.val * (i5.val + 1) ≤ a.to_slice.val.length := by rw [h5, h4]; simpa using b2
    step with block_spec as ⟨a', ha⟩
    step as ⟨i6, h6⟩
    step as ⟨i7, h7⟩
    have b5 : M.val * (i7.val + 1) ≤ b.to_slice.val.length := by rw [h7, h6]; simpa using b2'
    step with block_spec as ⟨b', hb'⟩
    step with product_spec hM as ⟨q, hq⟩
    have lu' : u.length = q.to_slice.length := by rw [lu]; simp; omega
    step as ⟨v, hv⟩
    refine ⟨_, rfl, fun j hj l => ?_⟩
    have put := fun c hc => put_block (M := M.val) (i := i.val) r.val q.val (by simp) (by simpa using b1) hj (c := c) hc
    rw [hb, hv, h1, Array.val_to_slice]
    by_cases c : j = i.val
    · subst j
      rw [pt_same (b := q.val) (t := 0) (fun c hc => by rw [put c hc, if_pos rfl, Nat.zero_add]), hq,
        pt_same (a := a'.val) (b := a.val) (t := M.val * (8 * i.val + m.val))
          (fun c hc => by rw [Nat.zero_add, ha c hc, h5, h4, Array.val_to_slice]),
        pt_same (a := b'.val) (b := b.val) (t := M.val * (8 * i.val + n.val))
          (fun c hc => by rw [Nat.zero_add, hb' c hc, h7, h6, Array.val_to_slice])]
    · rw [pt_same (b := r.val) (t := M.val * j) (fun d hd => by rw [put d hd, if_neg c])]
      exact I j (by omega) l
  · intro it it' r e I
    simp only [check.bits.cross_loop1_loop1_loop1_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, I⟩

end Refine.SeedEngine.Batch.Proof.Bits
