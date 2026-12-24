import Refine.Pingo.Proof.Draws.Small
/-! # Four products at once -/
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
namespace Dr
open Finset Sq
abbrev Quad := Std.Array I64 4#usize
def cell {N : Usize} (s : Std.Array Quad N) (i p : ℕ) : I64 := (s.val[i]!).val[p]!
theorem SIDE_val : wide.four_small.SIDE = 8#usize := by simp [wide.four_small.SIDE]

section
variable (G : ℕ → ℕ → ℕ → ℤ)
def Has (v : I64) (s p n : ℕ) : Prop := v.val = G s p n ∧ |v.val| ≤ n * (2 ^ 55 - 2 ^ 26)
variable (x : Quad) (near : Slice Quad) (n : ℕ) (hn : n < 256) (ln : near.val.length = 8) (u : ℤ) (bu : |u| < 2 ^ 29)
  (hx : ∀ p < 4, (x.val[p]!).val = u) (w : ℕ → ℕ → ℤ) (bw : ∀ s, ∀ p < 4, |w s p| ≤ 2 ^ 26)
  (hw : ∀ s < 8, ∀ p < 4, ((near.val[7 - s]!).val[p]!).val = w s p) (hG : ∀ s p, G s p (n + 1) = G s p n + u * w s p)
include hn ln bu hx bw hw hG
theorem four_row (s : Usize) (hs : s.val < 8) (sums) (h : ∀ t < 8, ∀ p < 4, Has G (cell sums t p) t p (if t < s.val then n + 1 else n)) :
    wide.four_small_loop0_loop0_loop0_loop0 ⟨0#usize, 4#usize⟩ sums x near s ⦃ r =>
      ∀ t < 8, ∀ p < 4, Has G (cell r t p) t p (if t < s.val + 1 then n + 1 else n) ⦄ := by
  unfold wide.four_small_loop0_loop0_loop0_loop0
  refine index_loop _ (fun k (r : Std.Array Quad 8#usize) => ∀ t < 8, ∀ p < 4,
    Has G (cell r t p) t p (if t < s.val ∨ t = s.val ∧ p < k then n + 1 else n)) _ _ _ _ (by simp) (by simpa using h) ?_ ?_
  · intro p it it' r hp e h
    have hp : p.val < 4 := by simpa using hp
    simp only [wide.four_small_loop0_loop0_loop0_loop0.body, e, bind_tc_ok, lift, SIDE_val]
    step with get_spec x p (by simpa using hp) as ⟨a, ha⟩
    step as ⟨i3, h3⟩
    step as ⟨i4, h4⟩
    have l4 : i4.val < near.val.length := by omega
    step as ⟨q, hq⟩
    rw [← getElem!_pos near.val _ l4] at hq
    step with get_spec q p (by simpa using hp) as ⟨b, hb⟩
    step with get_spec r s (by simpa using hs) as ⟨row, hrow⟩
    step with get_spec row p (by simpa using hp) as ⟨c, hc⟩
    step as ⟨row', back, hrow', hback⟩
    rw [← getElem!_pos r.val _ (by simpa using hs), ← hrow] at hrow'
    step with upd_spec row' p _ (by simpa using hp) as ⟨z, hz⟩
    have va : a.val = u := by rw [ha, hx _ hp]
    have vb : b.val = w s p := by rw [hb, hq, show i4.val = 7 - s.val by omega, hw _ hs _ hp]
    have hc' := h s hs p hp
    rw [if_neg (by omega), cell, ← hrow, ← hc] at hc'
    obtain ⟨m1, m2⟩ := more c a b n hn hc'.2 (va ▸ bu) (vb ▸ bw _ _ hp)
    refine ⟨_, rfl, fun t ht p' hp' => ?_⟩
    have old := h t ht p' hp'
    rw [cell] at old ⊢
    rw [hback, set_get _ _ _ _ (by simpa using hs)]
    by_cases c1 : t = s.val
    · subst c1
      rw [if_pos rfl, hz, set_get _ _ _ _ (by simpa using hp), hrow']
      by_cases c2 : p' = p.val
      · subst c2
        rw [if_pos rfl, if_pos (by omega)]
        exact ⟨by rw [m1, hG, hc'.1, va, vb], m2⟩
      · rw [if_neg c2, hrow]; convert old using 1; split_ifs <;> omega
    · rw [if_neg c1]; convert old using 1; split_ifs <;> omega
  · intro it it' r e h
    simp only [wide.four_small_loop0_loop0_loop0_loop0.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, fun t ht p hp => ?_⟩
    have := h t ht p hp
    convert this using 1
    have : (4#usize).val = 4 := rfl
    split_ifs <;> omega
theorem four_rows (sums) (h : ∀ t < 8, ∀ p < 4, Has G (cell sums t p) t p n) :
    wide.four_small_loop0_loop0_loop0 ⟨0#usize, 8#usize⟩ sums x near ⦃ r => ∀ t < 8, ∀ p < 4, Has G (cell r t p) t p (n + 1) ⦄ := by
  unfold wide.four_small_loop0_loop0_loop0
  refine index_loop _ (fun k (r : Std.Array Quad 8#usize) => ∀ t < 8, ∀ p < 4, Has G (cell r t p) t p (if t < k then n + 1 else n)) _ _ _ _
    (by simp) (by simpa using h) ?_ ?_
  · intro s it it' r hs e h
    simp only [wide.four_small_loop0_loop0_loop0.body, e, bind_tc_ok]
    step with four_row G x near n hn ln u bu hx w bw hw hG s (by simpa using hs) r h as ⟨r', hr⟩
    exact ⟨_, rfl, hr⟩
  · intro it it' r e h
    simp only [wide.four_small_loop0_loop0_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, fun t ht p hp => by have := h t ht p hp; rwa [if_pos (by simpa using ht)] at this⟩
end

theorem slice_get {α : Type} [Inhabited α] (l : List α) (a b i : ℕ) (h : a + i < b) (hb : b ≤ l.length) : (l.slice a b)[i]! = l[a + i]! := by
  simp only [List.slice]
  rw [getElem!_pos _ _ (by simp; omega), getElem!_pos _ _ (by omega)]; simp

theorem four_small_spec (a : Ints) (b : Std.Array Quad 512#usize) (out) (x : Fin 256 → ℤ) (y : ℕ → Fin 256 → ℤ) (ha : IntsAre a.val x)
    (hb : ∀ n : ℕ, n < 512 → ∀ p < 4, (cell b n p).val = ext (y p) (255 - n)) (bx : ∀ i, |x i| < 2 ^ 29) (by' : ∀ p < 4, ∀ i, |y p i| ≤ 2 ^ 26) :
    wide.four_small a b out ⦃ r => ∀ p < 4, ∀ k : Fin 256, (cell r k.val p).val = spin x (y p) k ∧ |spin x (y p) k| ≤ 2 ^ 63 ⦄ := by
  unfold wide.four_small wide.four_small_loop0
  simp only [core.iter.traits.iterator.Iterator.step_by.trait_default, core.iter.traits.iterator.Iterator.step_by.default, N_val, SIDE_val]
  rw [if_neg (by decide)]
  simp only [bind_tc_ok]
  let G (k s p n : ℕ) : ℤ := ∑ i ∈ range n, atN x i * ext (y p) (k + s - i)
  refine step_loop _ (fun k (r : Std.Array Quad 256#usize) => 8 ∣ k ∧ ∀ t < k, ∀ p < 4, Has (G 0) (cell r t p) t p 256) _ _ _ _ _
    (by simp) (by simp) ⟨by simp, by simp⟩ ?_ ?_
  · rintro k it it' o hk e ⟨h8, h⟩
    have hk : k.val < 256 := by simpa using hk
    simp only [wide.four_small_loop0.body, e, bind_tc_ok, N_val, SIDE_val, lift]
    step as ⟨i0, h0⟩
    step as ⟨i1, h1⟩
    step as ⟨i2, h2⟩
    step as ⟨i3, h3⟩
    step as ⟨i4, h4⟩
    step as ⟨rows, hrows, lrows⟩
    have inner : wide.four_small_loop0_loop0 ⟨0#usize, 256#usize⟩ a rows (Array.repeat 8#usize (Array.repeat 4#usize 0#i64)) ⦃ r =>
        ∀ t < 8, ∀ p < 4, Has (G k) (cell r t p) t p 256 ⦄ := by
      unfold wide.four_small_loop0_loop0
      refine index_loop _ (fun n (r : Std.Array Quad 8#usize) => ∀ t < 8, ∀ p < 4, Has (G k) (cell r t p) t p n) _ _ _ _ (by simp) ?_ ?_ ?_
      · intro t ht p hp
        rw [cell, rep_get _ _ (by simpa using ht), rep_get _ _ (by simpa using hp)]; simp [Has, G]
      · intro i it it' r hi e h
        have hi : i.val < 256 := by simpa using hi
        simp only [wide.four_small_loop0_loop0.body, e, bind_tc_ok, SIDE_val]
        step with get_spec a i (by simpa using hi) as ⟨u, hu⟩
        step as ⟨q, hq⟩
        step as ⟨j, hj⟩
        have lr : j.val ≤ rows.length := by omega
        step as ⟨near, hnear, lnear⟩
        have f1 : ∀ p < 4, (q.val[p]!).val = atN x i := fun p hp => by rw [hq, rep_get _ _ (by simpa using hp), hu, ints_at ha _ hi]
        have lb : b.val.length = 512 := by simp
        have lr' : rows.val.length = i4.val - i1.val := lrows
        have f2 : ∀ s < 8, ∀ p < 4, ((near.val[7 - s]!).val[p]!).val = ext (y p) (k.val + s - i.val) := fun s hs p hp => by
          have := hb (i1.val + (i.val + (7 - s))) (by omega) p hp
          rw [show (255 : ℤ) - (i1.val + (i.val + (7 - s)) : ℕ) = k.val + s - i.val by omega, cell] at this
          rw [hnear, slice_get _ _ _ _ (by omega) (by omega), hrows, to_slice_val, slice_get _ _ _ _ (by omega) (by omega), this]
        have f3 : near.val.length = 8 := by have : near.val.length = j.val - i.val := lnear
                                            omega
        refine spec_bind (four_rows (G k) q near i hi f3 (atN x i) (bx _) f1 (fun s p => ext (y p) (k.val + s - i.val))
          (fun s p hp => ext_le (by' p hp) _) f2 (fun s p => sum_range_succ _ _) r h) fun r' hr => (spec_ok _).2 ?_
        exact ⟨_, rfl, hr⟩
      · intro it it' r e h
        simp only [wide.four_small_loop0_loop0.body, e, bind_tc_ok]
        exact (spec_ok _).2 ⟨_, rfl, h⟩
    step with inner as ⟨s, hs⟩
    step as ⟨i5, h5⟩
    step as ⟨m, back, hm, lm, hback⟩
    step as ⟨m', hm'⟩
    refine ⟨_, rfl, by simp; omega, fun t ht p hp => ?_⟩
    have ht : t < k.val + 8 := by simp at ht; omega
    rw [cell, hback, hm']
    by_cases c : t < k.val
    · rw [List.getElem!_setSlice!_prefix _ _ _ _ c]; exact h t c p hp
    · rw [List.getElem!_setSlice!_middle _ _ _ _ (by simp; omega)]
      have := hs (t - k.val) (by omega) p hp
      simp only [Has, G, cell] at this ⊢
      rw [show ((0 : ℕ) : ℤ) + t = k.val + (t - k.val : ℕ) by omega]
      simpa using this
  · rintro it it' o e ⟨-, h⟩
    simp only [wide.four_small_loop0.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, fun p hp k => ?_⟩
    obtain ⟨h1, h2⟩ := h k.val (by simp) p hp
    have : G 0 k p 256 = spin x (y p) k := by rw [spin_ext]; simp [G]
    rw [← this, ← h1]; exact ⟨rfl, h2.trans (by norm_num)⟩
end Dr

end Refine.Pingo
