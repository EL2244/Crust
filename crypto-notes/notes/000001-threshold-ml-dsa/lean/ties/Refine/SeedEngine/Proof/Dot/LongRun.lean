import Refine.SeedEngine.Proof.Dot.Base
/-! # Sums over pairs of planes -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.Dots
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Refine.SeedEngine.Proof Finset
open seed_engine.program hiding Ring Unit
open Terms

/-- Bit t of the sum of products over some pairs of planes. -/
def pairSum (a b : List U64) (pairs : List (Usize × Usize)) (t : ℕ) : K :=
  (pairs.map fun p => bitK (bit a (64 * p.1.val + t)) * bitK (bit b (64 * p.2.val + t))).sum
/-- Each plane of len words lies inside its vector. -/
def Fits (la lb len : ℕ) (pairs : List (Usize × Usize)) : Prop := ∀ p ∈ pairs, p.1.val + len ≤ la ∧ p.2.val + len ≤ lb

theorem words_spec {N : Usize} (sum : Array U64 N) (x y : Slice U64) (hx : x.val.length = N.val) (hy : y.val.length = N.val) :
    terms.dot.run_loop0_loop0 ⟨0#usize, N⟩ sum x y ⦃ r => ∀ t < 64 * N.val, bit r.val t = (bit sum.val t ^^ (bit x.val t && bit y.val t)) ⦄ := by
  unfold terms.dot.run_loop0_loop0
  have ls : sum.val.length = N.val := by simp
  refine spec_mono (write_loop (·.val) _ (fun j v => v.val = (sum.val[j]!).val ^^^ ((x.val[j]!).val &&& (y.val[j]!).val)) _ sum
    (by omega) ?_ ?_) ?_
  · rintro i it it' s hi e l p
    simp only [terms.dot.run_loop0_loop0.body, e, bind_tc_ok]
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    step as ⟨z, hz⟩
    step as ⟨u, hu⟩
    step as ⟨v, hv⟩
    step as ⟨s', hs⟩
    refine ⟨_, v, rfl, by simp [hs], ?_⟩
    rw [← p, getElem!_pos s.val _ (by omega), getElem!_pos x.val _ (by omega), getElem!_pos y.val _ (by omega), ← ha, ← hb, ← hu, hv,
      UScalar.val_xor, hz, UScalar.val_and]
  · rintro it it' s e
    simp [terms.dot.run_loop0_loop0.body, e]
  · rintro r ⟨l, p, -⟩ t h
    rw [bit_eq, bit_eq, bit_eq, bit_eq, p _ (by omega), Nat.testBit_xor, Nat.testBit_and]

theorem bit_part {l : List U64} {a n t : ℕ} (h : t < 64 * n) : bit ((l.drop a).take n) t = bit l (64 * a + t) := by
  rw [bit_eq, bit_eq, Nat.mul_add_div (by norm_num), Nat.mul_add_mod]
  congr 2
  simp only [List.getElem!_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop, if_pos (show t / 64 < n by omega)]

theorem run_spec (N : Usize) (a b : Slice U64) (pairs : Slice (Usize × Usize)) (place : Usize) (out : Slice U64) {len : ℕ}
    (hf : Fits a.val.length b.val.length len pairs.val) (hl : place.val + N.val ≤ len) (ho : out.val.length = len) :
    terms.dot.run N a b pairs place out ⦃ r => r.val.length = len ∧ ∀ t, bitK (bit r.val t) =
      if 64 * place.val ≤ t ∧ t < 64 * (place.val + N.val) then pairSum a.val b.val pairs.val t else bitK (bit out.val t) ⦄ := by
  have pa := a.property
  have pb := b.property
  have po := out.property
  unfold terms.dot.run terms.dot.run_loop0
  dsimp only
  refine spec_bind (index_loop _ (fun k (r : Array U64 N) => ∀ t < 64 * N.val,
      bitK (bit r.val t) = pairSum a.val b.val (pairs.val.take k) (64 * place.val + t))
      (fun r => ∀ t < 64 * N.val, bitK (bit r.val t) = pairSum a.val b.val pairs.val (64 * place.val + t)) _ _ _ (by simp)
      (fun t _ => by rw [Array.repeat_val, bit_zeros]; simp [pairSum]) ?_ ?_) fun sum hsum => ?_
  · rintro k it it' s hk e g
    have hk' : k.val < pairs.val.length := by simpa using hk
    simp only [terms.dot.run_loop0.body, e, bind_tc_ok]
    step as ⟨x, y, hxy⟩
    obtain ⟨f1, f2⟩ := hf (x, y) (hxy ▸ List.getElem_mem hk')
    dsimp only at f1 f2
    step as ⟨i1, e1⟩
    step as ⟨s1, g1, g2⟩
    have : N.val ≤ s1.val.length := by have : s1.val.length = _ := g2; simp at this; omega
    step as ⟨u, g3, g4⟩
    step as ⟨x', y', hxy'⟩
    obtain ⟨rfl, rfl⟩ : x' = x ∧ y' = y := Prod.mk.inj (hxy'.trans hxy.symm)
    step as ⟨i3, e3⟩
    step as ⟨s2, g5, g6⟩
    have : N.val ≤ s2.val.length := by have : s2.val.length = _ := g6; simp at this; omega
    step as ⟨v, g7, g8⟩
    refine spec_bind (words_spec s u v g4 g8) fun r hr => ?_
    refine spec_ok _ |>.2 ⟨_, rfl, fun t ht => ?_⟩
    have bu : bit u.val t = bit a.val (64 * x'.val + (64 * place.val + t)) := by
      rw [g3, g1, List.slice, List.drop_zero, Nat.sub_zero, bit_part ht, e1, Nat.mul_add, Nat.add_assoc]
    have bv : bit v.val t = bit b.val (64 * y'.val + (64 * place.val + t)) := by
      rw [g7, g5, List.slice, List.drop_zero, Nat.sub_zero, bit_part ht, e3, Nat.mul_add, Nat.add_assoc]
    rw [hr t ht, bitK_xor, bitK_and, g t ht, bu, bv, List.take_succ_eq_append_getElem hk', ← hxy]
    simp [pairSum]
  · rintro it it' s e g
    simp only [terms.dot.run_loop0.body, e, bind_tc_ok]
    exact spec_ok _ |>.2 ⟨_, rfl, by simpa using g⟩
  · step as ⟨i1, e1⟩
    step as ⟨into, back, b1, b2, b3⟩
    have li : into.val.length = N.val := by have : into.val.length = _ := b2; omega
    simp only [lift, bind_tc_ok]
    step as ⟨s2, h2⟩
    have hs : (back s2).val = out.val.setSlice! place.val sum.val := by rw [b3, h2]; simp
    have ls : sum.val.length = N.val := by simp
    refine ⟨by rw [hs, List.length_setSlice!, ho], fun t => ?_⟩
    rw [hs, bit_setSlice (by omega), ls]
    split
    · rw [hsum _ (by omega)]; congr 1; omega
    · rfl

theorem runs_spec (a b : Slice U64) (pairs : Slice (Usize × Usize)) (row : Slice U64)
    (hf : Fits a.val.length b.val.length row.val.length pairs.val) (h4 : 4 ∣ row.val.length) :
    terms.dot.runs a b pairs row ⦃ r => r.val.length = row.val.length ∧
      ∀ t < 64 * row.val.length, bitK (bit r.val t) = pairSum a.val b.val pairs.val t ⦄ := by
  have po := row.property
  unfold terms.dot.runs terms.dot.runs_loop
  have lw : row.len.val = row.val.length := by simp
  refine loop.spec_decr_nat (fun s => row.val.length - s.2.val) (fun s => s.2.val ≤ row.val.length ∧ 4 ∣ s.2.val ∧
    s.1.val.length = row.val.length ∧ ∀ t < 64 * s.2.val, bitK (bit s.1.val t) = pairSum a.val b.val pairs.val t)
    _ _ _ ?_ ⟨by simp, by simp, rfl, by simp⟩
  rintro ⟨s, k⟩ ⟨h1, h2, h3, h5⟩
  dsimp only at h1 h2 h3 h5
  simp only [terms.dot.runs_loop.body]
  split
  · have ht : k.val < row.val.length := by scalar_tac
    step as ⟨i, hi⟩
    split
    · have : k.val + 16 ≤ row.val.length := by scalar_tac
      refine spec_bind (run_spec 16#usize a b pairs k s hf (by simpa) h3) fun r ⟨g1, g2⟩ => ?_
      step as ⟨k', hk⟩
      refine ⟨by omega, by omega, g1, fun t h => ?_, by omega⟩
      rw [g2]
      split
      · rfl
      · rename_i c; exact h5 t (by simp at c; omega)
    · have : k.val + 4 ≤ row.val.length := by omega
      refine spec_bind (run_spec 4#usize a b pairs k s hf (by simpa) h3) fun r ⟨g1, g2⟩ => ?_
      step as ⟨k', hk⟩
      refine ⟨by omega, by omega, g1, fun t h => ?_, by omega⟩
      rw [g2]
      split
      · rfl
      · rename_i c; exact h5 t (by simp at c; omega)
  · have : ¬ k.val < row.val.length := by scalar_tac
    exact spec_ok _ |>.2 ⟨h3, fun t ht => h5 t (by omega)⟩

/-- Bit t of the sum of products of the planes of two units, if both are there. -/
def unitSum (a b : List U64) (m len : ℕ) : Option Usize → Option Usize → ℕ → K
  | some x, some y, t => ∑ c ∈ range m, bitK (bit a (64 * (x.val + c * len) + t)) * bitK (bit b (64 * (y.val + c * len) + t))
  | _, _, _ => 0

theorem add_term_spec (W : Words64) (a b : List U64) (x y : Option Usize) (m len : Usize) (pairs : alloc.vec.Vec (Usize × Usize))
    (ha : a.length ≤ Usize.max) (hb : b.length ≤ Usize.max) (hx : ∀ u ∈ x, u.val + m.val * len.val ≤ a.length)
    (hy : ∀ u ∈ y, u.val + m.val * len.val ≤ b.length) (hf : Fits a.length b.length len.val pairs.val)
    (hl : pairs.val.length + m.val < 2 ^ 60) : terms.dot.add_term x y m len pairs ⦃ r => r.val.length ≤ pairs.val.length + m.val ∧
      Fits a.length b.length len.val r.val ∧ ∀ t, pairSum a b r.val t = pairSum a b pairs.val t + unitSum a b m.val len.val x y t ⦄ := by
  have big := umax W
  unfold terms.dot.add_term
  cases x with
  | none => exact spec_ok _ |>.2 ⟨by omega, hf, by simp [unitSum]⟩
  | some x => cases y with
    | none => exact spec_ok _ |>.2 ⟨by omega, hf, by simp [unitSum]⟩
    | some y =>
      have h1 := hx x rfl
      have h2 := hy y rfl
      dsimp only
      unfold terms.dot.add_units terms.dot.add_units_loop
      refine index_loop _ (fun k (r : alloc.vec.Vec (Usize × Usize)) => r.val.length = pairs.val.length + k ∧
        Fits a.length b.length len.val r.val ∧
        ∀ t, pairSum a b r.val t = pairSum a b pairs.val t + unitSum a b k len.val (some x) (some y) t) _ _ _ _ (by simp)
        ⟨rfl, hf, by simp [unitSum]⟩ ?_ ?_
      · rintro c it it' s hc e ⟨g1, g2, g3⟩
        have p := plane_le (w := len.val) hc
        simp only [terms.dot.add_units_loop.body, e, bind_tc_ok]
        step as ⟨i, e0⟩
        step as ⟨i1, e1⟩
        step as ⟨i2, e2⟩
        step as ⟨i3, e3⟩
        step as ⟨r, hr⟩
        refine ⟨_, rfl, by simp [hr, g1]; omega, fun q hq => ?_, fun t => ?_⟩
        · rw [hr] at hq
          rcases List.mem_append.1 hq with h | h
          · exact g2 q h
          · obtain rfl : q = (i1, i3) := by simpa using h
            dsimp only; omega
        · have := g3 t
          simp only [pairSum, unitSum] at this ⊢
          rw [hr, List.map_append, List.sum_append, this, sum_range_succ, add_assoc]
          simp [e1, e3, e0, e2]
      · rintro it it' s e ⟨g1, g2, g3⟩
        simp only [terms.dot.add_units_loop.body, e, bind_tc_ok]
        exact spec_ok _ |>.2 ⟨_, rfl, by omega, g2, g3⟩

theorem pair_spec (W : Words64) (a b : List U64) (left right : Slice (Option Usize)) (m len : Usize) (pairs : alloc.vec.Vec (Usize × Usize))
    (ha : a.length ≤ Usize.max) (hb : b.length ≤ Usize.max) (hl : left.val.length = right.val.length) (hn : left.val.length ≤ 2 ^ 20)
    (h8 : m.val ≤ 8) (hx : ∀ x ∈ left.val, ∀ u ∈ x, u.val + m.val * len.val ≤ a.length)
    (hy : ∀ y ∈ right.val, ∀ u ∈ y, u.val + m.val * len.val ≤ b.length) :
    terms.dot.pair left right m len pairs ⦃ r => Fits a.length b.length len.val r.val ∧
      ∀ t, pairSum a b r.val t = ∑ i ∈ range left.val.length, unitSum a b m.val len.val left.val[i]! right.val[i]! t ⦄ := by
  unfold terms.dot.pair terms.dot.pair_loop
  simp only [alloc.vec.Vec.clear, bind_tc_ok]
  refine index_loop _ (fun k (r : alloc.vec.Vec (Usize × Usize)) => r.val.length ≤ 8 * k ∧ Fits a.length b.length len.val r.val ∧
    ∀ t, pairSum a b r.val t = ∑ i ∈ range k, unitSum a b m.val len.val left.val[i]! right.val[i]! t) _ _ _ _ (by simp)
    ⟨by simp, by simp [Fits], by simp [pairSum]⟩ ?_ ?_
  · rintro k it it' s hk e ⟨g1, g2, g3⟩
    have hk' : k.val < left.val.length := by simpa using hk
    simp only [terms.dot.pair_loop.body, e, bind_tc_ok]
    step as ⟨x, ex⟩
    step as ⟨y, ey⟩
    refine spec_bind (add_term_spec W a b x y m len s ha hb (hx x (ex ▸ List.getElem_mem _)) (hy y (ey ▸ List.getElem_mem _)) g2 (by omega))
      fun r ⟨k1, k2, k3⟩ => ?_
    refine spec_ok _ |>.2 ⟨_, rfl, by omega, k2, fun t => ?_⟩
    rw [k3, g3, sum_range_succ, getElem!_pos left.val _ hk', getElem!_pos right.val _ (by omega), ← ex, ← ey]
  · rintro it it' s e ⟨g1, g2, g3⟩
    simp only [terms.dot.pair_loop.body, e, bind_tc_ok]
    exact spec_ok _ |>.2 ⟨_, rfl, g2, by simpa using g3⟩

end Refine.SeedEngine.Batch.Proof.Dots
