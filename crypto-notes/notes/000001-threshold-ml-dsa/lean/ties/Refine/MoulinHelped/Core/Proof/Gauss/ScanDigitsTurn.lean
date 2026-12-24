import Refine.MoulinHelped.Core.Proof.Gauss.ScanSizesRows
import Refine.MoulinHelped.Core.Proof.Gauss.ScanStep
namespace Refine.Helped.Scan
open Rust hiding slice_eq array_eq
open moulin_core
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_core moulin_core.gauss

abbrev Stepped (G S : ℕ) (w r : List U64) : Prop := ∀ i < 8, ∀ k < 64, bit r i k =
  bit w (i + G * (k / S % 2) - G * (i / G % 2)) (k + S * (i / G % 2) - S * (k / S % 2))
theorem turn_bytes {w a b c : List U64} (h1 : Stepped 4 32 w a) (h2 : Stepped 2 16 a b) (h3 : Stepped 1 8 b c) :
    ∀ i < 8, ∀ k < 64, bit c i k = bit w (k / 8) (8 * i + k % 8) := by
  intro i hi k hk
  rw [h3 i hi k hk, h2 _ (by omega) _ (by omega), h1 _ (by omega) _ (by omega)]
  congr 1 <;> revert i k <;> decide +kernel
theorem turn_bits {w a b c : List U64} (h1 : Stepped 4 4 w a) (h2 : Stepped 2 2 a b) (h3 : Stepped 1 1 b c) :
    ∀ i < 8, ∀ k < 64, bit c i k = bit w (k % 8) (8 * (k / 8) + i) := by
  intro i hi k hk
  rw [h3 i hi k hk, h2 _ (by omega) _ (by omega), h1 _ (by omega) _ (by omega)]
  congr 1 <;> revert i k <;> decide +kernel

def nib (a b c d : Bool) : ℕ := a.toNat + 2 * b.toNat + 4 * c.toNat + 8 * d.toNat
theorem not_bit (w : U64) {k : ℕ} (hk : k < 64) : (~~~w).val.testBit k = !w.val.testBit k := by
  rw [tb, tb]; simp [hk]
theorem two_spec (a b : U64) : scan.two a b ⦃ r => ∀ v < 5, ∀ k < 64,
    bit r.val v k = decide ((a.val.testBit k).toNat + 2 * (b.val.testBit k).toNat < v) ⦄ := by
  unfold scan.two
  simp only [lift, bind_tc_ok]
  refine (spec_ok _).2 fun v hv k hk => ?_
  have o := ones hk
  have n := fun w => not_bit w hk
  interval_cases v
  · exact (Nat.zero_testBit k).trans (by simp)
  · refine (n (a ||| b)).trans ?_
    rw [UScalar.val_or, Nat.testBit_or]; cases a.val.testBit k <;> cases b.val.testBit k <;> rfl
  · refine (n b).trans ?_
    cases a.val.testBit k <;> cases b.val.testBit k <;> rfl
  · refine (n (a &&& b)).trans ?_
    rw [UScalar.val_and, Nat.testBit_and]; cases a.val.testBit k <;> cases b.val.testBit k <;> rfl
  · refine o.trans ?_
    cases a.val.testBit k <;> cases b.val.testBit k <;> rfl
theorem below_two : ∀ v < 16, ∀ a b c d : Bool, (decide (c.toNat + 2 * d.toNat < v / 4) ||
    decide (c.toNat + 2 * d.toNat < v / 4 + 1) && decide (a.toNat + 2 * b.toNat < v % 4)) = decide (nib a b c d < v) := by
  decide +kernel
theorem digit_spec (below : Array U64 2176#usize) (a : Usize) (x y z w : U64) (ha : a.val < 128) :
    scan.digit below a x y z w ⦃ r => ∀ n, ∀ k < 64, bit r.val n k = if n % 128 = a.val ∧ 1 ≤ n / 128 ∧ n / 128 < 16 then
      decide (nib (x.val.testBit k) (y.val.testBit k) (z.val.testBit k) (w.val.testBit k) < n / 128) else bit below.val n k ⦄ := by
  unfold scan.digit scan.digit_loop
  step with two_spec as ⟨low, hl⟩
  step with two_spec as ⟨high, hh⟩
  refine span_loop _ (fun p r => ∀ n, ∀ k < 64, bit r.val n k = if n % 128 = a.val ∧ 1 ≤ n / 128 ∧ n / 128 < p then
      decide (nib (x.val.testBit k) (y.val.testBit k) (z.val.testBit k) (w.val.testBit k) < n / 128) else bit below.val n k)
    _ _ _ _ (by simp) (fun n k _ => (if_neg fun h => absurd (show n / 128 < 1 from h.2.2) (by omega)).symm) ?_ ?_
  · intro v it it' r h1 hv e hI
    have hv : v.val < 16 := hv
    have h1 : 1 ≤ v.val := h1
    unfold scan.digit_loop.body
    simp only [e, bind_tc_ok]
    step as ⟨i, ei⟩
    step with at_spec as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    step with at_spec as ⟨i4, e4⟩
    step as ⟨i5, e5⟩
    step with at_spec as ⟨i6, e6⟩
    simp only [lift, bind_tc_ok]
    step as ⟨i8, e8⟩
    step as ⟨i9, e9⟩
    step as ⟨i10, e10⟩
    step with set_spec as ⟨s, es⟩
    refine ⟨_, rfl, fun n k hk => ?_⟩
    have at' : i10.val = 128 * v.val + a.val := by rw [e10, e9, e8]
    by_cases c : n = i10.val
    · rw [if_pos (by omega), show n / 128 = v.val by omega, ← below_two _ hv, ← hh _ (by omega) k hk,
        ← hh _ (by omega) k hk, ← hl _ (by omega) k hk]
      simp only [bit, es, if_pos c, UScalar.val_or, UScalar.val_and, Nat.testBit_or, Nat.testBit_and, e1, e4, e6, ei, e3, e2, e5]
    · have := hI n k hk
      rw [bit, es, if_neg c, ← bit, this]
      exact if_congr (by omega) rfl rfl
  · intro it it' r e hI
    unfold scan.digit_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hI⟩

theorem digits_loop0_spec (bits : Array U64 512#usize) : scan.digits_loop0 ⟨0#usize, 64#usize⟩ bits ⦃ r =>
    ∀ n < 512, ∀ k < 64, bit r.val n k = bit bits.val (n % 64 + 64 * (k / 8)) (8 * (n / 64) + k % 8) ⦄ := by
  unfold scan.digits_loop0
  refine span_loop _ (fun p r => ∀ n < 512, ∀ k < 64, bit r.val n k =
      if n % 64 < p then bit bits.val (n % 64 + 64 * (k / 8)) (8 * (n / 64) + k % 8) else bit bits.val n k)
    _ _ _ _ (by simp) (fun n _ k _ => (if_neg (by simp)).symm) ?_ ?_
  · intro x it it' r _ hx e hI
    have hx : x.val < 64 := hx
    unfold scan.digits_loop0.body
    simp only [e, bind_tc_ok]
    step with eight_spec as ⟨w, ew⟩
    obtain ⟨w1, q1, e1⟩ := spec_imp_exists (step_spec 4#usize 32#u32 w (by decide))
    obtain ⟨w2, q2, e2⟩ := spec_imp_exists (step_spec 2#usize 16#u32 w1 (by decide))
    obtain ⟨w3, q3, e3⟩ := spec_imp_exists (step_spec 1#usize 8#u32 w2 (by decide))
    simp only [q1, q2, q3, bind_tc_ok]
    step with put_spec as ⟨s, es, es'⟩
    have t := turn_bytes e1 e2 e3
    refine ⟨_, rfl, fun n hn k hk => ?_⟩
    by_cases c : n % 64 = x.val
    · have := es (n / 64) (by show _ < 8; omega)
      rw [show x.val + 64 * (n / 64) = n by omega] at this
      rw [if_pos (by omega), bit, this, ← bit, t _ (by omega) k hk, bit, ew _ (by omega), ← bit, hI _ (by omega) _ (by omega),
        if_neg (by omega), c]
    · rw [bit, es' n fun i _ => by omega, ← bit, hI n hn k hk]
      exact if_congr (by omega) rfl rfl
  · intro it it' r e hI
    unfold scan.digits_loop0.body
    simp only [e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, fun n hn k hk => ?_⟩
    exact (hI n hn k hk).trans (if_pos (show n % 64 < 64 by omega))
end Refine.Helped.Scan
