import Refine.MoulinHelped.Core.Proof.Gauss.ScanBase
namespace Refine.Helped.Scan
open Rust hiding slice_eq array_eq
open moulin_core
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_core moulin_core.gauss

theorem tb (w : U64) (k : ℕ) : w.val.testBit k = (UScalar.bv w).getLsbD k := rfl
def Low (S : ℕ) (low : BitVec 64) : Prop := ∀ k < 64, low.getLsbD k = decide (k / S % 2 = 0)
theorem place_less {S k : ℕ} (hS : 0 < S) (h : S ≤ k) : k / S = (k - S) / S + 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_div_left _ hS, Nat.add_sub_cancel_left]
theorem odd_place {S k : ℕ} (hS : 0 < S) (h : ¬ k / S % 2 = 0) : S ≤ k ∧ (k - S) / S % 2 = 0 := by
  have h1 : S ≤ k := by
    by_contra c; rw [Nat.div_eq_of_lt (by omega)] at h; exact h rfl
  have := place_less hS h1
  omega
section
variable {S : ℕ} {low : BitVec 64} (a b : BitVec 64) {k : ℕ}
theorem blend_first (hS : 0 < S) (hl : Low S low) (hk : k < 64) : (a &&& low ||| b <<< S &&& ~~~low).getLsbD k =
    if k / S % 2 = 0 then a.getLsbD k else b.getLsbD (k - S) := by
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft, hl k hk]
  split
  · simp [*]
  · have := odd_place hS ‹_›; simp [*, Nat.not_lt.2 this.1]
theorem blend_second (hl : Low S low) (hk : k < 64) : (a >>> S &&& low ||| b &&& ~~~low).getLsbD k =
    if k / S % 2 = 0 then a.getLsbD (k + S) else b.getLsbD k := by
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_ushiftRight, hl k hk, Nat.add_comm S]
  split <;> simp [*]
theorem move_first (hS : 0 < S) (hl : Low S low) (hk : k < 64) : (a ^^^ ((a >>> S ^^^ b) &&& low) <<< S).getLsbD k =
    if k / S % 2 = 0 then a.getLsbD k else b.getLsbD (k - S) := by
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, hl (k - S) (by omega)]
  split
  · by_cases c : k < S
    · simp [c]
    · have := place_less hS (Nat.not_lt.1 c)
      simp [show ¬ (k - S) / S % 2 = 0 by omega]
  · have := odd_place hS ‹_›
    simp [hk, this.2, Nat.not_lt.2 this.1, Nat.add_sub_cancel' this.1]
theorem move_second (hl : Low S low) (hk : k < 64) : (b ^^^ (a >>> S ^^^ b) &&& low).getLsbD k =
    if k / S % 2 = 0 then a.getLsbD (k + S) else b.getLsbD k := by
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, hl k hk, Nat.add_comm S]
  generalize b.getLsbD k = y
  generalize a.getLsbD (k + S) = x
  split <;> cases x <;> cases y <;> simp [*]
end

theorem bit_set (l : List U64) {i : ℕ} (hi : i < l.length) (x : U64) (j k : ℕ) :
    bit (l.set i x) j k = if j = i then x.val.testBit k else bit l j k := by
  unfold bit
  split
  · subst j; simp [hi]
  · simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm ‹_›)]
theorem bit_get (l : List U64) {i : ℕ} (hi : i < l.length) (k : ℕ) : bit l i k = l[i].bv.getLsbD k := by
  simp [bit, hi, tb]
def Turned (G S C p : ℕ) (w r : List U64) : Prop := ∀ i < C, ∀ k < 64, bit r i k = if i / (2 * G) * G + i % G < p then
  bit w (i + G * (k / S % 2) - G * (i / G % 2)) (k + S * (i / G % 2) - S * (k / S % 2)) else bit w i k
theorem pair_turn {G S C p m : ℕ} {w r : List U64} {x y : U64} (hr : r.length = C) (hp : p < C / 2)
    (h : (G, C) ∈ [(4, 8), (2, 8), (1, 8), (8, 16), (4, 16), (2, 16), (1, 16)]) (hm : m = p / G * 2 * G + p % G)
    (hS : ∀ k < 64, k / S % 2 = 0 → k + S < 64) (hI : Turned G S C p w r)
    (hx : ∀ k < 64, x.val.testBit k = if k / S % 2 = 0 then bit r m k else bit r (m + G) (k - S))
    (hy : ∀ k < 64, y.val.testBit k = if k / S % 2 = 0 then bit r m (k + S) else bit r (m + G) k) :
    Turned G S C (p + 1) w ((r.set m x).set (m + G) y) := by
  have f : m + G < C ∧ 0 < G ∧ m / (2 * G) * G + m % G = p ∧ (m + G) / (2 * G) * G + (m + G) % G = p ∧ m / G % 2 = 0 ∧
      (m + G) / G % 2 = 1 ∧ ∀ i, i / (2 * G) * G + i % G = p → i = m ∨ i = m + G := by
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
    rcases h with h | h | h | h | h | h | h <;> obtain ⟨rfl, rfl⟩ := h <;> refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun i => ?_⟩ <;> omega
  obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ := f
  have a (k) (hk : k < 64) : bit r m k = bit w m k := by rw [hI m (by omega) k hk, if_neg (by omega)]
  have b (k) (hk : k < 64) : bit r (m + G) k = bit w (m + G) k := by rw [hI _ f1 k hk, if_neg (by omega)]
  intro i hi k hk
  rw [bit_set _ (by simp; omega), bit_set _ (by omega)]
  by_cases c : i = m + G
  · subst c
    rw [if_pos rfl, if_pos (by omega), hy k hk, f6]
    split
    · rw [a _ (hS k hk ‹_›)]; simp [*]
    · rw [b k hk, show k / S % 2 = 1 by omega]; simp
  · rw [if_neg c]
    by_cases c' : i = m
    · subst c'
      rw [if_pos rfl, if_pos (by omega), hx k hk, f5]
      split
      · rw [a k hk]; simp [*]
      · rw [b _ (by omega), show k / S % 2 = 1 by omega]; simp
    · have := f7 i
      rw [if_neg c', hI i hi k hk]
      exact if_congr (by omega) rfl rfl

theorem step_loop_spec (G : Usize) (S : U32) {C : Usize} (w : Array U64 C) (low : U64) (n : Usize) (hn : n.val = C.val / 2)
    (hS : 0 < S.val) (hS' : S.val < 64) (hS2 : ∀ k < 64, k / S.val % 2 = 0 → k + S.val < 64) (hl : Low S.val low.bv)
    (h : (G.val, C.val) ∈ [(4, 8), (2, 8), (1, 8), (8, 16), (4, 16), (2, 16), (1, 16)]) :
    scan.step_loop G S ⟨0#usize, n⟩ w low ⦃ r => Turned G.val S.val C.val n.val w.val r.val ⦄ := by
  unfold scan.step_loop
  refine span_loop _ (fun p r => Turned G.val S.val C.val p w.val r.val) _ _ _ _ (by simp) (by simp [Turned]) ?_ ?_
  · intro p it it' r _ hp e hI
    unfold scan.step_loop.body
    simp only [e, bind_tc_ok]
    have hG : 0 < G.val ∧ p.val / G.val * 2 * G.val + p.val % G.val + G.val < C.val ∧ C.val ≤ 16 ∧ p.val / G.val ≤ 8 := by
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
      rcases h with h | h | h | h | h | h | h <;> rw [h.1] <;> omega
    step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    rw [hi] at hi1
    have : i1.val * G.val ≤ 16 := by rw [hi1]; omega
    step as ⟨i2, hi2⟩
    step as ⟨i3, hi3⟩
    rw [hi1] at hi2
    step as ⟨m, hm⟩
    step as ⟨a, ha⟩
    step as ⟨i5, hi5⟩
    step as ⟨b, hb⟩
    have ea (k) : bit r.val m.val k = a.bv.getLsbD k := by rw [ha, bit_get]
    have eb (k) : bit r.val (m.val + G.val) k = b.bv.getLsbD k := by rw [hb, ← hi5, bit_get]
    split
    · step*
      refine ⟨_, rfl, ?_⟩
      rw [a1_post, words1_post, Array.set_val_eq, Array.set_val_eq, i15_post]
      refine pair_turn (by simp) (by omega) h (by omega) hS2 hI (fun k hk => ?_) fun k hk => ?_
      · rw [tb, i10_post1, i6_post1, i9_post1, i7_post1, i8_post, ea, eb]; exact blend_first _ _ hS hl hk
      · rw [tb, i16_post1, i12_post1, i14_post1, i11_post1, i13_post, ea, eb]; exact blend_second _ _ hl hk
    · step*
      refine ⟨_, rfl, ?_⟩
      rw [a1_post, words1_post, Array.set_val_eq, Array.set_val_eq, i10_post]
      refine pair_turn (by simp) (by omega) h (by omega) hS2 hI (fun k hk => ?_) fun k hk => ?_
      · simp only [U64.bv] at i8_post1
        rw [tb, i9_post1, i8_post1, moved_post1, i7_post1, i6_post1, ea, eb]; exact move_first _ _ hS hl hk
      · rw [tb, i11_post1, moved_post1, i7_post1, i6_post1, ea, eb]; exact move_second _ _ hl hk
  · intro it it' r e hI
    unfold scan.step_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hI⟩

theorem step_spec (G : Usize) (S : U32) {C : Usize} (w : Array U64 C)
    (h : (G.val, S.val, C.val) ∈ [(4, 32, 8), (2, 16, 8), (1, 8, 8), (4, 4, 8), (2, 2, 8), (1, 1, 8), (8, 8, 16), (4, 4, 16), (2, 2, 16), (1, 1, 16)]) :
    scan.step G S w ⦃ r => ∀ i < C.val, ∀ k < 64, bit r.val i k =
      bit w.val (i + G.val * (k / S.val % 2) - G.val * (i / G.val % 2)) (k + S.val * (i / G.val % 2) - S.val * (k / S.val % 2)) ⦄ := by
  have f : S.val ∈ [1, 2, 4, 8, 16, 32] ∧ (G.val, C.val) ∈ [(4, 8), (2, 8), (1, 8), (8, 16), (4, 16), (2, 16), (1, 16)] ∧
      ∀ i < C.val, i / (2 * G.val) * G.val + i % G.val < C.val / 2 := by
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
    rcases h with h | h | h | h | h | h | h | h | h | h <;> rw [h.1, h.2.1, h.2.2] <;> decide
  have g : ∀ s ∈ [1, 2, 4, 8, 16, 32], 0 < s ∧ s < 64 ∧ 1 <<< s % 2 ^ 64 = 2 ^ s ∧ 2 ^ s ≤ 2 ^ 32 ∧ (∀ k < 64, k / s % 2 = 0 → k + s < 64) ∧
      ∀ k < 64, ((2 ^ 64 - 1) / (2 ^ s + 1)).testBit k = decide (k / s % 2 = 0) := by decide +kernel
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := g _ f.1
  unfold scan.step
  step as ⟨i, hi⟩
  have hi : i.val = 2 ^ S.val := by rw [hi, ← g3]; simp [U64.size, U64.numBits]
  step as ⟨i1, hi1⟩
  step as ⟨low, hlow⟩
  step as ⟨n, hn⟩
  refine spec_mono (step_loop_spec G S w low n hn g1 g2 g5 (fun k hk => ?_) f.2.1) fun r hr i hi k hk => ?_
  · rw [← tb, hlow, hi1, hi, ← g6 k hk]; rfl
  · rw [hr i hi k hk, if_pos (hn ▸ f.2.2 i hi)]
theorem eight_spec (G : Usize) (bits : Array U64 512#usize) (first : Usize) (h : first.val + G.val * 7 < 512) :
    scan.eight G bits first ⦃ r => ∀ i < 8, r.val[i]! = bits.val[first.val + G.val * i]! ⦄ := by
  unfold scan.eight scan.eight_loop
  refine span_loop _ (fun p r => ∀ i < p, r.val[i]! = bits.val[first.val + G.val * i]!) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro p it it' r _ hp e hI
    unfold scan.eight_loop.body
    simp only [e, bind_tc_ok]
    have : G.val * p.val ≤ G.val * 7 := Nat.mul_le_mul_left _ (by scalar_tac)
    step*
    refine ⟨_, rfl, fun i hi => ?_⟩
    have := hI i
    by_cases c : i = p.val
    · subst c; simp_lists [a_post, i3_post, i2_post, i1_post]
    · rw [← this (by omega)]; simp_lists [a_post]
  · intro it it' r e hI
    unfold scan.eight_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hI⟩
theorem put_spec (G : Usize) {C : Usize} (bits : Array U64 512#usize) (first : Usize) (w : Array U64 C) (hG : 0 < G.val)
    (h : first.val + G.val * (C.val - 1) < 512) : scan.put G bits first w ⦃ r =>
      (∀ i < C.val, r.val[first.val + G.val * i]! = w.val[i]!) ∧
      ∀ n, (∀ i < C.val, n ≠ first.val + G.val * i) → r.val[n]! = bits.val[n]! ⦄ := by
  unfold scan.put scan.put_loop
  refine span_loop _ (fun p r => (∀ i < p, r.val[first.val + G.val * i]! = w.val[i]!) ∧
      ∀ n, (∀ i < p, n ≠ first.val + G.val * i) → r.val[n]! = bits.val[n]!) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro p it it' r _ hp e hI
    unfold scan.put_loop.body
    simp only [e, bind_tc_ok]
    have : G.val * p.val ≤ G.val * (C.val - 1) := Nat.mul_le_mul_left _ (by omega)
    step*
    have at' : i3.val = first.val + G.val * p.val := by omega
    refine ⟨_, rfl, fun i hi => ?_, fun n hn => ?_⟩
    · by_cases c : i = p.val
      · subst c; rw [← at']; simp_lists [a_post, i1_post]
      · have : G.val * i < G.val * p.val := Nat.mul_lt_mul_of_pos_left (by omega) hG
        rw [← hI.1 i (by omega)]; simp_lists [a_post]
    · have := hn p.val (by omega)
      rw [← hI.2 n fun i hi => hn i (by omega)]; simp_lists [a_post]
  · intro it it' r e hI
    unfold scan.put_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hI⟩
end Refine.Helped.Scan
