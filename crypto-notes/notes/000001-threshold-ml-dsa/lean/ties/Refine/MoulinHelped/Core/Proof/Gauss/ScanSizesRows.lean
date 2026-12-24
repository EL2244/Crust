import Refine.MoulinHelped.Core.Proof.Gauss.ScanSizesMath
namespace Refine.Helped.Scan
open Rust hiding slice_eq array_eq
open moulin_core
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_core moulin_core.gauss

theorem four {P : ℕ → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) : ∀ j < 4, P j := by
  intro j hj; interval_cases j <;> assumption
theorem at_spec {α : Type} [Inhabited α] {n : Usize} (a : Array α n) (i : Usize) (h : i.val < n.val) :
    Array.index_usize a i ⦃ x => x = a.val[i.val]! ⦄ := by
  step as ⟨x, e⟩
  rw [e, getElem!_pos a.val i.val (by simpa using h)]
theorem set_spec {α : Type} [Inhabited α] {n : Usize} (a : Array α n) (i : Usize) (x : α) (h : i.val < n.val) :
    Array.update a i x ⦃ r => ∀ k, r.val[k]! = if k = i.val then x else a.val[k]! ⦄ := by
  step as ⟨r, e⟩
  rename_i k
  have hl : a.val.length = n.val := by simp
  rw [e, Array.set_val_eq]
  split
  · subst k; simp [hl, h]
  · simp [List.getElem!_eq_getElem?_getD, Ne.symm ‹_›]
@[step] theorem row_spec (below : Array U64 2176#usize) (a : Usize) (h : a.val + 3 < 2176) :
    scan.row below a ⦃ r => ∀ j < 4, ∀ d, bit r.val j d = bit below.val (a.val + j) d ⦄ := by
  unfold scan.row
  step with at_spec as ⟨x0, e0⟩
  step as ⟨i1, h1⟩; step with at_spec as ⟨x1, e1⟩
  step as ⟨i2, h2⟩; step with at_spec as ⟨x2, e2⟩
  step as ⟨i3, h3⟩; step with at_spec as ⟨x3, e3⟩
  rw [h1] at e1; rw [h2] at e2; rw [h3] at e3
  refine four ?_ ?_ ?_ ?_ <;> intro d <;> unfold bit
  · rw [Nat.add_zero, ← e0]; rfl
  · rw [← e1]; rfl
  · rw [← e2]; rfl
  · rw [← e3]; rfl
@[step] theorem and_spec (a b : Array U64 4#usize) :
    scan.and a b ⦃ r => ∀ j < 4, ∀ d, bit r.val j d = (bit a.val j d && bit b.val j d) ⦄ := by
  unfold scan.and; step*
  have ha : a.val.length = 4 := by simp
  have hb : b.val.length = 4 := by simp
  refine four ?_ ?_ ?_ ?_ <;> intro d <;> simp [bit, Array.make, *, Nat.testBit_and]
@[step] theorem or_spec (a b : Array U64 4#usize) :
    scan.or a b ⦃ r => ∀ j < 4, ∀ d, bit r.val j d = (bit a.val j d || bit b.val j d) ⦄ := by
  unfold scan.or; step*
  have ha : a.val.length = 4 := by simp
  have hb : b.val.length = 4 := by simp
  refine four ?_ ?_ ?_ ?_ <;> intro d <;> simp [bit, Array.make, *, Nat.testBit_or]
@[step] theorem xor_spec (a b : Array U64 4#usize) :
    scan.xor a b ⦃ r => ∀ j < 4, ∀ d, bit r.val j d = (bit a.val j d ^^ bit b.val j d) ⦄ := by
  unfold scan.xor; step*
  have ha : a.val.length = 4 := by simp
  have hb : b.val.length = 4 := by simp
  refine four ?_ ?_ ?_ ?_ <;> intro d <;> simp [bit, Array.make, *, Nat.testBit_xor]
theorem rowBit_set {n : Usize} {a r : Array (Array U64 4#usize) n} {i : ℕ} {x} (h : ∀ k, r.val[k]! = if k = i then x else a.val[k]!)
    (k j d : ℕ) : rowBit r k j d = if k = i then bit x.val j d else rowBit a k j d := by
  unfold rowBit; rw [h]; split <;> rfl
theorem rowBit_repeat (n : Usize) (w : U64) {k j : ℕ} (hk : k < n.val) (hj : j < 4) (d : ℕ) :
    rowBit (Array.repeat n (Array.repeat 4#usize w)) k j d = w.val.testBit d := by
  simp [rowBit, bit, hk, hj]
  interval_cases j <;> rfl
theorem ones {d : ℕ} (h : d < 64) : (core.num.U64.MAX : U64).val.testBit d = true := by
  rw [show (core.num.U64.MAX : U64).val = 2 ^ 64 - 1 from rfl, Nat.testBit_two_pow_sub_one]; simpa using h

variable {below : Array U64 2176#usize} {x : ℕ → ℕ → ℕ}
theorem ended_spec (h : Sorted below x) (hx : ∀ j d, x j d < 2 ^ 128) :
    scan.ended below ⦃ r => ∀ p ≤ 32, ∀ j < 4, ∀ d < 64, rowBit r p j d = decide (x j d < 16 ^ p) ⦄ := by
  unfold scan.ended scan.ended_loop
  refine span_loop _ (fun k r => ∀ p ≤ 32, 32 ≤ p + k → ∀ j < 4, ∀ d < 64, rowBit r p j d = decide (x j d < 16 ^ p)) _ _ _ _
    (by simp) ?_ ?_ ?_
  · intro p hp h0 j hj d hd
    obtain rfl : p = 32 := by simp at h0; omega
    rw [rowBit_repeat _ _ (by simp) hj, ones hd]
    exact (decide_eq_true (hx j d)).symm
  · intro i it it' r _ hi e I
    simp only [scan.ended_loop.body, e, bind_tc_ok]
    have hi : i.val < 32 := by simpa using hi
    step as ⟨p, hp⟩
    step as ⟨p1, hp1⟩
    step with at_spec as ⟨a, ea⟩
    step as ⟨c, hc⟩
    have := placeAt_lt (p := p.val) (by omega)
    step as ⟨c1, hc1⟩
    step as ⟨c2, hc2⟩
    step as ⟨a1, e1⟩
    step as ⟨a2, e2⟩
    step with set_spec as ⟨a3, e3⟩
    refine ⟨_, rfl, fun q hq h0 j hj d hd => ?_⟩
    rw [rowBit_set e3]
    split
    · subst q
      have s := h 1 (by omega) p.val (by omega) j hj d hd
      have t := I (p.val + 1) (by omega) (by omega) j hj d hd
      rw [e2 j hj, e1 j hj, hc2, hc1, hc, show 128 + placeAt p.val + j = 128 * 1 + placeAt p.val + j from rfl, s, ea, hp1]
      unfold rowBit at t
      rw [t, ← Bool.decide_and]
      exact decide_eq_decide.2 (ended_succ _ _).symm
    · exact I q hq (by omega) j hj d hd
  · intro it it' r e I
    simp only [scan.ended_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, fun p hp => I p hp (by simp)⟩

theorem one_more_spec (h : Sorted below x) {p : ℕ} (hp : p < 32) (c : ℕ → ℕ) (digits : Array U64 2#usize)
    (hd : ∀ i < 8, (digits.val[i / 4]!).val / 2 ^ (16 * (i % 4)) % 2 ^ 16 = 128 * dig (c i) p + placeAt p)
    (less : Array (Array U64 4#usize) 8#usize)
    (hl : ∀ i < 8, ∀ j < 4, ∀ d < 64, rowBit less i j d = decide (x j d % 16 ^ p < c i % 16 ^ p)) :
    scan.one_more less digits below ⦃ r =>
      ∀ i < 8, ∀ j < 4, ∀ d < 64, rowBit r i j d = decide (x j d % 16 ^ (p + 1) < c i % 16 ^ (p + 1)) ⦄ := by
  unfold scan.one_more scan.one_more_loop
  refine span_loop _ (fun k r => ∀ i < 8, ∀ j < 4, ∀ d < 64, rowBit r i j d =
    decide (x j d % 16 ^ (if i < k then p + 1 else p) < c i % 16 ^ (if i < k then p + 1 else p))) _ _ _ _ (by simp) ?_ ?_ ?_
  · simpa using hl
  · intro i it it' r _ hi e I
    simp only [scan.one_more_loop.body, e, bind_tc_ok]
    have hi : i.val < 8 := by simpa using hi
    step as ⟨i1, h1⟩
    step with at_spec as ⟨w, ew⟩
    step as ⟨i3, h3⟩
    step as ⟨i4, h4⟩
    step as ⟨i5, h5, _⟩
    step as ⟨i6, h6⟩
    step as ⟨i7, h7⟩
    step as ⟨i8, h8⟩
    step as ⟨i9, h9⟩
    step as ⟨a, ha, _⟩
    have hv := dig_lt (c i.val) p
    have hp' := placeAt_lt hp
    have hat : a.val = 128 * dig (c i.val) p + placeAt p := by
      have m : 16 ≤ UScalarTy.Usize.numBits := by
        rcases System.Platform.numBits_eq with q | q <;> simp [UScalarTy.numBits, q]
      rw [ha, UScalar.val_and, h6, UScalar.cast_val_eq, show i9.val = 2044 by omega, mask_low _ m, h5, Nat.shiftRight_eq_div_pow,
        ew, h1, h4, h3, hd _ hi, mask_keeps _ hv _ hp]
    step as ⟨a0, e0⟩
    step as ⟨i10, h10⟩
    step as ⟨i11, h11⟩
    step as ⟨a1, e1⟩
    step with at_spec as ⟨a2, e2⟩
    step as ⟨a3, e3⟩
    step as ⟨a4, e4⟩
    step with set_spec as ⟨a5, e5⟩
    refine ⟨_, rfl, fun q hq j hj d hd => ?_⟩
    rw [rowBit_set e5]
    have t := I q hq j hj d hd
    split
    · subst q
      rw [if_neg (lt_irrefl _)] at t
      have s0 := h (dig (c i.val) p) (by omega) p hp j hj d hd
      have s1 := h (dig (c i.val) p + 1) (by omega) p hp j hj d hd
      unfold rowBit at t
      rw [e4 j hj, e3 j hj, e0 j hj, e1 j hj, e2, t, h11, h10, hat, s0,
        show 128 * dig (c i.val) p + placeAt p + 128 + j = 128 * (dig (c i.val) p + 1) + placeAt p + j by omega, s1,
        if_pos (Nat.lt_succ_self _), ← Bool.decide_and, ← Bool.decide_or]
      exact decide_eq_decide.2 (less_succ _ _ _).symm
    · rw [t]; simp only [show q < i.val + 1 ↔ q < i.val by omega]
  · intro it it' r e I
    simp only [scan.one_more_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, fun i hi j hj d hd => by rw [I i hi j hj d hd, if_pos (by simpa using hi)]⟩

theorem below_eight_spec (h : Sorted below x) (c : ℕ → ℕ) (g : Slice (Array U64 2#usize)) (hg : g.val.length ≤ 32)
    (hd : ∀ p < g.val.length, ∀ i < 8,
      ((g.val[p]!).val[i / 4]!).val / 2 ^ (16 * (i % 4)) % 2 ^ 16 = 128 * dig (c i) p + placeAt p) :
    scan.below_eight g below ⦃ r => ∀ i < 8, ∀ j < 4, ∀ d < 64,
      rowBit r i j d = decide (x j d % 16 ^ g.val.length < c i % 16 ^ g.val.length) ⦄ := by
  unfold scan.below_eight scan.below_eight_loop
  refine span_loop _ (fun p r => ∀ i < 8, ∀ j < 4, ∀ d < 64, rowBit r i j d = decide (x j d % 16 ^ p < c i % 16 ^ p)) _ _ _ _
    (by simp) ?_ ?_ ?_
  · intro i hi j hj d hd
    rw [rowBit_repeat _ _ (by simpa using hi) hj]
    simp [Nat.mod_one]
  · intro p it it' r _ hp e I
    simp only [scan.below_eight_loop.body, e, bind_tc_ok]
    have hp : p.val < g.val.length := by simpa using hp
    step as ⟨a, ea⟩
    have hd := hd p.val hp
    rw [getElem!_pos g.val p.val hp, ← ea] at hd
    refine spec_bind (one_more_spec h (by omega) c a hd r I) fun r' h' => (spec_ok _).2 ⟨_, rfl, h'⟩
  · intro it it' r e I
    simp only [scan.below_eight_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, I⟩

theorem carried_spec (s : Array (Array U64 4#usize) 8#usize) (last : Usize) (w : Array U64 4#usize) :
    scan.carried s last w ⦃ r => ∀ b < 8, ∀ j < 4, ∀ d, rowBit r b j d =
      (rowBit s b j d ^^ (decide (3 ≤ b ∧ last.val % 2 ^ b = 0) && bit w.val j d)) ⦄ := by
  unfold scan.carried scan.carried_loop
  refine span_loop _ (fun k r => ∀ b < 8, ∀ j < 4, ∀ d, rowBit r b j d =
    (rowBit s b j d ^^ (decide (3 ≤ b ∧ b < k ∧ last.val % 2 ^ b = 0) && bit w.val j d))) _ _ _ _ (by simp) ?_ ?_ ?_
  · intro b hb j hj d
    have : ¬ (3 ≤ b ∧ b < (3#usize : Usize).val ∧ last.val % 2 ^ b = 0) := fun c => absurd c.2.1 (not_lt.2 c.1)
    rw [decide_eq_false this]; simp
  · intro i it it' r h3 hi e I
    simp only [scan.carried_loop.body, e, bind_tc_ok]
    have hi : i.val < 8 := by simpa using hi
    have h3 : 3 ≤ i.val := by simpa using h3
    have nb : i.val < System.Platform.numBits := by rcases System.Platform.numBits_eq with q | q <;> omega
    step as ⟨i1, h1, _⟩
    have h1 : i1.val = 2 ^ i.val := by
      rw [h1, Nat.one_shiftLeft]
      refine Nat.mod_eq_of_lt (lt_of_lt_of_le (Nat.pow_lt_pow_right (by decide) hi) ?_)
      scalar_tac
    have : 0 < i1.val := by rw [h1]; positivity
    step as ⟨i2, h2⟩
    rw [h1] at h2
    split
    · have z : last.val % 2 ^ i.val = 0 := by rw [← h2]; scalar_tac
      step with at_spec as ⟨a, ea⟩
      step as ⟨a1, e1⟩
      step with set_spec as ⟨a2, e2⟩
      refine ⟨_, rfl, fun q hq j hj d => ?_⟩
      rw [rowBit_set e2]
      have t := I q hq j hj d
      split
      · subst q
        unfold rowBit at t
        rw [e1 j hj, ea, t]; simp [rowBit, h3, z]
      · rw [t]; simp only [show q < i.val + 1 ↔ q < i.val by omega]
    · have z : last.val % 2 ^ i.val ≠ 0 := by rw [← h2]; scalar_tac
      refine (spec_ok _).2 ⟨_, rfl, fun q hq j hj d => ?_⟩
      rw [I q hq j hj d]
      by_cases c : q = i.val
      · subst q; simp [z]
      · simp only [show q < i.val + 1 ↔ q < i.val by omega]
  · intro it it' r e I
    simp only [scan.carried_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, fun b hb j hj d => by rw [I b hb j hj d]; simp [hb]⟩
end Refine.Helped.Scan
