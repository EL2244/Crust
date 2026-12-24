import Rust.Proof.Steps

/-! Splits of slices, and windows written back, on sequences. -/

open Aeneas Aeneas.Std Result

namespace FrodoAsm.Verus.Kem

variable [Unspecified]

theorem split8 (s : Aeneas.Std.Slice U8) (n : Usize) (h : n.val ≤ s.length) :
    core.slice.Slice.split_at s n ⦃ a b => a.length = n.val ∧ b.length = s.length - n.val ∧
      by8 a.val = Seq.take (by8 s.val) n.val ∧ by8 b.val = Seq.skip (by8 s.val) n.val ⦄ := by
  apply WP.spec_mono (core.slice.Slice.split_at.spec s n h)
  rintro ⟨a, b⟩ ⟨h1, h2, h3, h4⟩
  exact ⟨h1, h2, by rw [h3, by8_take _ h], by rw [h4, by8_drop _ h]⟩

theorem split8_mut (s : Aeneas.Std.Slice U8) (n : Usize) (h : n.val ≤ s.length) :
    core.slice.Slice.split_at_mut s n ⦃ r back => r.1.length = n.val ∧ r.2.length = s.length - n.val ∧
      by8 r.1.val = Seq.take (by8 s.val) n.val ∧ by8 r.2.val = Seq.skip (by8 s.val) n.val ∧
      ∀ a b, a.length = n.val → b.length = s.length - n.val →
        by8 (back (a, b)).val = Seq.add (by8 a.val) (by8 b.val) ∧ (back (a, b)).length = s.length ⦄ := by
  apply WP.spec_mono (core.slice.Slice.split_at_mut.spec s n h)
  rintro ⟨⟨a, b⟩, back⟩ ⟨h1, h2, h3, h4, h5⟩
  refine ⟨h1, h2, by rw [h3, by8_take _ h], by rw [h4, by8_drop _ h], fun x y hx hy => ?_⟩
  obtain ⟨e, l⟩ := h5 x y hx hy
  exact ⟨by rw [e, by8_append], l⟩

theorem from_slice8 {n : Usize} (a : Aeneas.Std.Array U8 n) (s : Aeneas.Std.Slice U8) (h : s.length = n.val) :
    by8 (Aeneas.Std.Array.from_slice a s).val = by8 s.val := by
  rw [Aeneas.Std.Array.from_slice_val _ _ h]

theorem split64 (s : Aeneas.Std.Slice U64) (n : Usize) (h : n.val ≤ s.length) :
    core.slice.Slice.split_at s n ⦃ a b => a.length = n.val ∧ b.length = s.length - n.val ∧
      by64 a.val = Seq.take (by64 s.val) n.val ∧ by64 b.val = Seq.skip (by64 s.val) n.val ⦄ := by
  apply WP.spec_mono (core.slice.Slice.split_at.spec s n h)
  rintro ⟨a, b⟩ ⟨h1, h2, h3, h4⟩
  exact ⟨h1, h2, by rw [h3, by64_take _ h], by rw [h4, by64_drop _ h]⟩

theorem split64_mut (s : Aeneas.Std.Slice U64) (n : Usize) (h : n.val ≤ s.length) :
    core.slice.Slice.split_at_mut s n ⦃ r back => r.1.length = n.val ∧ r.2.length = s.length - n.val ∧
      by64 r.1.val = Seq.take (by64 s.val) n.val ∧ by64 r.2.val = Seq.skip (by64 s.val) n.val ∧
      ∀ a b, a.length = n.val → b.length = s.length - n.val →
        by64 (back (a, b)).val = Seq.add (by64 a.val) (by64 b.val) ∧ (back (a, b)).length = s.length ⦄ := by
  apply WP.spec_mono (core.slice.Slice.split_at_mut.spec s n h)
  rintro ⟨⟨a, b⟩, back⟩ ⟨h1, h2, h3, h4, h5⟩
  refine ⟨h1, h2, by rw [h3, by64_take _ h], by rw [h4, by64_drop _ h], fun x y hx hy => ?_⟩
  obtain ⟨e, l⟩ := h5 x y hx hy
  exact ⟨by rw [e, by64_append], l⟩

theorem from_slice64 {n : Usize} (a : Aeneas.Std.Array U64 n) (s : Aeneas.Std.Slice U64) (h : s.length = n.val) :
    by64 (Aeneas.Std.Array.from_slice a s).val = by64 s.val := by
  rw [Aeneas.Std.Array.from_slice_val _ _ h]

variable {α : Type} [Inhabited α]

theorem window_read (s : Seq α) {i m : Int} (h0 : 0 ≤ i) (h1 : 0 ≤ m) (h : i + m ≤ Seq.len s) :
    Seq.take (Seq.skip s i) m = Seq.subrange s i (i + m) := by
  apply Seq.ext <;> grind

theorem window_write (s t : Seq α) {i m : Int} (h0 : 0 ≤ i) (h1 : 0 ≤ m) (h : i + m ≤ Seq.len s) :
    Seq.add (Seq.take s i) (Seq.add t (Seq.skip (Seq.skip s i) m)) =
      Seq.add (Seq.add (Seq.take s i) t) (Seq.skip s (i + m)) := by
  have : Seq.skip (Seq.skip s i) m = Seq.skip s (i + m) := by apply Seq.ext <;> grind
  rw [this]; simp only [Seq.add, List.append_assoc]

theorem take_splice (s t u : Seq α) {i j : Int} (h0 : 0 ≤ j) (h1 : j ≤ i) (h : i ≤ Seq.len s) :
    Seq.take (Seq.add (Seq.add (Seq.take s i) t) u) j = Seq.take s j := by
  apply Seq.ext <;> grind

theorem take_take (s : Seq α) {i j : Int} (h0 : 0 ≤ j) (h1 : j ≤ i) (h : i ≤ Seq.len s) :
    Seq.take (Seq.take s i) j = Seq.take s j := by
  apply Seq.ext <;> grind

theorem skip_take (s : Seq α) {i j : Int} (h0 : 0 ≤ i) (h1 : i ≤ j) (h : j ≤ Seq.len s) :
    Seq.skip (Seq.take s j) i = Seq.subrange s i j := by
  apply Seq.ext <;> grind

theorem sub_take (s : Seq α) {i j k : Int} (h0 : 0 ≤ i) (h1 : i ≤ j) (h2 : j ≤ k) (h : k ≤ Seq.len s) :
    Seq.subrange (Seq.take s k) i j = Seq.subrange s i j := by
  apply Seq.ext <;> grind

theorem sub_add (s t : Seq α) {d i j : Int} (hd : Seq.len s = d) (h0 : d ≤ i) (h1 : i ≤ j) (h : j ≤ d + Seq.len t) :
    Seq.subrange (Seq.add s t) i j = Seq.subrange t (i - d) (j - d) := by
  apply Seq.ext <;> grind

theorem mid_splice (s t u : Seq α) {i j : Int} (h0 : 0 ≤ i) (h : i ≤ Seq.len s) (hj : j = i + Seq.len t) :
    Seq.subrange (Seq.add (Seq.add (Seq.take s i) t) u) i j = t := by
  apply Seq.ext <;> grind

theorem len_splice (s t : Seq α) {i j : Int} (h0 : 0 ≤ i) (h : j ≤ Seq.len s) (hj : j = i + Seq.len t) :
    Seq.len (Seq.add (Seq.add (Seq.take s i) t) (Seq.skip s j)) = Seq.len s := by
  grind

theorem len_take (s : Seq α) {i : Int} (h0 : 0 ≤ i) (h : i ≤ Seq.len s) : (Seq.len (Seq.take s i) : Int) = i := by
  grind

theorem len_sub (s : Seq α) {i j : Int} (h0 : 0 ≤ i) (h1 : i ≤ j) (h : j ≤ Seq.len s) :
    (Seq.len (Seq.subrange s i j) : Int) = j - i := Seq.len_subrange s i j h0 h1 h

theorem take_add_skip (s : Seq α) {i : Int} (h0 : 0 ≤ i) (h : i ≤ Seq.len s) :
    Seq.add (Seq.take s i) (Seq.skip s i) = s := by
  apply Seq.ext <;> grind

theorem skip_eq_sub (s : Seq α) (i : Int) : Seq.skip s i = Seq.subrange s i (Seq.len s) := rfl

/-- Two mutable splits give a window. -/
theorem win8 {s s0 r w s1 : Aeneas.Std.Slice U8} {i m : Nat}
    {back back1 : Aeneas.Std.Slice U8 × Aeneas.Std.Slice U8 → Aeneas.Std.Slice U8} (h : i + m ≤ s.length)
    (a1 : s0.length = i) (a2 : r.length = s.length - i) (a3 : by8 s0.val = Seq.take (by8 s.val) i)
    (a4 : by8 r.val = Seq.skip (by8 s.val) i)
    (a5 : ∀ a b, a.length = i → b.length = s.length - i →
      by8 (back (a, b)).val = Seq.add (by8 a.val) (by8 b.val) ∧ (back (a, b)).length = s.length)
    (b1 : w.length = m) (b2 : s1.length = r.length - m) (b3 : by8 w.val = Seq.take (by8 r.val) m)
    (b4 : by8 s1.val = Seq.skip (by8 r.val) m)
    (b5 : ∀ a b, a.length = m → b.length = r.length - m →
      by8 (back1 (a, b)).val = Seq.add (by8 a.val) (by8 b.val) ∧ (back1 (a, b)).length = r.length) :
    by8 w.val = Seq.subrange (by8 s.val) i (i + m) ∧ ∀ t : Aeneas.Std.Slice U8, t.length = m →
      by8 (back (s0, back1 (t, s1))).val =
        Seq.add (Seq.add (Seq.take (by8 s.val) i) (by8 t.val)) (Seq.skip (by8 s.val) (i + m)) ∧
      (back (s0, back1 (t, s1))).length = s.length := by
  have hl : (i : Int) + m ≤ Seq.len (by8 s.val) := by rw [len_by8]; exact_mod_cast h
  refine ⟨by rw [b3, a4, window_read _ (by omega) (by omega) hl], fun t ht => ?_⟩
  obtain ⟨e1, l1⟩ := b5 t s1 ht b2
  obtain ⟨e2, l2⟩ := a5 s0 _ a1 (l1.trans a2)
  exact ⟨by rw [e2, e1, a3, b4, a4, window_write _ _ (by omega) (by omega) hl], l2⟩

/-- Two shared splits give a window. -/
theorem read8 {s r w : Aeneas.Std.Slice U8} {i m : Nat} (h : i + m ≤ s.length)
    (a4 : by8 r.val = Seq.skip (by8 s.val) i) (b3 : by8 w.val = Seq.take (by8 r.val) m) :
    by8 w.val = Seq.subrange (by8 s.val) i (i + m) := by
  rw [b3, a4, window_read _ (by omega) (by omega) (by rw [len_by8]; exact_mod_cast h)]

theorem set_facts (set : ParamSet) :
    valid_n (params set).n ∧ ((params set).log_q = 15 ∨ (params set).log_q = 16) ∧
    (rate set = 136 ∨ rate set = 168) ∧ c2_len (params set) = 8 * (params set).log_q ∧
    (packed_len (params set) : Int) = packed_width (params set) (params set).n ∧
    pk_len (params set) = 16 + packed_len (params set) ∧
    8 * packed_len (params set) = (params set).log_q * ((params set).n * 8) := by
  obtain ⟨l, g, e⟩ := set
  cases l <;> cases g <;> cases e <;> decide +kernel

theorem small_len : fastfrodo.frodo.params.SMALL_LEN.val = 128 := by
  unfold fastfrodo.frodo.params.SMALL_LEN; rfl

theorem group0 (s : Seq u64) : group s 0 = Seq.take s 25 := by simp [group, Seq.take]
theorem group1 (s : Seq u64) (h : Seq.len s = 50) : group s 1 = Seq.skip s 25 := by
  simp [group, Seq.skip, h]
theorem group_add (x y : Seq u64) (hx : Seq.len x = 25) (hy : Seq.len y = 25) :
    group (Seq.add x y) 0 = x ∧ group (Seq.add x y) 1 = y := by
  rw [group0, group1 _ (by grind)]
  constructor <;> apply Seq.ext <;> grind

/-- Side conditions on lengths and counts. -/
macro "ar" : tactic => `(tactic| first
  | assumption | omega | scalar_tac | (simp only [len_by8, len_by64] at *; first | omega | scalar_tac))

end FrodoAsm.Verus.Kem
