import NistP.Small.Aeneas.Portable.Wp
/-! # Loops over ranges, and masks -/
namespace NistP.Small.Aeneas.Port
open _root_.Aeneas _root_.Aeneas.Std WP fastp

abbrev Rng := core.ops.range.Range Usize

theorem next_lt {i n : Usize} (h : i.val < n.val) :
    ∃ k : Usize, k.val = i.val + 1 ∧ core.iter.range.IteratorRange.next core.iter.range.StepUsize ⟨i, n⟩ = .ok (some i, ⟨k, n⟩) := by
  have : core.iter.range.IteratorRange.next core.iter.range.StepUsize ⟨i, n⟩ ⦃ r => r.1 = some i ∧ r.2.start.val = i.val + 1 ∧ r.2.end = n ⦄ := by
    step as ⟨o, h1, h2⟩
    rw [if_pos h] at h1
    exact ⟨h1.1, h1.2, h2⟩
  obtain ⟨⟨o, a, b⟩, e, rfl, h2, rfl⟩ := spec_imp_exists this
  exact ⟨a, h2, e⟩

theorem next_end (n : Usize) : ∃ r, core.iter.range.IteratorRange.next core.iter.range.StepUsize ⟨n, n⟩ = .ok (none, r) := by
  have : core.iter.range.IteratorRange.next core.iter.range.StepUsize ⟨n, n⟩ ⦃ r => r.1 = none ⦄ := by
    step as ⟨o, h1, h2⟩
    rw [if_neg (Nat.lt_irrefl _)] at h1
    exact h1.1
  obtain ⟨⟨o, a⟩, e, rfl⟩ := spec_imp_exists this
  exact ⟨a, e⟩

/-- A loop from 0 to n with the invariant I. -/
theorem for_spec {σ β : Type} (n : Usize) (I : ℕ → σ → Prop) {Q : β → Prop} {body : Rng × σ → Result (ControlFlow (Rng × σ) β)} {s : σ}
    (hs : ∀ (i k : Usize) s, i.val < n.val → k.val = i.val + 1 → core.iter.range.IteratorRange.next core.iter.range.StepUsize ⟨i, n⟩ = .ok (some i, ⟨k, n⟩) → I i.val s →
      body (⟨i, n⟩, s) ⦃ r => ∃ s', r = .cont (⟨k, n⟩, s') ∧ I (i.val + 1) s' ⦄)
    (he : ∀ s r, core.iter.range.IteratorRange.next core.iter.range.StepUsize ⟨n, n⟩ = .ok (none, r) → I n.val s → body (⟨n, n⟩, s) ⦃ r => ∃ y, r = .done y ∧ Q y ⦄)
    (h0 : I 0 s) : loop body (⟨0#usize, n⟩, s) ⦃ Q ⦄ := by
  apply loop.spec_decr_nat (fun x => n.val - x.1.start.val) (fun x => x.1.end = n ∧ x.1.start.val ≤ n.val ∧ I x.1.start.val x.2)
  · rintro ⟨⟨i, _⟩, s⟩ ⟨rfl, hi, h⟩
    simp only at hi h
    rcases hi.lt_or_eq with hi | hi
    · obtain ⟨k, hk, e⟩ := next_lt hi
      apply spec_mono (hs i k s hi hk e h)
      rintro _ ⟨s', rfl, h'⟩
      exact ⟨⟨rfl, by simp only; omega, hk ▸ h'⟩, by simp only; omega⟩
    · obtain rfl := UScalar.eq_of_val_eq hi
      obtain ⟨r, e⟩ := next_end i
      apply spec_mono (he s r e h)
      rintro _ ⟨y, rfl, h'⟩
      exact h'
  · exact ⟨rfl, Nat.zero_le _, h0⟩

@[step] theorem neg_bit (x : U64) (h : x.val ≤ 1) : core.num.U64.wrapping_neg x ⦃ r => r.val = if x.val = 1 then ones else 0 ⦄ := by
  unfold core.num.U64.wrapping_neg
  simp only [spec_ok]
  obtain rfl | rfl : x = 0#u64 ∨ x = 1#u64 := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 h with h | h
    exacts [.inl (UScalar.eq_of_val_eq h), .inr (UScalar.eq_of_val_eq h)]
  all_goals rfl

@[step] theorem opaque_spec (x : U64) : arch.opaque x ⦃ r => r = x ⦄ := by simp [arch.opaque]

theorem and_ones (x : U64) : x.val &&& ones = x.val := by
  rw [ones, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by scalar_tac)]

/-- The top bit of x − 1 tells whether a small x is zero. -/
theorem top_pred (x : U64) (h : x.val < 2 ^ 63) : (core.num.U64.wrapping_sub x 1#u64).val >>> 63 = if x.val = 0 then 1 else 0 := by
  rw [core.num.U64.wrapping_sub_val_eq, Nat.shiftRight_eq_div_pow]
  have : UScalar.size .U64 = 2 ^ 64 := by simp [U64.size, U64.numBits]
  simp only [this, show (1#u64 : U64).val = 1 from rfl]
  split <;> omega

theorem testBit_num (l : List U64) (v : ℕ) : (num l).testBit v = (l[v / 64]!).val.testBit (v % 64) := by
  induction l generalizing v with
  | nil => simp [num, wl, number]
  | cons w r ih =>
    have e : num (w :: r) = 2 ^ 64 * num r + w.val := Nat.add_comm ..
    rw [e, Nat.testBit_two_pow_mul_add _ (by scalar_tac)]
    split
    · rw [Nat.div_eq_of_lt ‹_›, Nat.mod_eq_of_lt ‹_›]; rfl
    · rw [ih, show v / 64 = (v - 64) / 64 + 1 by omega, show v % 64 = (v - 64) % 64 by omega]; rfl

end NistP.Small.Aeneas.Port
