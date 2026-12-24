import Refine.SeedEngine.Proof.Keys.Members
/-! # Each set of f holders misses an anchor -/
noncomputable section
namespace Refine.SeedEngine.Proof
open Aeneas Aeneas.Std Rust seed_engine Finset Classical

theorem mem_covers {t : keys.Terms} {B : ℕ} :
    B ∈ covers t ↔ B < 2 ^ t.n.val ∧ 2 ≤ t.slots.val ∧ ∃ j ∈ members B, Anchor t ((members B).erase j) := by simp [covers]

theorem add_two_pow {A j : ℕ} (b : A.testBit j = false) : A + 2 ^ j = A ||| 2 ^ j := by
  have low : A % 2 ^ (j + 1) < 2 ^ j := by
    rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not] at b
    rw [Nat.mod_pow_succ, show A / 2 ^ j % 2 = 0 by omega]
    exact Nat.mod_lt _ (by positivity)
  have e := Nat.div_add_mod A (2 ^ (j + 1))
  have p : 2 ^ (j + 1) = 2 * 2 ^ j := by ring
  rw [← e, Nat.add_assoc, Nat.two_pow_add_eq_or_of_lt (by omega), Nat.two_pow_add_eq_or_of_lt (by omega), Nat.or_assoc,
    Nat.or_two_pow_eq_add_of_lt low]

theorem members_add {A j : ℕ} (hj : j < 32) (h : j ∉ members A) : A + 2 ^ j = A ||| 2 ^ j ∧ members (A ||| 2 ^ j) = insert j (members A) := by
  have b : A.testBit j = false := by simpa [hj] using h
  refine ⟨add_two_pow b, ?_⟩
  ext i
  simp only [mem_members, Nat.testBit_or, Nat.testBit_two_pow, mem_insert, Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨h1, h2 | h2⟩
    exacts [.inr ⟨h1, h2⟩, .inl h2.symm]
  · rintro (rfl | ⟨h1, h2⟩)
    exacts [⟨hj, .inr rfl⟩, ⟨h1, .inl h2⟩]

theorem missed' (t : keys.Terms) (h7 : t.f.val + t.slots.val ≤ t.n.val) (h3 : t.n.val ≤ 31) (two : 2 ≤ t.slots.val) (U : ℕ)
    (hU : (members U).card ≤ t.f.val) :
    ∃ A < 2 ^ t.n.val, Anchor t (members A) ∧ A &&& U = 0 ∧ ∀ j < t.n.val, j ∉ members A → A + 2 ^ j ∈ covers t := by
  set c := (t.n.val - t.f.val - 1) / (t.slots.val - 1) with hc
  have c0 : 0 < c := Nat.div_pos (by omega) (by omega)
  have fits : c * (t.slots.val - 1) ≤ t.n.val - t.f.val - 1 := Nat.div_mul_le_self ..
  have many : #(range c) * (t.slots.val - 1) < #(range (t.f.val + c * (t.slots.val - 1) + 1) \ members U) := by
    have := le_card_sdiff (members U) (range (t.f.val + c * (t.slots.val - 1) + 1))
    rw [card_range] at *
    omega
  obtain ⟨g, -, hg⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to (f := (· % c)) (fun j _ => mem_range.2 (Nat.mod_lt j c0)) many
  obtain ⟨O, hO, card⟩ := exists_subset_card_eq (n := t.slots.val) (Nat.le_of_pred_lt hg)
  have mem : ∀ j ∈ O, j < t.f.val + c * (t.slots.val - 1) + 1 ∧ j ∉ members U ∧ j % c = g := fun j hj => by
    simpa only [mem_filter, mem_sdiff, mem_range, and_assoc] using hO hj
  obtain ⟨A, hA, rfl⟩ := exists_members (n := t.n.val) (s := O) (by omega) fun j hj => mem_range.2 (by have := mem j hj; omega)
  have anchor : Anchor t (members A) := ⟨card, g, fun j hj => ⟨(mem j hj).1, (mem j hj).2.2⟩⟩
  refine ⟨A, hA, anchor, ?_, fun j hj hj' => ?_⟩
  · rw [and_eq_zero_iff (hA.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))), disjoint_left]
    exact fun j hj => (mem j hj).2.1
  · obtain ⟨e, e'⟩ := members_add (by omega) hj'
    rw [e, mem_covers, e']
    exact ⟨Nat.or_lt_two_pow hA (Nat.pow_lt_pow_right (by norm_num) hj), two, j, mem_insert_self .., by rwa [erase_insert hj']⟩
theorem missed : Misses := fun t h => missed' t (by unfold Valid at h; omega) h.2.2.1

end Refine.SeedEngine.Proof
