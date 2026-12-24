import Refine.SeedEngine.Proof.Keys.Misses
/-! # Anchors and the sets that have a key for covers, as numbers -/
noncomputable section
namespace Refine.SeedEngine.Proof.Covers
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine
open Finset

theorem members_or {A j : ℕ} (hj : j < 32) : members (A ||| 2 ^ j) = insert j (members A) := by
  ext i
  simp only [mem_members, Nat.testBit_or, Nat.testBit_two_pow, mem_insert, Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨h1, h2 | h2⟩
    exacts [.inr ⟨h1, h2⟩, .inl h2.symm]
  · rintro (rfl | ⟨h1, h2⟩)
    exacts [⟨hj, .inr rfl⟩, ⟨h1, .inl h2⟩]
theorem covers_sorted (t : keys.Terms) : (covers t).Pairwise (· < ·) := List.pairwise_lt_range.filter _
/-- An anchor with one more holder has a key. -/
theorem or_mem_covers {t : keys.Terms} (hn : t.n.val ≤ 31) (h2 : 2 ≤ t.slots.val) {A j : ℕ} (hA : A < 2 ^ t.n.val)
    (h : Anchor t (members A)) (hj : j < t.n.val) (hj' : j ∉ members A) : A ||| 2 ^ j ∈ covers t := by
  refine mem_covers.2 ⟨Nat.or_lt_two_pow hA (Nat.pow_lt_pow_right (by norm_num) hj), h2, j, ?_, ?_⟩
  · rw [members_or (by omega)]; exact mem_insert_self ..
  · rwa [members_or (by omega), erase_insert hj']

/-- The number of groups. -/
def groups (t : keys.Terms) : ℕ := (t.n.val - t.f.val - 1) / (t.slots.val - 1)
/-- The number of holders in all groups. -/
def grouped (t : keys.Terms) : ℕ := t.f.val + groups t * (t.slots.val - 1) + 1
/-- What the rule on anchors needs of the terms. -/
def Roomy (t : keys.Terms) : Prop := t.f.val + t.slots.val ≤ t.n.val ∧ t.n.val ≤ 31
theorem roomy {t : keys.Terms} (h : Valid t) : Roomy t := by
  obtain ⟨h1, h3, h4, -, h5, h6, h7⟩ := h
  exact ⟨by omega, h4⟩
theorem groups_facts {t : keys.Terms} (h : Roomy t) (h2 : 2 ≤ t.slots.val) :
    0 < groups t ∧ groups t < grouped t ∧ grouped t ≤ t.n.val := by
  obtain ⟨h1, h3⟩ := h
  have a : groups t * (t.slots.val - 1) ≤ t.n.val - t.f.val - 1 := Nat.div_mul_le_self ..
  have b : groups t ≤ groups t * (t.slots.val - 1) := Nat.le_mul_of_pos_right _ (by omega)
  refine ⟨Nat.div_pos (by omega) (by omega), ?_, ?_⟩ <;> unfold grouped <;> omega
theorem anchor_iff {t : keys.Terms} {A : Finset ℕ} :
    Anchor t A ↔ A.card = t.slots.val ∧ ∃ g, ∀ j ∈ A, j < grouped t ∧ j % groups t = g := Iff.rfl

/-- The bits of A are those of p under size, moved to the places first + g b. -/
def Spread (g first size p A : ℕ) : Prop := ∀ j, A.testBit j = true ↔ ∃ b < size, p.testBit b = true ∧ j = first + g * b
theorem Spread.unique {g first size p A B : ℕ} (h : Spread g first size p A) (h' : Spread g first size p B) : A = B :=
  Nat.eq_of_testBit_eq fun j => Bool.eq_iff_iff.2 ((h j).trans (h' j).symm)
/-- x is the set that p picks in a group, with one more holder. -/
def Made (n g first size p x : ℕ) : Prop := ∃ A, Spread g first size p A ∧ ∃ j < n, A.testBit j = false ∧ x = A ||| 2 ^ j
/-- The size of a group. -/
def groupSize (t : keys.Terms) (first : ℕ) : ℕ := (grouped t - first + groups t - 1) / groups t
theorem lt_groupSize {t : keys.Terms} (g0 : 0 < groups t) {first b : ℕ} (h : first < grouped t) :
    b < groupSize t first ↔ first + groups t * b < grouped t := by
  rw [groupSize, Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le g0, Nat.add_mul, Nat.mul_comm b]
  omega
theorem groupSize_le {t : keys.Terms} (g0 : 0 < groups t) {first : ℕ} (h : first < grouped t) : groupSize t first ≤ grouped t := by
  by_contra c
  have := (lt_groupSize g0 h).1 (not_le.1 c)
  have := Nat.le_mul_of_pos_left (grouped t) g0
  omega

theorem covers_made {t : keys.Terms} (h : Roomy t) (h2 : 2 ≤ t.slots.val) (x : ℕ) : x ∈ covers t ↔
    ∃ first < groups t, ∃ p ∈ sets (groupSize t first) t.slots.val 0, Made t.n.val (groups t) first (groupSize t first) p x := by
  obtain ⟨g0, g1, g2⟩ := groups_facts h h2
  have hn : t.n.val ≤ 31 := h.2
  have p32 : 2 ^ t.n.val ≤ 2 ^ 32 := Nat.pow_le_pow_right (by norm_num) (by omega)
  constructor
  · intro hx
    obtain ⟨hx, -, j, hj, hc, r, hr⟩ := mem_covers.1 hx
    change ∀ i ∈ (members x).erase j, i < grouped t ∧ i % groups t = r at hr
    obtain ⟨i0, hi0⟩ := card_pos.1 (show 0 < #((members x).erase j) by omega)
    have rg : r < groups t := (hr i0 hi0).2 ▸ Nat.mod_lt _ g0
    have split : ∀ i ∈ (members x).erase j, r + groups t * (i / groups t) = i := fun i hi => by
      rw [← (hr i hi).2]; exact Nat.mod_add_div ..
    have hs := groupSize_le g0 (rg.trans g1)
    obtain ⟨p, hp, ep⟩ := exists_members (n := groupSize t r) (by omega) (s := ((members x).erase j).image (· / groups t)) fun b hb => by
      obtain ⟨i, hi, rfl⟩ := mem_image.1 hb
      rw [mem_range, lt_groupSize g0 (rg.trans g1), split i hi]
      exact (hr i hi).1
    obtain ⟨A, hA, eA⟩ := exists_members (n := t.n.val) (by omega) (s := (members x).erase j)
      ((erase_subset ..).trans (members_subset hx))
    have jn : j < t.n.val := mem_range.1 (members_subset hx hj)
    refine ⟨r, rg, p, mem_sets.2 ⟨hp, ?_, by simp⟩, A, fun i => ⟨fun hi => ?_, ?_⟩, j, jn, ?_, ?_⟩
    · rw [ep, card_image_of_injOn, hc]
      intro a ha b hb e
      rw [← split a ha, ← split b hb]
      exact congrArg (r + groups t * ·) e
    · have i32 : i < 32 := by
        by_contra c
        rw [Nat.testBit_lt_two_pow ((hA.trans_le p32).trans_le (Nat.pow_le_pow_right (by norm_num) (not_lt.1 c)))] at hi
        exact absurd hi (by simp)
      have m : i ∈ (members x).erase j := eA ▸ mem_members.2 ⟨i32, hi⟩
      have m' : i / groups t ∈ members p := ep ▸ mem_image_of_mem _ m
      exact ⟨i / groups t, mem_range.1 (members_subset hp m'), (mem_members.1 m').2, (split i m).symm⟩
    · rintro ⟨b, hb, hb', rfl⟩
      obtain ⟨i, hi, e⟩ := mem_image.1 (ep ▸ mem_members.2 ⟨by omega, hb'⟩ : b ∈ ((members x).erase j).image (· / groups t))
      rw [← e, split i hi]
      exact (mem_members.1 (eA ▸ hi)).2
    · have : j ∉ members A := by rw [eA]; exact notMem_erase _ _
      simpa [show j < 32 by omega] using this
    · refine members_inj (hx.trans_le p32) ((Nat.or_lt_two_pow hA (Nat.pow_lt_pow_right (by norm_num) jn)).trans_le p32) ?_
      rw [members_or (by omega), eA, insert_erase hj]
  · rintro ⟨r, rg, p, hp, A, hA, j, jn, hj, rfl⟩
    obtain ⟨hp, hc, -⟩ := mem_sets.1 hp
    have low : ∀ i, A.testBit i = true → i < grouped t ∧ i % groups t = r := fun i hi => by
      obtain ⟨b, hb, -, rfl⟩ := (hA i).1 hi
      exact ⟨(lt_groupSize g0 (rg.trans g1)).1 hb, by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt rg]⟩
    have hs := groupSize_le g0 (rg.trans g1)
    refine or_mem_covers hn h2 (Nat.lt_pow_two_of_testBit _ fun i hi => ?_) (anchor_iff.2 ⟨?_, r, fun i hi => low i (mem_members.1 hi).2⟩)
      jn (by simp [hj])
    · by_contra c
      have := (low i (by simpa using c)).1
      omega
    · have : members A = (members p).image (r + groups t * ·) := by
        ext i
        rw [mem_members, mem_image]
        constructor
        · rintro ⟨-, hi⟩
          obtain ⟨b, hb, hb', rfl⟩ := (hA i).1 hi
          exact ⟨b, mem_members.2 ⟨by omega, hb'⟩, rfl⟩
        · rintro ⟨b, hb, rfl⟩
          have hi := (hA _).2 ⟨b, mem_range.1 (members_subset hp hb), (mem_members.1 hb).2, rfl⟩
          exact ⟨by have := (low _ hi).1; omega, hi⟩
      rw [this, card_image_of_injective _ fun a b e => Nat.eq_of_mul_eq_mul_left g0 (Nat.add_left_cancel e), hc]

end Refine.SeedEngine.Proof.Covers
