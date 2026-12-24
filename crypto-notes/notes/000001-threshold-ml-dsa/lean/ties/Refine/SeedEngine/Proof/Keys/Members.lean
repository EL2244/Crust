import Refine.SeedEngine.Statement.Keys
import Refine.SeedEngine.Proof.Digits
/-! # Sets of holders as numbers -/
noncomputable section
namespace Refine.SeedEngine.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine
open Refine.Mldsa (Gives read)

attribute [simp] mem_members
theorem members_subset {n U : ℕ} (h : U < 2 ^ n) : members U ⊆ Finset.range n := fun j hj => by
  by_contra c
  have := Nat.testBit_lt_two_pow (h.trans_le (Nat.pow_le_pow_right (by norm_num) (by simpa using c : n ≤ j)))
  simp [this] at hj
theorem members_inj {U V : ℕ} (hU : U < 2 ^ 32) (hV : V < 2 ^ 32) (h : members U = members V) : U = V := by
  refine Nat.eq_of_testBit_eq fun j => ?_
  by_cases c : j < 32
  · have := Finset.ext_iff.1 h j
    rw [mem_members, mem_members] at this
    exact Bool.eq_iff_iff.2 (by simpa [c] using this)
  · have p : 2 ^ 32 ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [Nat.testBit_lt_two_pow (hU.trans_le p), Nat.testBit_lt_two_pow (hV.trans_le p)]
theorem exists_members {n : ℕ} (hn : n ≤ 32) {s : Finset ℕ} (h : s ⊆ Finset.range n) : ∃ U < 2 ^ n, members U = s := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by positivity, by ext; simp⟩
  | insert a s ha ih =>
    obtain ⟨U, hU, e⟩ := ih ((Finset.subset_insert ..).trans h)
    have an : a < n := by simpa using h (Finset.mem_insert_self ..)
    refine ⟨U ||| 2 ^ a, Nat.or_lt_two_pow hU (Nat.pow_lt_pow_right (by norm_num) an), ?_⟩
    ext j
    rw [← e]
    simp only [mem_members, Nat.testBit_or, Nat.testBit_two_pow, Finset.mem_insert, Bool.or_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨h1, h2 | h2⟩
      exacts [.inr ⟨h1, h2⟩, .inl h2.symm]
    · rintro (rfl | ⟨h1, h2⟩)
      exacts [⟨by omega, .inr rfl⟩, ⟨h1, .inl h2⟩]
theorem and_eq_zero_iff {U V : ℕ} (hU : U < 2 ^ 32) : U &&& V = 0 ↔ Disjoint (members U) (members V) := by
  rw [Finset.disjoint_left]
  constructor
  · intro h j hj hj'
    have := congrArg (·.testBit j) h
    simp [(mem_members.1 hj).2, (mem_members.1 hj').2] at this
  · intro h
    refine Nat.eq_of_testBit_eq fun j => ?_
    by_cases c : j < 32
    · have := @h j
      simp only [mem_members, c, true_and] at this
      cases e : U.testBit j <;> simp_all
    · simp [Nat.testBit_lt_two_pow (hU.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega : 32 ≤ j)))]
theorem mem_sets {n f w U : ℕ} : U ∈ sets n f w ↔ U < 2 ^ n ∧ (members U).card = f ∧ U &&& w = 0 := by simp [sets]
theorem sets_sorted (n f w : ℕ) : (sets n f w).Pairwise (· < ·) := List.pairwise_lt_range.filter _
theorem sets_le (n f w : ℕ) : (sets n f w).length ≤ 2 ^ n := (List.length_filter_le ..).trans (by simp)
theorem covers_length (t : keys.Terms) : (covers t).length ≤ 2 ^ t.n.val := (List.length_filter_le ..).trans (by simp)
theorem coversOf_length (t : keys.Terms) (j : ℕ) : (coversOf t j).length ≤ 2 ^ t.n.val :=
  (List.length_filter_le ..).trans (covers_length t)
theorem members_two_pow {j : ℕ} (h : j < 32) : members (2 ^ j) = {j} := by
  ext i
  simp only [mem_members, Nat.testBit_two_pow, decide_eq_true_eq, Finset.mem_singleton]
  omega
theorem sets_card (n f w : ℕ) (hn : n ≤ 32) : (sets n f w).length = (Finset.range n \ members w).card.choose f := by
  have p : 2 ^ n ≤ 2 ^ 32 := Nat.pow_le_pow_right (by norm_num) hn
  rw [← List.toFinset_card_of_nodup ((sets_sorted n f w).imp ne_of_lt), ← Finset.card_powersetCard]
  refine Finset.card_bij (fun U _ => members U) (fun U h => ?_) (fun U h V h' e => ?_) fun s h => ?_
  · obtain ⟨h1, h2, h3⟩ := mem_sets.1 (List.mem_toFinset.1 h)
    exact Finset.mem_powersetCard.2 ⟨Finset.subset_sdiff.2 ⟨members_subset h1, (and_eq_zero_iff (h1.trans_le p)).1 h3⟩, h2⟩
  · exact members_inj ((mem_sets.1 (List.mem_toFinset.1 h)).1.trans_le p) ((mem_sets.1 (List.mem_toFinset.1 h')).1.trans_le p) e
  · obtain ⟨h1, h2⟩ := Finset.mem_powersetCard.1 h
    obtain ⟨h1, h3⟩ := Finset.subset_sdiff.1 h1
    obtain ⟨U, hU, rfl⟩ := exists_members hn h1
    exact ⟨U, List.mem_toFinset.2 (mem_sets.2 ⟨hU, h2, (and_eq_zero_iff (hU.trans_le p)).2 h3⟩), rfl⟩
theorem sets_length (n f j : ℕ) (hn : n ≤ 31) (hj : j < n) : (sets n f (2 ^ j)).length = (n - 1).choose f := by
  rw [sets_card n f _ (by omega), members_two_pow (by omega), Finset.card_sdiff_of_subset (by simpa using hj)]
  simp
theorem sets_length_all (n f : ℕ) (hn : n ≤ 31) : (sets n f 0).length = n.choose f := by
  rw [sets_card n f _ (by omega), show members 0 = ∅ by ext; simp]
  simp
theorem usize_max (W : Words64) : Usize.max = 2 ^ 64 - 1 := by
  simp only [Usize.max, Usize.numBits, UScalarTy.numBits, show System.Platform.numBits = 64 from W]

end Refine.SeedEngine.Proof
