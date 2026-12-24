import Refine.RimeEarned.Proof.Groups.Bound
/-! # The sets that count in a sum -/
noncomputable section
namespace Refine.RimeEarned.Groups
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust rime_earned rime_earned.capped RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly Red AllRed Under rq ri si vq vi)
open Fips204.Keccak (cshake256 encodeString)
open Rime (ascii xorBytes)
open RimeCappedAny (subsets)
open Basics
set_option linter.unusedSectionVars false
variable {ρ : Row}
variable {k : Seeds}
/-- A set of T or N parties that holds the party. -/
def Serves (k : Seeds) (S : ℕ) : Prop := S < 2 ^ k.ρ.N ∧ S.testBit k.i = true ∧ (size S = k.ρ.T ∨ size S = k.ρ.N)
/-- No copy of the set Z on a window with the party fails, and the sum of these copies under the weight w. -/
def Seeds.Good (k : Seeds) (Z : ℕ) : Prop := ∀ H ∈ k.mine Z, (k.copy Z H).isSome
def Seeds.term (k : Seeds) (w : ℤ) (Z p : ℕ) : ℤ := ((k.mine Z).map fun H => w * (k.copy Z H).getD 0 p).sum
/-- The sets of z parties that hold the party, in order. -/
def Seeds.smalls (k : Seeds) (z : ℕ) : List ℕ := (ordered (all k.ρ.N ^^^ 2 ^ k.i) (z - 1)).map (· ||| 2 ^ k.i)
/-- The parts of the set Y above a, with three members or more. -/
def parts (Y a : ℕ) : Finset ℕ := {s ∈ range (Y + 1) | s &&& Y = s ∧ a < s ∧ 3 ≤ size s}
theorem or_own {a M : ℕ} (ha : a < 32) (h : M.testBit a = false) : size (M ||| 2 ^ a) = size M + 1 ∧ (M ||| 2 ^ a) ^^^ 2 ^ a = M := by
  refine ⟨by
    rw [size_or (bits_ext fun u => ?_), size_pow ha]
    rw [Nat.testBit_and, Nat.testBit_two_pow]
    by_cases d : a = u
    · simp [← d, h]
    · simp [d], bits_ext fun u => ?_⟩
  rw [Nat.testBit_xor, Nat.testBit_or, Nat.testBit_two_pow]
  by_cases d : a = u
  · simp [← d, h]
  · simp [d]
theorem xor_own {a Z : ℕ} (h : Z.testBit a = true) : (Z ^^^ 2 ^ a) ||| 2 ^ a = Z ∧ ∀ u, (Z ^^^ 2 ^ a).testBit u = (Z.testBit u && !decide (a = u)) := by
  have e (u) : (Z ^^^ 2 ^ a).testBit u = (Z.testBit u && !decide (a = u)) := by
    rw [Nat.testBit_xor, Nat.testBit_two_pow]
    by_cases d : a = u
    · simp [← d, h]
    · simp [d]
  refine ⟨bits_ext fun u => ?_, e⟩
  rw [Nat.testBit_or, e, Nat.testBit_two_pow]
  by_cases d : a = u
  · simp [← d, h]
  · simp [d]
theorem mem_smalls (hN : k.ρ.N ≤ 25) (hi : k.i < k.ρ.N) {z Z : ℕ} (hz : 1 ≤ z) :
    Z ∈ k.smalls z ↔ Z < 2 ^ k.ρ.N ∧ Z.testBit k.i = true ∧ size Z = z := by
  have bO := (xor_own (a := k.i) (Z := all k.ρ.N) (by simp [testBit_all, hi])).2
  have lt : all k.ρ.N ^^^ 2 ^ k.i < 2 ^ 32 := lt_of_bits fun u b => by rw [bO, testBit_all] at b; simp at b; omega
  rw [Seeds.smalls, List.mem_map]
  constructor
  · rintro ⟨M, hM, rfl⟩
    obtain ⟨a, b⟩ := (mem_ordered lt).1 hM
    have n : M.testBit k.i = false := by rw [← a, Nat.testBit_and, bO]; simp
    refine ⟨lt_of_bits fun u c => ?_, by simp, by rw [(or_own (by omega) n).1]; omega⟩
    rw [Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_iff] at c
    rcases c with c | c
    · have := sub_iff.1 a u c
      rw [bO, testBit_all] at this; simp at this; omega
    · omega
  · rintro ⟨a, b, c⟩
    obtain ⟨e, f⟩ := xor_own b
    have := (or_own (a := k.i) (M := Z ^^^ 2 ^ k.i) (by omega) (by rw [f]; simp)).1
    refine ⟨_, (mem_ordered lt).2 ⟨sub_iff.2 fun u d => ?_, by rw [e] at this; omega⟩, e⟩
    rw [f] at d; rw [bO, testBit_all]
    simp at d ⊢; exact ⟨bit_lt a d.1, d.2⟩
theorem smalls_nodup (hN : k.ρ.N ≤ 25) (hi : k.i < k.ρ.N) (z : ℕ) : (k.smalls z).Nodup := by
  have bO := (xor_own (a := k.i) (Z := all k.ρ.N) (by simp [testBit_all, hi])).2
  have lt : all k.ρ.N ^^^ 2 ^ k.i < 2 ^ 32 := lt_of_bits fun u b => by rw [bO, testBit_all] at b; simp at b; omega
  have n {M} (hM : M ∈ ordered (all k.ρ.N ^^^ 2 ^ k.i) (z - 1)) : M.testBit k.i = false := by
    rw [← ((mem_ordered lt).1 hM).1, Nat.testBit_and, bO]; simp
  exact (ordered_nodup _ _).map_on fun a ha b hb e => by
    rw [← (or_own (by omega) (n ha)).2, e, (or_own (by omega) (n hb)).2]
/-- The part of Y that follows a part a in falling order. -/
theorem next_part : ∀ a Y s : ℕ, a &&& Y = a → s &&& Y = s → s < a → s ≤ (a - 1) &&& Y := by
  intro a
  induction a using Nat.strong_induction_on with
  | _ a ih =>
    intro Y s ha hs lt
    have half (u v : ℕ) : (u &&& v) / 2 = u / 2 &&& v / 2 := Nat.and_div_two
    have low (u v : ℕ) : (u &&& v) % 2 = if u % 2 = 1 ∧ v % 2 = 1 then 1 else 0 := by
      have := @Nat.and_mod_two_eq_one u v
      split_ifs with c
      · exact this.2 c
      · have := mt this.1 c; omega
    have a1 := half a Y; have a2 := low a Y; have s1 := half s Y; have s2 := low s Y
    have b1 := half (a - 1) Y; have b2 := low (a - 1) Y
    rw [ha] at a1 a2; rw [hs] at s1 s2
    by_cases c : a % 2 = 1
    · rw [show (a - 1) / 2 = a / 2 by omega, ← a1] at b1
      split_ifs at b2 <;> omega
    · have := ih (a / 2) (by omega) (Y / 2) (s / 2) a1.symm s1.symm (by omega)
      rw [show (a - 1) / 2 = a / 2 - 1 by omega] at b1
      split_ifs at b2 s2 <;> omega
theorem parts_top (Y : ℕ) : parts Y Y = ∅ := filter_eq_empty_iff.2 fun s hs c => by have := mem_range.1 hs; omega
theorem parts_next {Y a : ℕ} (h : a &&& Y = a) (h0 : a ≠ 0) :
    parts Y ((a - 1) &&& Y) = (if 3 ≤ size a then insert a (parts Y a) else parts Y a) ∧ a ∉ parts Y a := by
  have le : (a - 1) &&& Y ≤ a - 1 := Nat.and_le_left
  have aY : a ≤ Y := h ▸ Nat.and_le_right
  refine ⟨Finset.ext fun s => ?_, fun c => by simp [parts] at c⟩
  have := next_part a Y s h
  split_ifs with c <;> simp only [parts, mem_insert, mem_filter, mem_range]
  · exact ⟨fun ⟨x, y, z, w⟩ => by
      by_cases e : s = a
      exacts [.inl e, .inr ⟨x, y, by by_contra q; have := this y (by omega); omega, w⟩],
      fun | .inl e => by subst e; exact ⟨by omega, h, by omega, c⟩ | .inr ⟨x, y, z, w⟩ => ⟨x, y, by omega, w⟩⟩
  · exact ⟨fun ⟨x, y, z, w⟩ => ⟨x, y, by
      by_contra q
      have e : s ≠ a := fun e => c (e ▸ w)
      have := this y (by omega); omega, w⟩, fun ⟨x, y, z, w⟩ => ⟨x, y, by omega, w⟩⟩
/-- What a part of the idle parties gives with the party. -/
theorem part_facts (h3 : Three k.ρ) (hi : k.i < k.ρ.N) {S s : ℕ} (hS : Serves k S) (hs : s &&& (all k.ρ.N ^^^ S) = s) (h0 : 1 ≤ size s) :
    s.testBit k.i = false ∧ s ||| 2 ^ k.i < 2 ^ k.ρ.N ∧ size (s ||| 2 ^ k.i) = size s + 1 ∧ size s < m k.ρ ∧ size S = k.ρ.T ∧
      size ((s ||| 2 ^ k.i) &&& S) = 1 := by
  have nums := h3.nums
  have bY (u) : (all k.ρ.N ^^^ S).testBit u = (decide (u < k.ρ.N) && !S.testBit u) := by
    have := bit_lt (u := u) hS.1
    rw [Nat.testBit_xor, testBit_all]
    revert this; cases S.testBit u <;> simp
  have out (u) (b : s.testBit u = true) : u < k.ρ.N ∧ S.testBit u = false := by simpa [bY] using sub_iff.1 hs u b
  have n : s.testBit k.i = false := by by_contra c; have := (out _ (by simpa using c)).2; simp [hS.2.1] at this
  have idle : size S + size (all k.ρ.N ^^^ S) = k.ρ.N := by
    rw [← size_or (bits_ext fun u => by simp [bY]; exact fun a _ => a), show S ||| (all k.ρ.N ^^^ S) = all k.ρ.N from bits_ext fun u => ?_, size,
      members_all (by omega), List.length_range]
    have := bit_lt (u := u) hS.1
    rw [Nat.testBit_or, bY, testBit_all]
    revert this; cases S.testBit u <;> simp
  have := size_mono hs
  have := hS.2.2
  refine ⟨n, lt_of_bits fun u b => ?_, (or_own (by omega) n).1, by omega, by omega, ?_⟩
  · rw [Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_iff] at b
    rcases b with b | b
    exacts [(out u b).1, b ▸ hi]
  · rw [show (s ||| 2 ^ k.i) &&& S = 2 ^ k.i from bits_ext fun u => ?_, size_pow (by omega)]
    rw [Nat.testBit_and, Nat.testBit_or, Nat.testBit_two_pow]
    by_cases d : k.i = u
    · simp [← d, hS.2.1]
    · simpa [d] using fun b => (out u b).2
/-- The sets that count are the small sets with the party, and the party with each part of three or more idle parties. -/
theorem counts_iff (h3 : Three k.ρ) (hi : k.i < k.ρ.N) {S Z : ℕ} (hS : Serves k S) : Z < 2 ^ k.ρ.N ∧ k.Counts S Z ↔
    Z ∈ (List.range' 1 3).flatMap k.smalls ∨ ∃ s ∈ parts (all k.ρ.N ^^^ S) 0, s ||| 2 ^ k.i = Z := by
  have nums := h3.nums
  have small : Z ∈ (List.range' 1 3).flatMap k.smalls ↔ Z < 2 ^ k.ρ.N ∧ Z.testBit k.i = true ∧ size Z ≤ 3 := by
    rw [List.mem_flatMap]
    exact ⟨fun ⟨z, a, b⟩ => by
      rw [List.mem_range'_1] at a
      rw [mem_smalls (by omega) hi a.1] at b
      exact ⟨b.1, b.2.1, by omega⟩, fun ⟨a, b, c⟩ => by
      have := size_pos (by omega) b
      exact ⟨size Z, List.mem_range'_1.2 (by omega), (mem_smalls (by omega) hi this).2 ⟨a, b, rfl⟩⟩⟩
  rw [small]
  constructor
  · rintro ⟨lt, c1, c2, c3⟩
    by_cases big : size Z ≤ 3
    · exact .inl ⟨lt, c1, big⟩
    obtain ⟨e, f⟩ := xor_own c1
    have sz := (or_own (a := k.i) (M := Z ^^^ 2 ^ k.i) (by omega) (by rw [f]; simp)).1
    rw [e] at sz
    have sub : (Z ^^^ 2 ^ k.i) &&& (all k.ρ.N ^^^ S) = Z ^^^ 2 ^ k.i := sub_iff.2 fun u b => by
      rw [f, Bool.and_eq_true] at b
      have ne : k.i ≠ u := by simpa using b.2
      have u1 := bit_lt lt b.1
      rw [Nat.testBit_xor, testBit_all]
      by_contra q
      have su : S.testBit u = true := by simpa [u1] using q
      have := size_mono (A := 2 ^ k.i ||| 2 ^ u) (B := Z &&& S) (sub_iff.2 fun v d => by
        simp only [Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_iff] at d
        rcases d with rfl | rfl <;> simp [su, c1, b.1, hS.2.1])
      rw [size_or (bits_ext fun v => by simp [Nat.testBit_two_pow]; omega), size_pow (by omega), size_pow (by omega), c3 (by omega)] at this
      omega
    refine .inr ⟨_, mem_filter.2 ⟨mem_range.2 (Nat.lt_succ_of_le (sub ▸ Nat.and_le_right)), sub, Nat.pos_of_ne_zero fun z => ?_, by omega⟩, e⟩
    rw [z] at sz; revert sz; rw [show size 0 = 0 by decide]; omega
  · rintro (⟨a, b, c⟩ | ⟨s, hs, rfl⟩)
    · exact ⟨a, b, by omega, by omega⟩
    · obtain ⟨-, s1, -, s3⟩ := mem_filter.1 hs
      obtain ⟨-, p2, p3, p4, -, p6⟩ := part_facts h3 hi hS s1 (by omega)
      exact ⟨p2, by simp, by omega, fun _ => p6⟩
theorem total_eq (h3 : Three k.ρ) (hi : k.i < k.ρ.N) {S : ℕ} (hS : Serves k S) : k.total S =
    if (∀ Z ∈ (List.range' 1 3).flatMap k.smalls, k.Good Z) ∧ ∀ s ∈ parts (all k.ρ.N ^^^ S) 0, k.Good (s ||| 2 ^ k.i) then
      some fun p => (((List.range' 1 3).flatMap k.smalls).map fun Z => k.term (W k.ρ (size S) (size Z) (size (Z &&& S))) Z p).sum +
        ∑ s ∈ parts (all k.ρ.N ^^^ S) 0, k.term (W k.ρ k.ρ.T (size s + 1) 1) (s ||| 2 ^ k.i) p else none := by
  have nums := h3.nums
  have facts {s} (hs : s ∈ parts (all k.ρ.N ^^^ S) 0) := part_facts h3 hi hS (mem_filter.1 hs).2.1 (by have := (mem_filter.1 hs).2.2.2; omega)
  have nd : ((List.range' 1 3).flatMap k.smalls).Nodup := List.nodup_flatMap.2 ⟨fun z _ => smalls_nodup (by omega) hi z,
    (List.pairwise_lt_range' ..).imp_of_mem fun {a b} ha hb lt Z x y => by
      rw [List.mem_range'_1] at ha hb
      rw [mem_smalls (by omega) hi (by omega)] at x y
      omega⟩
  unfold Seeds.total
  refine if_congr ⟨fun g => ⟨fun Z hZ => ?_, fun s hs => ?_⟩, fun g Z lt c => ?_⟩ (congrArg some (funext fun p => ?_)) rfl
  · obtain ⟨a, b⟩ := (counts_iff h3 hi hS).2 (.inl hZ); exact g Z a b
  · obtain ⟨a, b⟩ := (counts_iff h3 hi hS).2 (.inr ⟨s, hs, rfl⟩); exact g _ a b
  · rcases (counts_iff h3 hi hS).1 ⟨lt, c⟩ with a | ⟨s, hs, rfl⟩
    exacts [g.1 Z a, g.2 s hs]
  have e : filter (k.Counts S) (range (2 ^ k.ρ.N)) = ((List.range' 1 3).flatMap k.smalls).toFinset ∪
      (parts (all k.ρ.N ^^^ S) 0).image (· ||| 2 ^ k.i) := Finset.ext fun Z => by
    rw [mem_filter, mem_range, counts_iff h3 hi hS, mem_union, List.mem_toFinset, mem_image]
  rw [e, sum_union, List.sum_toFinset _ nd, sum_image fun a ha b hb q => ?_]
  · refine congrArg₂ (· + ·) rfl (sum_congr rfl fun s hs => ?_)
    obtain ⟨-, -, p3, -, p5, p6⟩ := facts hs
    rw [p3, p5, p6]; rfl
  · rw [← (or_own (by omega) (facts ha).1).2, show a ||| 2 ^ k.i = b ||| 2 ^ k.i from q, (or_own (by omega) (facts hb).1).2]
  · refine disjoint_left.2 fun Z a b => ?_
    obtain ⟨s, hs, rfl⟩ := mem_image.1 b
    obtain ⟨z, z1, z2⟩ := List.mem_flatMap.1 (List.mem_toFinset.1 a)
    rw [List.mem_range'_1] at z1
    rw [mem_smalls (by omega) hi (by omega), (facts hs).2.2.1] at z2
    have := (mem_filter.1 hs).2.2.2
    omega
end Refine.RimeEarned.Groups
