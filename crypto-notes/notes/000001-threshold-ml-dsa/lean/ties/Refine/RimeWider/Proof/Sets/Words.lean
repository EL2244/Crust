import Refine.RimeWider.Proof.Base
import Mathlib.Combinatorics.Colex
/-! # Sets of parties as words and as rising lists -/
noncomputable section
namespace Refine.RimeWider
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar rime_wider
open Common hiding fixed part
open Finset (Icc)
namespace Sets
end Sets
open Sets

theorem Sets.testBit_bitset {S : Parties} (h : ∀ i ∈ S, 1 ≤ i) (j : ℕ) : (bitset S).testBit j = true ↔ j + 1 ∈ S := by
  have e : bitset S = ∑ k ∈ S.image (· - 1), 2 ^ k := by
    rw [bitset, Finset.sum_image]
    intro a ha b hb hab
    have := h a ha; have := h b hb
    simp only at hab; omega
  rw [e, ← Nat.mem_bitIndices, ← List.mem_toFinset, Finset.toFinset_bitIndices_sum_two_pow, Finset.mem_image]
  constructor
  · rintro ⟨a, ha, rfl⟩
    have := h a ha
    rwa [Nat.sub_add_cancel this]
  · exact fun hj => ⟨_, hj, by omega⟩
theorem Sets.mem_setOf {n i : ℕ} : i ∈ setOf n ↔ (1 ≤ i ∧ i ≤ 64) ∧ n.testBit (i - 1) = true := by
  rw [setOf, Finset.mem_filter, Finset.mem_Icc]
theorem setOf_sub (n : ℕ) : setOf n ⊆ Icc 1 64 := Finset.filter_subset _ _
theorem Sets.one_le_of_sub {S : Parties} {N : ℕ} (h : S ⊆ Icc 1 N) : ∀ i ∈ S, 1 ≤ i := fun _ hi => (Finset.mem_Icc.1 (h hi)).1
theorem setOf_bitset {S : Parties} (h : S ⊆ Icc 1 64) : setOf (bitset S) = S := by
  ext i
  rw [mem_setOf, testBit_bitset (one_le_of_sub h)]
  constructor
  · rintro ⟨⟨h1, -⟩, h2⟩
    rwa [Nat.sub_add_cancel h1] at h2
  · intro hi
    have := Finset.mem_Icc.1 (h hi)
    exact ⟨this, by rwa [Nat.sub_add_cancel this.1]⟩
theorem bitset_setOf {n : ℕ} (h : n < 2 ^ 64) : bitset (setOf n) = n := by
  refine Nat.eq_of_testBit_eq fun j => ?_
  rw [Bool.eq_iff_iff, testBit_bitset (one_le_of_sub (setOf_sub n)), mem_setOf, Nat.add_sub_cancel]
  refine ⟨fun k => k.2, fun k => ⟨⟨by omega, ?_⟩, k⟩⟩
  by_contra c
  rw [Nat.testBit_lt_two_pow (h.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))] at k
  cases k
theorem bitset_lt {S : Parties} (h : S ⊆ Icc 1 64) : bitset S < 2 ^ 64 := by
  refine Nat.lt_pow_two_of_testBit _ fun i hi => ?_
  rw [← Bool.not_eq_true, testBit_bitset (one_le_of_sub h)]
  intro c
  have := Finset.mem_Icc.1 (h c); omega
theorem Sets.u64_lt (a : U64) : a.val < 2 ^ 64 := a.hBounds
theorem setOf_and (a b : U64) : setOf (a &&& b).val = setOf a.val ∩ setOf b.val := by
  ext i
  simp only [Finset.mem_inter, mem_setOf, UScalar.val_and, Nat.testBit_and, Bool.and_eq_true]
  tauto
theorem setOf_or (a b : U64) : setOf (a ||| b).val = setOf a.val ∪ setOf b.val := by
  ext i
  simp only [Finset.mem_union, mem_setOf, UScalar.val_or, Nat.testBit_or, Bool.or_eq_true]
  tauto
theorem setOf_not (a : U64) : setOf (~~~a).val = Icc 1 64 \ setOf a.val := by
  ext i
  simp only [Finset.mem_sdiff, mem_setOf, Finset.mem_Icc]
  refine and_congr_right fun hi => ?_
  have e : (~~~a).val.testBit (i - 1) = !a.val.testBit (i - 1) := by
    show (~~~a.bv).toNat.testBit (i - 1) = !a.bv.toNat.testBit (i - 1)
    rw [BitVec.testBit_toNat, BitVec.testBit_toNat, BitVec.getLsbD_not]
    have : i - 1 < 64 := by omega
    rw [decide_eq_true this, Bool.true_and]
  rw [e]; simp [hi]
theorem setOf_inj {a b : U64} (h : setOf a.val = setOf b.val) : a = b := by
  rw [UScalar.eq_equiv, ← bitset_setOf (u64_lt a), h, bitset_setOf (u64_lt b)]
/-- The word at place m of a list names the set at place m. -/
theorem IsSets.get {v : List U64} {l : List Parties} (h : IsSets v l) (hl : ∀ S ∈ l, S ⊆ Icc 1 64) {m : ℕ} (hm : m < l.length) :
    v.length = l.length ∧ setOf (v[m]!).val = l[m]! := by
  have e : v.length = l.length := by simpa using congrArg List.length h
  refine ⟨e, ?_⟩
  have k := congrArg (·[m]?) h
  simp only [nats, List.getElem?_map, List.getElem?_eq_getElem hm, List.getElem?_eq_getElem (e ▸ hm : m < v.length),
    Option.map_some, Option.some.injEq] at k
  rw [getElem!_pos v m (e ▸ hm), getElem!_pos l m hm, k, setOf_bitset (hl _ (List.getElem_mem hm))]
theorem Sets.isSets_length {v : List U64} {l : List Parties} (h : IsSets v l) : v.length = l.length := by
  simpa using congrArg List.length h
theorem mem_members {S : Parties} {i : ℕ} : i ∈ members S ↔ i ∈ S := Finset.mem_sort _
theorem members_length (S : Parties) : (members S).length = S.card := Finset.length_sort _
theorem Sets.members_rise (S : Parties) : (members S).Pairwise (· < ·) := (Finset.sortedLT_sort S).pairwise
theorem Sets.members_nodup (S : Parties) : (members S).Nodup := Finset.sort_nodup _ _
/-- A rising list is the list of the members of its set. -/
theorem Sets.members_eq {S : Parties} {l : List ℕ} (h : l.Pairwise (· < ·)) (e : ∀ i, i ∈ l ↔ i ∈ S) : l = members S :=
  h.eq_of_mem_iff (members_rise S) fun i => (e i).trans mem_members.symm
theorem Sets.idxOf_rise : ∀ {l : List ℕ}, l.Pairwise (· < ·) → ∀ {i}, i ∈ l → l.idxOf i = (l.filter (· < i)).length
  | [], _, _, h => by cases h
  | a :: l, hl, i, h => by
    rw [List.pairwise_cons] at hl
    by_cases c : a = i
    · subst c
      rw [List.idxOf_cons_self, List.filter_cons_of_neg (by simp), List.filter_eq_nil_iff.2 fun j hj => by
        have := hl.1 j hj; simp; omega]
      rfl
    · have hi : i ∈ l := (List.mem_cons.1 h).resolve_left (Ne.symm c)
      rw [List.idxOf_cons_ne _ c, List.filter_cons_of_pos (by simpa using hl.1 i hi), idxOf_rise hl.2 hi, List.length_cons]
theorem Sets.members_filter (S : Parties) (p : ℕ → Prop) [DecidablePred p] :
    (members S).filter (p ·) = members (S.filter p) :=
  members_eq ((members_rise S).filter _) fun i => by simp [mem_members]
theorem idxOf_members {S : Parties} {i : ℕ} (h : i ∈ S) : (members S).idxOf i = (S.filter (· < i)).card := by
  rw [idxOf_rise (members_rise S) (mem_members.2 h), members_filter, members_length]
theorem mem_holding {l : List Parties} {G : Parties} {m : ℕ} : m ∈ holding l G ↔ m < l.length ∧ G ⊆ l[m]! := by
  simp [holding]
theorem holding_sorted (l : List Parties) (G : Parties) : (holding l G).Pairwise (· < ·) :=
  (List.pairwise_lt_range).filter _
theorem mem_parties {ρ : Row} {i : ℕ} : i ∈ ρ.parties ↔ 1 ≤ i ∧ i ≤ ρ.N := by
  rw [Row.parties, List.mem_range'_1]; omega
/-- The number of set bits is the size of the set. -/
theorem Sets.card_setOf (n : ℕ) : (setOf n).card = ((List.range 64).filter n.testBit).length := by
  rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
  refine Finset.card_nbij' (· - 1) (· + 1) ?_ ?_ ?_ ?_
  · intro i hi
    have := mem_setOf.1 hi
    simp only [List.toFinset_filter, List.toFinset_range, Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq]
    exact ⟨by omega, this.2⟩
  · intro j hj
    simp only [List.toFinset_filter, List.toFinset_range, Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hj
    exact mem_setOf.2 ⟨⟨by simp, by show j + 1 ≤ 64; omega⟩, hj.2⟩
  · intro i hi
    have := mem_setOf.1 hi
    simp only; omega
  · intro j _; simp
theorem Sets.card_setOf_le (n : ℕ) : (setOf n).card ≤ 64 := (Finset.card_le_card (setOf_sub n)).trans (by simp)
theorem Sets.filter_succ (S : Parties) (k : ℕ) :
    S.filter (· < k + 1) = if k ∈ S then insert k (S.filter (· < k)) else S.filter (· < k) := by
  ext i
  split_ifs with c <;> simp only [Finset.mem_filter, Finset.mem_insert]
  · exact ⟨fun h => (Nat.lt_succ_iff_lt_or_eq.1 h.2).elim (fun k => .inr ⟨h.1, k⟩) .inl,
      fun h => h.elim (fun e => ⟨e ▸ c, by omega⟩) fun h => ⟨h.1, by omega⟩⟩
  · exact ⟨fun h => ⟨h.1, lt_of_le_of_ne (by omega) fun e => c (e ▸ h.1)⟩, fun h => ⟨h.1, by omega⟩⟩
theorem Sets.members_below (S : Parties) (k : ℕ) :
    members (S.filter (· < k + 1)) = members (S.filter (· < k)) ++ if k ∈ S then [k] else [] := by
  refine (members_eq ?_ fun i => ?_).symm
  · rw [List.pairwise_append]
    refine ⟨members_rise _, by split_ifs <;> simp, fun a ha b hb => ?_⟩
    split_ifs at hb
    · rw [List.mem_singleton.1 hb]; exact (Finset.mem_filter.1 (mem_members.1 ha)).2
    · cases hb
  · rw [filter_succ, List.mem_append, mem_members]
    split_ifs <;> simp [or_comm]
end Refine.RimeWider
