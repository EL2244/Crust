import Refine.RimeEarned.Proof.Lists
import Refine.RimeEarned.Proof.Pieces.Base
/-! # Sets of parties, as lists and as bits -/
noncomputable section
namespace Refine.RimeEarned.Pieces
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust rime_earned rime_earned.capped rime_earned.pieces RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly Red AllRed rq ri si vq IsMatrix)
open Rime (ascii xorBytes)
open RimeCappedAny (Parties subsets bitset holding whole Size)
open Basics
set_option linter.unusedSectionVars false
variable {ρ : Row}

/-- The word has bit j - 1 set just for the members j of G. -/
def Names (s : U64) (G : Parties) : Prop := ∀ j, j ∈ G ↔ 1 ≤ j ∧ s.val.testBit (j - 1)
/-- The same for a rising list. -/
def IsSet (s : U64) (S : Parties) : Prop := Names s S ∧ S.Pairwise (· < ·)
abbrev AreSets (v : List U64) (L : List Parties) : Prop := List.Forall₂ IsSet v L

theorem mem_subsets : ∀ {l : List ℕ} {k S}, S ∈ subsets k l ↔ S.length = k ∧ S.Sublist l
  | _, 0, S => by
    rw [subsets, List.mem_singleton, List.length_eq_zero_iff]
    exact ⟨fun e => ⟨e, e ▸ List.nil_sublist _⟩, And.left⟩
  | [], k + 1, S => by
    simp only [subsets, List.not_mem_nil, List.sublist_nil, false_iff, not_and]
    rintro h rfl; cases h
  | a :: l, k + 1, S => by
    rw [subsets, List.mem_append, List.mem_map, mem_subsets, List.sublist_cons_iff]
    constructor
    · rintro (⟨T, hT, rfl⟩ | h)
      · rw [mem_subsets] at hT
        exact ⟨by simp [hT.1], .inr ⟨T, rfl, hT.2⟩⟩
      · exact ⟨h.1, .inl h.2⟩
    · rintro ⟨h, h' | ⟨T, rfl, hT⟩⟩
      · exact .inr ⟨h, h'⟩
      · exact .inl ⟨T, mem_subsets.2 ⟨by simpa using h, hT⟩, rfl⟩
theorem subsets_nodup : ∀ {l : List ℕ} (k : ℕ), l.Nodup → (subsets k l).Nodup
  | _, 0, _ => by rw [subsets]; simp
  | [], k + 1, _ => by rw [subsets]; simp
  | a :: l, k + 1, h => by
    rw [List.nodup_cons] at h
    rw [subsets, List.nodup_append]
    refine ⟨(subsets_nodup k h.2).map fun _ _ e => List.tail_eq_of_cons_eq e, subsets_nodup _ h.2, ?_⟩
    rintro S hS T hT rfl
    obtain ⟨U, -, rfl⟩ := List.mem_map.1 hS
    exact h.1 ((mem_subsets.1 hT).2.subset List.mem_cons_self)
/-- A member of a row's lists rises, has its size and lies in 1 to N. -/
theorem mem_sets {k S} : S ∈ ρ.sets k ↔ S.length = k ∧ S.Pairwise (· < ·) ∧ ∀ j ∈ S, 1 ≤ j ∧ j ≤ ρ.N := by
  rw [Row.sets, mem_subsets]
  refine and_congr_right fun _ => ⟨fun h => ⟨List.Pairwise.sublist h List.pairwise_lt_range', fun j hj => ?_⟩, fun h => ?_⟩
  · have := List.mem_range'_1.1 (h.subset hj); omega
  · refine List.sublist_of_subperm_of_pairwise (List.subperm_of_subset h.1.nodup fun j hj => ?_) h.1 List.pairwise_lt_range'
    have := h.2 j hj
    exact List.mem_range'_1.2 (by omega)
theorem sets_nodup (ρ : Row) (k : ℕ) : (ρ.sets k).Nodup := subsets_nodup k List.nodup_range'
theorem testBit_bitset {S : Parties} (hr : S.Pairwise (· < ·)) (h1 : ∀ j ∈ S, 1 ≤ j) (b : ℕ) : (bitset S).testBit b ↔ b + 1 ∈ S := by
  have e : bitset S = ((S.map (· - 1)).map (2 ^ ·)).sum := by rw [bitset, List.map_map]; rfl
  have s : (S.map (· - 1)).SortedLT := by
    rw [List.sortedLT_iff_pairwise, List.pairwise_map]
    exact hr.imp_of_mem fun ha _ h => by have := h1 _ ha; omega
  rw [← Nat.mem_bitIndices, e, Nat.bitIndices_sum_map_two_pow s, List.mem_map]
  constructor
  · rintro ⟨j, hj, rfl⟩
    rwa [Nat.sub_add_cancel (h1 j hj)]
  · exact fun h => ⟨_, h, rfl⟩
theorem Names.bit {s G} (h : Names s G) (b : ℕ) : s.val.testBit b ↔ b + 1 ∈ G := by rw [h]; simp
theorem Names.of_bit {s : U64} {G : Parties} (h1 : ∀ j ∈ G, 1 ≤ j) (h : ∀ b, s.val.testBit b ↔ b + 1 ∈ G) : Names s G := fun j =>
  ⟨fun hj => ⟨h1 j hj, (h _).2 (by rwa [Nat.sub_add_cancel (h1 j hj)])⟩, fun hj => by
    have := (h _).1 hj.2; rwa [Nat.sub_add_cancel hj.1] at this⟩
theorem Names.pos {s G} (h : Names s G) : ∀ j ∈ G, 1 ≤ j ∧ j ≤ 64 := fun j hj => by
  obtain ⟨h1, h2⟩ := (h j).1 hj
  refine ⟨h1, ?_⟩
  by_contra c
  have b : s.val < 2 ^ 64 := s.hBounds
  rw [Nat.testBit_lt_two_pow (b.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))] at h2
  cases h2
theorem IsSet.val {s S} (h : IsSet s S) : s.val = bitset S :=
  Nat.eq_of_testBit_eq fun b => Bool.eq_iff_iff.2 ((h.1.bit b).trans (testBit_bitset h.2 (fun j hj => (h.1.pos j hj).1) b).symm)
theorem IsSet.of_val {s : U64} {S : Parties} (e : s.val = bitset S) (hr : S.Pairwise (· < ·)) (h1 : ∀ j ∈ S, 1 ≤ j) : IsSet s S :=
  ⟨.of_bit h1 fun b => by rw [e]; exact testBit_bitset hr h1 b, hr⟩
theorem IsSet.unique {s S S'} (h : IsSet s S) (h' : IsSet s S') : S = S' :=
  h.2.eq_of_mem_iff h'.2 fun j => (h.1 j).trans (h'.1 j).symm
/-- The members of a word, in rising order. -/
def membersOf (n : ℕ) : Parties := (List.range' 1 64).filter fun j => n.testBit (j - 1)
theorem isSet_members (s : U64) : IsSet s (membersOf s.val) := by
  refine ⟨fun j => ?_, List.Pairwise.filter _ List.pairwise_lt_range'⟩
  rw [membersOf, List.mem_filter, List.mem_range'_1]
  refine ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, ?_⟩, h.2⟩⟩
  by_contra c
  have b : s.val < 2 ^ 64 := s.hBounds
  rw [Nat.testBit_lt_two_pow (b.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))] at h
  cases h.2
theorem exists_set (s : U64) : ∃ S, IsSet s S := ⟨_, isSet_members s⟩
theorem IsSet.le {s S} (h : IsSet s S) : S.length ≤ 64 ∧ ∀ j ∈ S, 1 ≤ j ∧ j ≤ 64 :=
  ⟨by rw [h.unique (isSet_members s)]; exact (List.length_filter_le _ _).trans (by simp), h.1.pos⟩
theorem IsSet.inter {a b A B} (ha : IsSet a A) (hb : Names b B) : IsSet (a &&& b) (A ∩ B) := by
  refine ⟨fun j => ?_, ha.2.filter _⟩
  rw [List.mem_inter_iff, ha.1, hb, UScalar.val_and, Nat.testBit_and, Bool.and_eq_true]
  tauto
theorem testBit_not_word (o : U64) (b : ℕ) : (~~~o).val.testBit b = (decide (b < 64) && !o.val.testBit b) := by
  show (~~~o.bv).toNat.testBit b = _
  rw [BitVec.testBit_toNat, BitVec.getLsbD_not]; rfl
theorem IsSet.erase {a o A i} (ha : IsSet a A) (ho : Names o [i]) : IsSet (a &&& ~~~o) (A.erase i) := by
  refine ⟨fun j => ?_, ha.2.sublist List.erase_sublist⟩
  have h := ho j
  have p := ha.1.pos j
  rw [ha.2.nodup.mem_erase_iff, UScalar.val_and, Nat.testBit_and, testBit_not_word]
  rw [List.mem_singleton] at h
  rw [ha.1] at p ⊢
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', ← Bool.not_eq_true]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h2.1, h2.2, by have := p h2; omega, fun c => h1 (h.2 ⟨h2.1, c⟩)⟩
  · rintro ⟨h1, h2, -, h3⟩
    exact ⟨fun c => h3 (h.1 c).2, h1, h2⟩
theorem Names.union {a b A B} (ha : Names a A) (hb : Names b B) : Names (a ||| b) (A ++ B) := fun j => by
  rw [List.mem_append, ha, hb, UScalar.val_or, Nat.testBit_or, Bool.or_eq_true]
  tauto
theorem Names.subset {u s U G} (hu : Names u U) (hs : Names s G) : u &&& s = s ↔ G ⊆ U := by
  constructor
  · intro e j hj
    have := (hs j).1 hj
    rw [← e, UScalar.val_and, Nat.testBit_and, Bool.and_eq_true] at this
    exact (hu j).2 ⟨this.1, this.2.1⟩
  · intro h
    refine UScalar.eq_of_val_eq (Nat.eq_of_testBit_eq fun b => ?_)
    rw [UScalar.val_and, Nat.testBit_and]
    cases c : s.val.testBit b
    · simp
    · simpa using (hu.bit b).2 (h ((hs.bit b).1 c))
/-- The lists that IsShares fixes by their values. -/
theorem are_sets_iff {v : List U64} {L : List Parties} (hL : ∀ S ∈ L, S.Pairwise (· < ·) ∧ ∀ j ∈ S, 1 ≤ j) :
    AreSets v L ↔ nats v = L.map bitset := by
  induction L generalizing v with
  | nil => simp [AreSets, nats]
  | cons S L ih =>
    cases v with
    | nil => simp [AreSets, nats]
    | cons s v =>
      have := hL S List.mem_cons_self
      rw [AreSets, List.forall₂_cons, ← AreSets, ih fun T hT => hL T (List.mem_cons_of_mem _ hT)]
      simp only [nats, List.map_cons, List.cons.injEq]
      exact and_congr_left fun _ => ⟨IsSet.val, fun e => .of_val e this.1 this.2⟩
theorem bitset_inj {S T : Parties} (hS : S.Pairwise (· < ·) ∧ ∀ j ∈ S, 1 ≤ j) (hT : T.Pairwise (· < ·) ∧ ∀ j ∈ T, 1 ≤ j)
    (e : bitset S = bitset T) : S = T := by
  refine hS.1.eq_of_mem_iff hT.1 fun j => ?_
  cases j with
  | zero => exact ⟨fun h => absurd (hS.2 _ h) (by omega), fun h => absurd (hT.2 _ h) (by omega)⟩
  | succ b => rw [← testBit_bitset hS.1 hS.2, ← testBit_bitset hT.1 hT.2, e]
theorem mem_holding {L : List Parties} {G m} : m ∈ holding L G ↔ m < L.length ∧ G ⊆ L[m]! := by
  simp [holding]
theorem holding_sorted (L : List Parties) (G : Parties) : (holding L G).Pairwise (· < ·) := List.pairwise_lt_range.filter _
theorem idxOf_rising {S : Parties} (h : S.Pairwise (· < ·)) {i} (hi : i ∈ S) : S.idxOf i = (S.filter (· < i)).length := by
  induction S with
  | nil => cases hi
  | cons a S ih =>
    rw [List.pairwise_cons] at h
    by_cases c : a = i
    · subst c
      rw [List.idxOf_cons_self, List.filter_cons_of_neg (by simp), List.filter_eq_nil_iff.2 fun j hj => by simpa using (h.1 j hj).le]
      rfl
    · have m := (List.mem_cons.1 hi).resolve_left (Ne.symm c)
      rw [List.idxOf_cons_ne _ c, List.filter_cons_of_pos (by simpa using h.1 i m), List.length_cons, ih h.2 m]
theorem members_eq (h : ρ.kind = .pieces) (n : ℕ) : ρ.members n = membersOf n := by
  rw [Row.members, Row.base, if_neg (by simp [h]), membersOf, List.range'_eq_map_range, List.filter_map]
  simp [Function.comp_def, Nat.add_comm]
theorem members_length (n : ℕ) : (membersOf n).length = ((List.range 64).filter n.testBit).length := by
  rw [membersOf, List.range'_eq_map_range, List.filter_map, List.length_map]
  simp [Function.comp_def]
/-- A set that passed (C1) is one of the sets of T parties. -/
theorem quorum_mem (h : ρ.kind = .pieces) (s : U64) (hq : ρ.Quorum s.val) :
    IsSet s (ρ.members s.val) ∧ ρ.members s.val ∈ ρ.sets ρ.T := by
  have a := isSet_members s
  rw [← members_eq h] at a
  refine ⟨a, mem_sets.2 ⟨hq.2, a.2, fun j hj => ?_⟩⟩
  obtain ⟨j1, j2⟩ := (a.1 j).1 hj
  refine ⟨j1, ?_⟩
  by_contra c
  rw [Nat.testBit_lt_two_pow (hq.1.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))] at j2
  cases j2
end Refine.RimeEarned.Pieces
