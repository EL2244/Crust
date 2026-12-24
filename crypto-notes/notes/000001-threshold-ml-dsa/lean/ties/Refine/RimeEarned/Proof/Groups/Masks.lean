import Refine.RimeEarned.Proof.Groups.Base
/-! # Sets as integers -/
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
theorem testBit_foldl (l : List ℕ) (Z u : ℕ) : (l.foldl (fun Z u => Z ||| 2 ^ u) Z).testBit u = true ↔ Z.testBit u = true ∨ u ∈ l := by
  induction l generalizing Z with
  | nil => simp
  | cons a l ih => rw [List.foldl_cons, ih, Nat.testBit_or, Nat.testBit_two_pow]; simp only [Bool.or_eq_true, decide_eq_true_iff, List.mem_cons, or_assoc, @eq_comm _ a u]
theorem testBit_mask (l : List ℕ) (u : ℕ) : (mask l).testBit u = true ↔ u ∈ l := by rw [mask, testBit_foldl]; simp
theorem bits_ext {a b : ℕ} (h : ∀ u, a.testBit u = true ↔ b.testBit u = true) : a = b :=
  Nat.eq_of_testBit_eq fun u => Bool.eq_iff_iff.2 (h u)
theorem bit_lt {w n u : ℕ} (h : w < 2 ^ n) (b : w.testBit u = true) : u < n := by
  by_contra c
  rw [Nat.testBit_lt_two_pow (h.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))] at b
  cases b
theorem lt_of_bits {w n : ℕ} (h : ∀ u, w.testBit u = true → u < n) : w < 2 ^ n :=
  Nat.lt_pow_two_of_testBit _ fun p hp => by rw [Bool.eq_false_iff]; exact fun b => by have := h p b; omega
theorem sub_iff {A B : ℕ} : A &&& B = A ↔ ∀ u, A.testBit u = true → B.testBit u = true :=
  ⟨fun h u a => by rw [← h, Nat.testBit_and, Bool.and_eq_true] at a; exact a.2,
    fun h => bits_ext fun u => by rw [Nat.testBit_and, Bool.and_eq_true]; exact ⟨fun a => a.1, fun a => ⟨a, h u a⟩⟩⟩
theorem mem_members {Z u : ℕ} : u ∈ members Z ↔ u < 32 ∧ Z.testBit u = true := by simp [members]
theorem members_sorted (Z : ℕ) : (members Z).Pairwise (· < ·) := List.pairwise_lt_range.filter _
theorem members_nodup (Z : ℕ) : (members Z).Nodup := List.nodup_range.filter _
theorem order_ext {r : ℕ → ℕ → Prop} (hr : ∀ a b, r a b → r b a → False) {a b : List ℕ} (ha : a.Pairwise r) (hb : b.Pairwise r)
    (h : ∀ u, u ∈ a ↔ u ∈ b) : a = b := by
  have nd {l : List ℕ} (hl : l.Pairwise r) : l.Nodup := hl.imp fun {x y} e (c : x = y) => hr x x (by rwa [← c] at e) (by rwa [← c] at e)
  exact List.Perm.eq_of_pairwise (fun x y _ _ e e' => (hr x y e e').elim) ha hb ((List.perm_ext_iff_of_nodup (nd ha) (nd hb)).2 h)
theorem members_mask {l : List ℕ} (hs : l.Pairwise (· < ·)) (hl : ∀ u ∈ l, u < 32) : members (mask l) = l :=
  order_ext (fun _ _ => lt_asymm) (members_sorted _) hs fun u => by
    rw [mem_members, testBit_mask]; exact ⟨fun a => a.2, fun a => ⟨hl u a, a⟩⟩
theorem mask_members {Z : ℕ} (h : Z < 2 ^ 32) : mask (members Z) = Z :=
  bits_ext fun u => by rw [testBit_mask, mem_members]; exact ⟨fun a => a.2, fun a => ⟨bit_lt h a, a⟩⟩
theorem mask_lt {l : List ℕ} {n : ℕ} (h : ∀ u ∈ l, u < n) : mask l < 2 ^ n := lt_of_bits fun u b => h u ((testBit_mask l u).1 b)
theorem testBit_all (n u : ℕ) : (all n).testBit u = decide (u < n) := Nat.testBit_two_pow_sub_one n u
theorem members_all {n : ℕ} (h : n ≤ 32) : members (all n) = List.range n :=
  order_ext (fun _ _ => lt_asymm) (members_sorted _) List.pairwise_lt_range fun u => by
    rw [mem_members, testBit_all, List.mem_range, decide_eq_true_iff]; omega
theorem size_le_of {Z : ℕ} {l : List ℕ} (h : ∀ u < 32, Z.testBit u = true → u ∈ l) : size Z ≤ l.length :=
  (List.subperm_of_subset (members_nodup Z) fun u a => h u (mem_members.1 a).1 (mem_members.1 a).2).length_le
theorem size_le {Z n : ℕ} (h : Z < 2 ^ n) : size Z ≤ n :=
  (size_le_of (l := List.range n) fun _ _ b => List.mem_range.2 (bit_lt h b)).trans (by simp)
theorem size_mask_le (l : List ℕ) : size (mask l) ≤ l.length := size_le_of fun u _ b => (testBit_mask l u).1 b
theorem size_mono {A B : ℕ} (h : A &&& B = A) : size A ≤ size B := size_le_of fun u a b => mem_members.2 ⟨a, sub_iff.1 h u b⟩
theorem size_pos {Z u : ℕ} (hu : u < 32) (h : Z.testBit u = true) : 1 ≤ size Z := List.length_pos_of_mem (mem_members.2 ⟨hu, h⟩)
theorem size_pow {u : ℕ} (hu : u < 32) : size (2 ^ u) = 1 := by
  have := members_mask (l := [u]) (by simp) (by simpa)
  rw [size, show 2 ^ u = mask [u] by simp [mask], this]; rfl
/-- The size of a union of sets with no common member. -/
theorem size_or {A B : ℕ} (h : A &&& B = 0) : size (A ||| B) = size A + size B := by
  rw [size, size, size, ← List.length_append]
  refine ((List.perm_ext_iff_of_nodup (members_nodup _) (List.nodup_append.2 ⟨members_nodup _, members_nodup _, fun a ha b hb e => ?_⟩)).2
    fun u => ?_).length_eq
  · have := congrArg (·.testBit a) h
    simp [(mem_members.1 ha).2, e ▸ (mem_members.1 hb).2] at this
  · simp only [mem_members, List.mem_append, Nat.testBit_or, Bool.or_eq_true]; tauto
theorem sub_members {Z : ℕ} {x : List ℕ} (h : x.Sublist (members Z)) : members (mask x) = x :=
  members_mask ((members_sorted Z).sublist h) fun _ a => (mem_members.1 (h.subset a)).1
theorem mem_ordered {Z c M : ℕ} (h : Z < 2 ^ 32) : M ∈ ordered Z c ↔ M &&& Z = M ∧ size M = c := by
  rw [ordered, List.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨s, e⟩ := (Picks.mem_subsets _ _ _).1 hx
    exact ⟨sub_iff.2 fun u b => (mem_members.1 (s.subset ((testBit_mask x u).1 b))).2, by rw [size, sub_members s, e]⟩
  · rintro ⟨s, e⟩
    refine ⟨members M, (Picks.mem_subsets _ _ _).2 ⟨?_, e⟩, mask_members ((s ▸ Nat.and_le_right : M ≤ Z).trans_lt h)⟩
    exact List.monotone_filter_right _ fun u a => sub_iff.1 s u a
theorem ordered_nodup (Z c : ℕ) : (ordered Z c).Nodup :=
  (Picks.subsets_nodup _ _ (members_nodup Z)).map_on fun x hx y hy e => by
    rw [← sub_members ((Picks.mem_subsets _ _ _).1 hx).1, e, sub_members ((Picks.mem_subsets _ _ _).1 hy).1]
theorem ordered_length (Z c : ℕ) : (ordered Z c).length = (size Z).choose c := by rw [ordered, List.length_map, Picks.subsets_length]; rfl
/-- The lowest place at which the sets differ belongs to A. -/
def Before (A B : ℕ) : Prop := ∃ u, A.testBit u = true ∧ ¬ B.testBit u = true ∧ ∀ v < u, (A.testBit v = true ↔ B.testBit v = true)
theorem Before.asymm {A B : ℕ} (h : Before A B) (h' : Before B A) : False := by
  obtain ⟨u, a1, a2, a3⟩ := h
  obtain ⟨v, b1, b2, b3⟩ := h'
  rcases lt_trichotomy u v with c | c | c
  exacts [a2 ((b3 u c).2 a1), a2 (c ▸ b1), b2 ((a3 v c).2 b1)]
theorem subsets_before : ∀ (l : List ℕ) (k : ℕ), l.Pairwise (· < ·) →
    (subsets k l).Pairwise fun x y => ∃ u, u ∈ x ∧ u ∉ y ∧ ∀ v < u, (v ∈ x ↔ v ∈ y)
  | l, 0, _ => by simp [subsets]
  | [], k + 1, _ => by simp [subsets]
  | a :: l, k + 1, h => by
    rw [List.pairwise_cons] at h
    rw [subsets, List.pairwise_append, List.pairwise_map]
    refine ⟨(subsets_before l k h.2).imp_of_mem fun {x y} hx _ ⟨u, a1, a2, a3⟩ => ⟨u, by simp [a1], ?_, fun v hv => by simp [a3 v hv]⟩,
      subsets_before l (k + 1) h.2, fun x hx y hy => ?_⟩
    · have := h.1 u (((Picks.mem_subsets _ _ _).1 hx).1.subset a1)
      simp [a2]; omega
    · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hx
      have hz := ((Picks.mem_subsets _ _ _).1 hz).1.subset
      have hy := ((Picks.mem_subsets _ _ _).1 hy).1.subset
      refine ⟨a, by simp, fun c => lt_irrefl _ (h.1 a (hy c)), fun v hv => ⟨fun c => ?_, fun c => ?_⟩⟩
      · rcases List.mem_cons.1 c with c | c
        · omega
        · have := h.1 v (hz c); omega
      · have := h.1 v (hy c); omega
theorem ordered_before (Z c : ℕ) : (ordered Z c).Pairwise Before :=
  List.pairwise_map.2 ((subsets_before _ c (members_sorted Z)).imp fun ⟨u, a1, a2, a3⟩ =>
    ⟨u, (testBit_mask _ u).2 a1, fun c => a2 ((testBit_mask _ u).1 c), fun v hv => by rw [testBit_mask, testBit_mask, a3 v hv]⟩)
/-- The sets that hold G, in order, are G joined with the sets of other members, in order. -/
theorem filter_ordered {Z Y G c : ℕ} (hZ : Z < 2 ^ 32) (hG : G &&& Z = G) (hc : size G ≤ c)
    (hY : ∀ u, Y.testBit u = (Z.testBit u && !G.testBit u)) :
    (ordered Z c).filter (G &&& · = G) = (ordered Y (c - size G)).map (G ||| ·) := by
  have y32 : Y < 2 ^ 32 := lt_of_bits fun u b => by rw [hY, Bool.and_eq_true] at b; exact bit_lt hZ b.1
  have out {A : ℕ} (h : A &&& Y = A) (u : ℕ) (b : A.testBit u = true) : Z.testBit u = true ∧ G.testBit u = false := by
    have := sub_iff.1 h u b
    simpa [hY] using this
  have apart {A : ℕ} (h : A &&& Y = A) : G &&& A = 0 := bits_ext fun u => by
    have := out h u
    simp only [Nat.testBit_and, Bool.and_eq_true, Nat.zero_testBit, Bool.false_eq_true, iff_false, not_and]
    intro g a; rw [(this a).2] at g; cases g
  refine order_ext (fun _ _ => Before.asymm) ((ordered_before Z c).filter _) (List.pairwise_map.2
    ((ordered_before Y _).imp_of_mem ?_)) fun M => ?_
  · rintro A B hA - ⟨u, a1, a2, a3⟩
    refine ⟨u, by simp [a1], by simp [a2, (out ((mem_ordered y32).1 hA).1 u a1).2], fun v hv => ?_⟩
    simp only [Nat.testBit_or, Bool.or_eq_true, a3 v hv]
  · rw [List.mem_filter, mem_ordered hZ, decide_eq_true_iff, List.mem_map]
    constructor
    · rintro ⟨⟨s, e⟩, g⟩
      have sub : (M &&& Y) &&& Y = M &&& Y := by rw [Nat.and_assoc, Nat.and_self]
      have j : G ||| (M &&& Y) = M := bits_ext fun u => by
        have a := sub_iff.1 s u; have b := sub_iff.1 g u
        simp only [Nat.testBit_or, Nat.testBit_and, hY]
        revert a b; cases G.testBit u <;> cases M.testBit u <;> cases Z.testBit u <;> simp
      exact ⟨M &&& Y, (mem_ordered y32).2 ⟨sub, by rw [← e, ← j, size_or (apart sub), j]; omega⟩, j⟩
    · rintro ⟨A, hA, rfl⟩
      obtain ⟨s, e⟩ := (mem_ordered y32).1 hA
      refine ⟨⟨sub_iff.2 fun u b => ?_, by rw [size_or (apart s)]; omega⟩, sub_iff.2 fun u b => by simp [b]⟩
      rw [Nat.testBit_or, Bool.or_eq_true] at b
      exact b.elim (sub_iff.1 hG u) fun b => (out s u b).1
theorem mem_windows {h Z H : ℕ} (h0 : 0 < h) (hZ : Z < 2 ^ 32) (hH : H ∈ windows h Z) : H &&& Z = H ∧ size H ≤ h := by
  unfold windows at hH
  dsimp only at hH
  split_ifs at hH with c
  · rw [List.mem_singleton.1 hH]; exact ⟨Nat.and_self _, c⟩
  · obtain ⟨w, -, rfl⟩ := List.mem_map.1 hH
    refine ⟨sub_iff.2 fun u b => ?_, (size_mask_le _).trans (by simp)⟩
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 ((testBit_mask _ u).1 b)
    exact (mem_members.1 (get_mem (Nat.mod_lt _ (show 0 < size Z by omega)))).2
theorem windows_length {h Z : ℕ} : (windows h Z).length ≤ max 1 (size Z) := by
  unfold windows
  dsimp only
  split_ifs
  · simp
  · rw [List.length_map, List.length_range]; exact (Nat.div_le_self _ _).trans (le_max_right ..)
theorem windows_small {h Z : ℕ} (hz : size Z ≤ h) : windows h Z = [Z] := if_pos hz
end Refine.RimeEarned.Groups
