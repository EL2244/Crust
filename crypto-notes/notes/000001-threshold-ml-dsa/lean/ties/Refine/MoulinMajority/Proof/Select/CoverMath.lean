import Refine.MoulinMajority.Proof.Select.Cycles
/-! # Covers of a graph -/
namespace Refine.Moulin.Plan
open Rust moulin_core moulin_majority
open Aeneas Aeneas.Std Finset
variable {a : Std.Array U128 129#usize} {R C R' C' R'' C'' W : Finset ℕ}

structure Below (a : Std.Array U128 129#usize) (R C R' C' : Finset ℕ) : Prop where
  rest : R' ⊆ R
  grow : C ⊆ C'
  within : C' ⊆ C ∪ R
  apart : Disjoint R' C'
  sound : ∀ W, Covers a R' W → Covers a R (C' ∪ W)
def Reach (a : Std.Array U128 129#usize) (R C : Finset ℕ) (m : ℕ) : Prop := ∃ W, Covers a R W ∧ #C + #W ≤ m

theorem Covers.mono (h : Covers a R W) {W' : Finset ℕ} (hW : W ⊆ W') : Covers a R W' := fun u hu w hw =>
  (h u hu w hw).imp (@hW u) (@hW w)
theorem Covers.less (h : Covers a R W) (hR : R' ⊆ R) {X : Finset ℕ} (hX : Disjoint R' X) : Covers a R' (W \ X) :=
  fun u hu w hw => by
    rw [mem_inter] at hw
    refine (h u (hR hu) w (mem_inter.2 ⟨hw.1, hR hw.2⟩)).imp (fun x => ?_) fun x => ?_
    · exact mem_sdiff.2 ⟨x, disjoint_left.1 hX hu⟩
    · exact mem_sdiff.2 ⟨x, disjoint_left.1 hX hw.2⟩
theorem Below.refl (h : Disjoint R C) : Below a R C R C :=
  ⟨subset_rfl, subset_rfl, subset_union_left, h, fun _ h => h.mono subset_union_right⟩
theorem Below.trans (h : Below a R C R' C') (h' : Below a R' C' R'' C'') : Below a R C R'' C'' :=
  ⟨h'.rest.trans h.rest, h.grow.trans h'.grow,
    h'.within.trans (union_subset h.within (h.rest.trans subset_union_right)), h'.apart,
    fun W hW => (h.sound _ (h'.sound W hW)).mono (union_subset (h'.grow.trans subset_union_left) subset_rfl)⟩
theorem below_around (hs : Simple a) (hd : Disjoint R C) {s : ℕ} :
    Below a R C (R \ (nb a s ∩ R ∪ {s})) (C ∪ nb a s ∩ R) := by
  refine ⟨sdiff_subset, subset_union_left, union_subset_union_right inter_subset_right, ?_, fun W hW u hu w hw => ?_⟩
  · rw [disjoint_union_right]
    exact ⟨hd.mono_left sdiff_subset, sdiff_disjoint.mono_right subset_union_left⟩
  · have := hW u
    have := hs.symm u w
    simp only [mem_sdiff, mem_union, mem_inter, mem_singleton] at *
    by_cases h1 : u = s <;> by_cases h2 : w = s <;> grind
theorem below_self (hd : Disjoint R C) {s : ℕ} (hsR : s ∈ R) : Below a R C (R \ {s}) (C ∪ {s}) := by
  refine ⟨sdiff_subset, subset_union_left, union_subset_union_right (by simpa using hsR), ?_, fun W hW u hu w hw => ?_⟩
  · rw [disjoint_union_right]
    exact ⟨hd.mono_left sdiff_subset, sdiff_disjoint⟩
  · have := hW u
    simp only [mem_sdiff, mem_union, mem_inter, mem_singleton] at *
    by_cases h1 : u = s <;> by_cases h2 : w = s <;> grind
theorem reach_of {m : ℕ} {X Y : Finset ℕ} (hW : Covers a R W) (hm : #C + #W ≤ m) (hR : R' ⊆ R) (hX : Disjoint R' X)
    (hXW : X ⊆ W) (hY : #Y ≤ #X) : Reach a R' (C ∪ Y) m := by
  refine ⟨W \ X, hW.less hR hX, ?_⟩
  have := card_union_le C Y
  have := card_sdiff_of_subset hXW
  have := card_le_card hXW
  omega
theorem reach_branch {s m : ℕ} (hsR : s ∈ R) (h : Reach a R C m) :
    Reach a (R \ (nb a s ∩ R ∪ {s})) (C ∪ nb a s ∩ R) m ∨ Reach a (R \ {s}) (C ∪ {s}) m := by
  obtain ⟨W, hW, hm⟩ := h
  by_cases h : s ∈ W
  · exact .inr (reach_of hW hm sdiff_subset sdiff_disjoint (by simpa using h) le_rfl)
  · exact .inl (reach_of hW hm sdiff_subset (sdiff_disjoint.mono_right subset_union_left)
      (fun w hw => (hW s hsR w hw).resolve_left h) le_rfl)
theorem reach_low {s m : ℕ} (hsR : s ∈ R) (h1 : #(nb a s ∩ R) ≤ 1) (h : Reach a R C m) :
    Reach a (R \ (nb a s ∩ R ∪ {s})) (C ∪ nb a s ∩ R) m := by
  obtain ⟨W, hW, hm⟩ := h
  by_cases h : s ∈ W
  · exact reach_of hW hm sdiff_subset (X := {s}) (sdiff_disjoint.mono_right subset_union_right) (by simpa using h) (by simpa using h1)
  · exact reach_of hW hm sdiff_subset (sdiff_disjoint.mono_right subset_union_left)
      (fun w hw => (hW s hsR w hw).resolve_left h) le_rfl

def weight (b c : ℕ) : ℕ := 2 ^ (b - c + 1) - 1
theorem weight_pos (b c : ℕ) : 1 ≤ weight b c := by
  have := Nat.one_le_two_pow (n := b - c); unfold weight; rw [pow_succ]; omega
theorem weight_anti (b : ℕ) {c c' : ℕ} (h : c ≤ c') : weight b c' ≤ weight b c :=
  Nat.sub_le_sub_right (Nat.pow_le_pow_right two_pos (by omega)) 1
theorem weight_split {b c : ℕ} (h : c + 1 ≤ b) : 2 * weight b (c + 1) + 1 = weight b c := by
  have := Nat.one_le_two_pow (n := b - (c + 1) + 1)
  unfold weight; rw [show b - c + 1 = (b - (c + 1) + 1) + 1 by omega, pow_succ 2 (b - (c + 1) + 1)]; omega

def Partners (l : List (U8 × U8)) (a : Std.Array U128 129#usize) : Prop :=
  ∀ u w, w ∈ nb a u ↔ ∃ p ∈ l, (u = p.1.val ∧ w = p.2.val) ∨ (u = p.2.val ∧ w = p.1.val)
variable {l : List (U8 × U8)}
theorem Partners.simple (h : Partners l a) (hl : Plain 128 l) : Simple a :=
  ⟨fun u w x => by obtain ⟨p, hp, x⟩ := (h u w).1 x; exact (h w u).2 ⟨p, hp, by omega⟩,
    fun u x => by obtain ⟨p, hp, x⟩ := (h u u).1 x; have := hl p hp; omega⟩
theorem Partners.covers (h : Partners l a) : Covers a (endsOf l) W ↔ MoulinMajority.IsCover (edges l).toFinset W := by
  constructor
  · intro x e he
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 he)
    have m1 : p.1.val ∈ edge p := mem_edge.2 (.inl rfl)
    have m2 : p.2.val ∈ edge p := mem_edge.2 (.inr rfl)
    rcases x p.1.val (mem_endsOf.2 ⟨p, hp, m1⟩) p.2.val
      (mem_inter.2 ⟨(h _ _).2 ⟨p, hp, .inl ⟨rfl, rfl⟩⟩, mem_endsOf.2 ⟨p, hp, m2⟩⟩) with y | y
    · exact ⟨_, mem_inter.2 ⟨m1, y⟩⟩
    · exact ⟨_, mem_inter.2 ⟨m2, y⟩⟩
  · intro x u _ w hw
    obtain ⟨p, hp, y⟩ := (h u w).1 (mem_inter.1 hw).1
    obtain ⟨s, hs⟩ := x (edge p) (List.mem_toFinset.2 (List.mem_map_of_mem hp))
    rw [mem_inter, mem_edge] at hs
    obtain ⟨h1 | h1, h2⟩ := hs <;> rcases y with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [← h1, h2]
end Refine.Moulin.Plan
