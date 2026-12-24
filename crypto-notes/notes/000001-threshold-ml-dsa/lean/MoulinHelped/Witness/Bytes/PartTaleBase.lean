import MoulinHelped.Witness.Bytes.PartAlone
noncomputable section
namespace MoulinHelped.OnBytes.Witness
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped MoulinHelped.Approvals
open Moulin.Proof.Box (Ora X)
open MoulinHelped.Witness (small small_ok mem_small_C small_on_zero)
open Common.Hop (fixed_bind fixed_pure fixed_map)
open MoulinHelped.ByteBlame (Account)

def pwG₄ : Setup := ⟨4, 1, 0, 0, 0, 0, univ.filter fun j => j.val < 1, fun _ => 0, fun j => j.val + 1, fun _ => 3, fun _ => .c32, fun _ => 1⟩
theorem pw_on₄ : pwG₄.members 0 = univ := by ext j; simp [Setup.members, pwG₄]
theorem pw_ok₄ : pwG₄.Ok := by
  refine ⟨fun j => ⟨by simp [pwG₄], by have := j.2; simp only [pwG₄] at this ⊢; omega⟩, fun ρ => ⟨?_, ?_, ?_⟩⟩
  · intro a _ b _ hab; simp only [pwG₄]; exact Nat.succ_lt_succ hab
  · calc #(pwG₄.members ρ ∩ pwG₄.corrupt) ≤ #pwG₄.corrupt := card_le_card inter_subset_right
      _ = 1 := by decide
      _ = pwG₄.f ρ := by simp [Setup.f, pwG₄]
  · by_cases hρ : ρ = 0
    · subst hρ; right
      refine ⟨by simp [pwG₄], by rw [pw_on₄, Finset.card_fin]; simp [pwG₄, Setup.minBatch], by simp [pwG₄, Up.most]⟩
    · left; ext j; simp only [notMem_empty, iff_false]; intro h; exact hρ (mem_filter.1 h).2.symm

theorem pw_stuck {G : Setup} (ρ : ℕ) (z : Search G) : (({ stuck := true } : Selector G).pick ρ z).2 = none := by
  simp [Selector.pick]
theorem pw_empty (z : Search pwG₄) : (({} : Selector pwG₄).pick 0 z).2 ≠ none := by
  have hn : (0 : ℤ) ≤ ↑(#(pwG₄.members 0)) - ↑(pwG₄.minBatch 0) := by rw [pw_on₄, Finset.card_univ, Fintype.card_fin]; simp [pwG₄, Setup.minBatch]
  obtain ⟨U, hU⟩ : ∃ U, z.cover [] (↑(#(pwG₄.members 0)) - ↑(pwG₄.minBatch 0)) = some U := by
    rcases h : z.cover [] (↑(#(pwG₄.members 0)) - ↑(pwG₄.minBatch 0)) with _ | U
    · have := (z.least [] _).2 h ∅ (fun e he => by simp at he)
      rw [card_empty, Nat.cast_zero] at this
      exact absurd this (not_lt.2 hn)
    · exact ⟨U, h⟩
  simp [Selector.pick, leave, among, apart, hU, Option.filter]

theorem pw_K₁ (missed : Finset (Party G₁)) : ¬ #((G₁.corrupt ∪ missed) ∩ G₁.members 0) ≤ #(G₁.members 0) - G₁.minBatch 0 := by
  have h0 : #(G₁.members 0) - G₁.minBatch 0 = 0 := by rw [small_on_zero, Finset.card_univ, Fintype.card_fin]; simp [small, Setup.minBatch]
  rw [h0, Nat.le_zero, card_eq_zero]
  intro h
  have : (⟨0, by simp [small]⟩ : Party G₁) ∈ (G₁.corrupt ∪ missed) ∩ G₁.members 0 :=
    mem_inter.2 ⟨mem_union_left _ (mem_small_C.2 (by simp)), by rw [small_on_zero]; exact mem_univ _⟩
  rw [h] at this; exact notMem_empty _ this

def pwSt (G : Setup) : State G := ⟨[], [], [], [], [], 0, {}⟩
def pwHeld (G : Setup) : Hosts G := { pk := fun _ => [] }
def pwTold {G : Setup} (y : Account G) : LayerOutput G (End G) := ((far, some y, false), (false, .shareModQ 0 0), pwHeld G)

theorem pw_parts {G : Setup} (g : Oracles) (level : ℕ) (y : Account G) :
    fixed g (parts level (pwTold y) (pwSt G)) = PMF.pure [false, false, false, false, decide (BlameFails level y.1)] :=
  parts_eq g level _ _ (tale_elim g level _ _ rfl rfl) (far_wins g _ _ _ (by simp [pwSt])) (broken_nil g _ rfl)
    (decide_eq_false (by simp [SharesMisfiled, pwSt, pwHeld, pwTold])) (decide_eq_false (ungranted_nil _ _ rfl))
theorem pw_tale_alone {G : Setup} (g : Oracles) (level : ℕ) (y : Account G) (h : BlameFails level y.1) :
    AloneAt level g (pwTold y) (pwSt G) 4 := by
  refine alone_of g level _ _ 4 (by norm_num) ?_
  rw [pw_parts, decide_eq_true h]; rfl
theorem pw_tale_lost {G : Setup} (g : Oracles) (level : ℕ) (y : Account G) (h : ¬ BlameFails level y.1) :
    fixed g (lost level (pwTold y) (pwSt G)) = PMF.pure false := by
  rw [split, fixed_map, pw_parts, decide_eq_false h, PMF.pure_map]; rfl

theorem pw_misled {G : Setup} (y : RunSummary G) (i : ℕ) (h : ∀ j < 6, misled y j ↔ j = i) (level : ℕ) :
    BlameFails level y ↔ (1 ≤ level ∧ i < 5) ∨ (2 ≤ level ∧ i = 5) := by
  rw [misled_split G level y]
  have h5 := h 5 (by norm_num)
  constructor
  · rintro (⟨hl, j, hj, hm⟩ | ⟨hl, hm⟩)
    · exact Or.inl ⟨hl, (h j (by omega)).1 hm ▸ hj⟩
    · exact Or.inr ⟨hl, (h5.1 hm).symm⟩
  · rintro (⟨hl, hi⟩ | ⟨hl, rfl⟩)
    · exact Or.inl ⟨hl, i, hi, (h i (by omega)).2 rfl⟩
    · exact Or.inr ⟨hl, h5.2 rfl⟩
end MoulinHelped.OnBytes.Witness
