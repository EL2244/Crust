import MoulinMajority.Witness.Bytes.PartTaleBase
noncomputable section
namespace MoulinMajority.OnBytes.Witness
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority MoulinMajority.Approvals
open Moulin.Proof.Box (Ora X)
open MoulinMajority.Witness (small small_ok mem_small_C small_on_zero)
open MoulinMajority.ByteBlame (Account)

def pwT0 : RunSummary G₁ := (key₁, { blamed := [j₁] }, [], ∅)
def pwT1 : RunSummary G₁ := (key₁, { disputes := [∅] }, [], ∅)
def pwT2 : RunSummary G₁ := (key₁, {}, [([], { blamed := [j₁] })], ∅)
def pwC₄ : Party pwG₄ := ⟨0, by simp [pwG₄]⟩
def pwT3 : RunSummary pwG₄ := (key₁, {}, List.replicate 4 ([pwC₄], { blamed := [pwC₄] }), ∅)
def pwT4 : RunSummary pwG₄ := (key₁, { stuck := true }, [], ∅)
def pwT5 : RunSummary G₁ := (key₁, {}, [([], {})], ∅)

theorem pw_K₁' : ¬ #(G₁.corrupt ∩ G₁.members 0) ≤ #(G₁.members 0) - G₁.threshold 0 := by simpa using pw_K₁ ∅
theorem pw_C₄ : pwC₄ ∈ pwG₄.corrupt := mem_filter.2 ⟨mem_univ _, by simp [pwC₄]⟩
theorem pw_K₄ : #(pwG₄.corrupt ∩ pwG₄.members 0) = 1 := by rw [pw_on₄, inter_univ]; decide
theorem pw_e₄ : #(pwG₄.members 0) - pwG₄.threshold 0 = 1 := by rw [pw_on₄, Finset.card_univ, Fintype.card_fin]; rfl
theorem pw_f₄ : pwG₄.f 0 = 1 := rfl
theorem pw_on₄_ne : (pwG₄.members 0).Nonempty := by rw [pw_on₄]; exact ⟨pwC₄, mem_univ _⟩

theorem pw_m0 : ∀ j < 6, misled pwT0 j ↔ j = 0 := by
  intro j hj; interval_cases j <;> simp [misled, pwT0, key₁, j₁_honest, pw_K₁']
theorem pw_m1 : ∀ j < 6, misled pwT1 j ↔ j = 1 := by
  intro j hj; interval_cases j <;> simp [misled, pwT1, key₁, pw_K₁']
theorem pw_m2 : ∀ j < 6, misled pwT2 j ↔ j = 2 := by
  intro j hj; interval_cases j <;> simp [misled, pwT2, key₁, pw_K₁', Finding.Sound, Finding.Nonempty]
theorem pw_m3 : ∀ j < 6, misled pwT3 j ↔ j = 3 := by
  intro j hj; interval_cases j <;> simp [misled, pwT3, key₁, Finding.Sound, Finding.Nonempty, pw_empty, pw_C₄, pw_K₄, pw_e₄, pw_f₄,
    pw_on₄_ne]
  decide
theorem pw_m4 : ∀ j < 6, misled pwT4 j ↔ j = 4 := by
  intro j hj; interval_cases j <;> simp [misled, pwT4, key₁, pw_stuck, pw_K₄, pw_e₄, pw_on₄_ne]
  exact ⟨textSearch⟩
theorem pw_m5 : ∀ j < 6, misled pwT5 j ↔ j = 5 := by
  intro j hj; interval_cases j <;> simp [misled, pwT5, key₁, pw_K₁', Finding.Sound, Finding.Nonempty]

theorem pw_tale {G : Setup} (hG : G.Ok) (T : RunSummary G) (i : ℕ) (hi : i < 6) (h : ∀ j < 6, misled T j ↔ j = i) :
    ∃ (G : Setup) (g : Oracles) (o : LayerOutput G (End G)) (s : State G) (y : Account G), G.Ok ∧
      o.1.2.1 = some y ∧ (∀ j < 6, misled y.1 j ↔ j = i) ∧ AloneAt (if i = 5 then 2 else 1) g o s 4 ∧
      (i = 5 → fixed g (lost 1 o s) = PMF.pure false) := by
  refine ⟨G, tab₀, pwTold (T, []), pwSt G, (T, []), hG, rfl, h, pw_tale_alone _ _ _ ?_, fun h5 => pw_tale_lost _ _ _ ?_⟩
  · rw [pw_misled T i h]
    by_cases h5 : i = 5
    · simp [h5]
    · simp only [h5, if_false]; omega
  · rw [pw_misled T i h]; omega

theorem tales : Tales := by
  intro i hi
  interval_cases i
  · exact pw_tale ok₁ pwT0 0 (by norm_num) pw_m0
  · exact pw_tale ok₁ pwT1 1 (by norm_num) pw_m1
  · exact pw_tale ok₁ pwT2 2 (by norm_num) pw_m2
  · exact pw_tale pw_ok₄ pwT3 3 (by norm_num) pw_m3
  · exact pw_tale pw_ok₄ pwT4 4 (by norm_num) pw_m4
  · exact pw_tale ok₁ pwT5 5 (by norm_num) pw_m5
end MoulinMajority.OnBytes.Witness
