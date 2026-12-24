import MoulinCores.Proof.Follow.Whole
import MoulinCores.Witness.Rate
import MoulinCores.Witness.SampledRows

/-! # The rate beside corrupt signers, at two rows with their chains -/
noncomputable section
namespace MoulinCores.Witness
open Common Common.KeyOnly Finset Function Classical

/-- The corrupt signers may hold any points. One honest signer then makes the sums right. -/
theorem points_beside {p : Profile} (ok : p.Ok) (c : p.Crew) {C : Finset p.Party} (hC : #C ≤ p.f) (b : p.Party → Vec 5 Short) :
    ∃ s : Split p, (∀ j ∈ C, s.unit j = 0 ∧ s.base j = b j) ∧ ∑ j ∈ p.signers c, s.unit j = 1 ∧ ∑ j ∈ p.signers c, s.base j = 0 := by
  obtain ⟨j, hj⟩ : (p.signers c \ C).Nonempty :=
    sdiff_nonempty_of_card_lt_card (by have := ok.sizes.1; have := ok.sizes.2.2 c; omega)
  obtain ⟨h1, h2⟩ := mem_sdiff.1 hj
  refine ⟨⟨fun l => if l = j then 1 else 0, update b j (-∑ l ∈ (p.signers c).erase j, b l)⟩, fun l hl => ?_, by simp [h1], ?_⟩
  · have : l ≠ j := fun e => h2 (e ▸ hl)
    simp [this]
  · simp only [sum_update_of_mem h1, sdiff_singleton_eq_erase, neg_add_cancel]

theorem full_set {p : Profile} (ok : p.Ok) (c : p.Crew) : ∃ C ⊆ p.signers c, #C = p.f :=
  exists_subset_card_eq (by have := ok.sizes.1; rw [ok.sizes.2.2]; omega)

/-- **On both rows the signers sign beside `f` corrupt ones that follow the steps, with noise from the chains.** Sets of `f` signers exist, and for all
points of the corrupt signers there is a sharing that meets the premises. One run then signs with chance at least 0.083 at 17 of 25, and 0.052
at 13 of 25. -/
theorem signs_beside_rows : ∀ x ∈ [(inRuns, Chains.mk (10, 131015505) (2, 30), 0.083), (alone, ⟨(11, 183952503), (3, 81)⟩, (0.052 : ℝ))],
    let p : Profile := { x.1 with dev := x.2.1.dev }
    ∀ c : p.Crew, (∃ C ⊆ p.signers c, #C = p.f) ∧ ∀ C : Finset p.Party, #C ≤ p.f →
      (∀ b : p.Party → Vec 5 Short, ∃ s : Split p, (∀ j ∈ C, s.unit j = 0 ∧ s.base j = b j) ∧ ∑ j ∈ p.signers c, s.unit j = 1 ∧ ∑ j ∈ p.signers c, s.base j = 0) ∧
      ∀ (N : Counts) (v : Choices p) (msg : Public → Bytes), 1 ≤ N.tries → 1 ≤ N.tests → (∀ j ∈ C, v.points.unit j = 0) →
        ∑ j ∈ p.signers v.crew, v.points.unit j = 1 → ∑ j ∈ p.signers v.crew, v.points.base j = 0 →
        x.2.2 ≤ Pr (signsWith x.2.1.draw C N v msg) := by
  have prod : 0.6 * 0.87 ≤ keyShare * challengeShare := mul_le_mul shares.1 shares.2 (by norm_num) (by linarith [shares.1])
  have small : bits 20 ≤ 1e-6 := by rw [Join.bits_ofNat]; norm_num
  intro x hx p c
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · have m := chains_met (inRuns, ⟨(10, 131015505), (2, 30)⟩) (by simp)
    refine ⟨full_set m.2 c, fun C hC =>
      ⟨points_beside m.2 c hC, fun N v msg h1 h2 h0 hu hb => ?_⟩⟩
    have := (rateBeside p C N v msg _ m.2 (chains_priced (inRuns, ⟨(10, 131015505), (2, 30)⟩) (by simp)) hC h1 h2 h0 hu hb
      (.inr ⟨_, m.1, rfl, rfl⟩)).1 ⟨rfl, rfl, rfl⟩
    show (0.083 : ℝ) ≤ _; nlinarith
  · have m := chains_met (alone, ⟨(11, 183952503), (3, 81)⟩) (by simp)
    refine ⟨full_set m.2 c, fun C hC =>
      ⟨points_beside m.2 c hC, fun N v msg h1 h2 h0 hu hb => ?_⟩⟩
    have := (rateBeside p C N v msg _ m.2 (chains_priced (alone, ⟨(11, 183952503), (3, 81)⟩) (by simp)) hC h1 h2 h0 hu hb
      (.inr ⟨_, m.1, rfl, rfl⟩)).2 ⟨rfl, rfl, rfl⟩
    show (0.052 : ℝ) ≤ _; nlinarith

end MoulinCores.Witness
