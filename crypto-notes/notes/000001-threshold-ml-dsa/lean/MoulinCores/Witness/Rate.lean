import MoulinCores.Proof.Rate
import MoulinCores.Witness.Keys

/-! # The rate at the two rows, as plain numbers -/
noncomputable section
namespace MoulinCores.Witness
open Common Common.KeyOnly Finset Classical

theorem shares : 0.6 ≤ keyShare ∧ 0.87 ≤ challengeShare := by
  refine ⟨(ENNReal.ofReal_le_iff_le_toReal ?_).1 keysPass, (ENNReal.ofReal_le_iff_le_toReal ?_).1 (challengesPass.trans ?_)⟩
  · rw [← mean_ind]; exact mean_ind_ne_top _ _
  · rw [← mean_ind]; exact mean_ind_ne_top _ _
  · rw [← mean_ind, ← mean_ind, ballLaw, Common.mean_map']
    exact mean_ind_mono _ fun _ _ h => h.2

/-- **The honest run signs at both rows.** For each crew there are points that meet the premises of `Rate`. With all such points, one run
from key generation on signs with chance at least 0.083 at 17 of 25, and 0.052 at 13 of 25. No share is left as a premise. -/
theorem rateAtRows : ∀ x ∈ [(inRuns, 0.083), (alone, (0.052 : ℝ))], (∀ c : x.1.Crew, ∃ s : Split x.1,
      ∑ j ∈ x.1.signers c, s.unit j = 1 ∧ ∑ j ∈ x.1.signers c, s.base j = 0) ∧
    ∀ (N : Counts) (v : Choices x.1) (msg : Public → Bytes), 1 ≤ N.tries → 1 ≤ N.tests → ∑ j ∈ x.1.signers v.crew, v.points.unit j = 1 →
      ∑ j ∈ x.1.signers v.crew, v.points.base j = 0 → x.2 ≤ Pr (signs N v msg) := by
  have pts {p : Profile} (ok : p.Ok) (c : p.Crew) : ∃ s : Split p, ∑ j ∈ p.signers c, s.unit j = 1 ∧ ∑ j ∈ p.signers c, s.base j = 0 :=
    let ⟨s, hs⟩ := points_exist ok c; ⟨⟨s.unit, 0⟩, hs, by simp⟩
  have prod : 0.6 * 0.87 ≤ keyShare * challengeShare := mul_le_mul shares.1 shares.2 (by norm_num) (by linarith [shares.1])
  have small : bits 20 ≤ 1e-6 := by rw [Join.bits_ofNat]; norm_num
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · refine ⟨pts inRuns_ok, fun N v msg h1 h2 hu hb => ?_⟩
    have := (rate inRuns N v msg inRuns_ok ⟨rfl, rfl, Rate.least_priced rfl, fun _ => le_rfl⟩ h1 h2 hu hb).1 ⟨rfl, rfl, rfl⟩
    show (0.083 : ℝ) ≤ _; nlinarith
  · refine ⟨pts alone_ok, fun N v msg h1 h2 hu hb => ?_⟩
    have := (rate alone N v msg alone_ok ⟨rfl, rfl, Rate.least_priced rfl, fun _ => le_rfl⟩ h1 h2 hu hb).2 ⟨rfl, rfl, rfl⟩
    show (0.052 : ℝ) ≤ _; nlinarith

end MoulinCores.Witness
