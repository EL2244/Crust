import Glaze.Finer.Game.Proof.Generated.WireSealsPlan
-- A copy of `Glaze.Game.Proof.Generated.WireSealsTop` for cells of 11 bits and more signers.
/-! # The hops add up -/
noncomputable section
namespace Glaze.Game.Generated.Seal
open Common hiding Vec
open Common.Threshold Function Classical JointTest
open scoped ENNReal
variable {Γ : Setting} {π : Suite Γ.ρ} {R₀ : ℕ} {C : Finset (Party Γ.ρ)} {test : Pair → Prop} {n : Numbers} {Qr R : ℕ} {A : Adversary (scheme₆ π test) (Claimed π)}

theorem chance_le_one (k j f) : chance R₀ C n Qr R A k j f ≤ 1 := mean_le_one _ fun _ => mean_le_one _ fun _ => mean_ind_le_one _ _
theorem chance_split (k j) : chance R₀ C n Qr R A k j (fun won clash _ => won ∨ clash) ≤
    chance R₀ C n Qr R A k j (fun won clash _ => won ∧ ¬ clash) + chance R₀ C n Qr R A k j fun _ clash _ => clash := by
  simp only [chance, value, run, mean_lawWith_seq, mean_lawWith_pure, ← mean_add]
  refine mean_mono _ fun _ _ => mean_mono _ fun _ _ => mean_mono _ fun r _ => mean_mono _ fun _ _ => ?_
  by_cases c : r.1.2.clash
  · rw [ind_pos c]; exact (ind_le_one _).trans le_add_self
  · simp [c]
theorem chance_hop {j loss Q} (h : Hop j loss) (paid : ∀ z : Stock π R₀, Hybrid.Paid cost (run C n Qr R A 1 z clean) Q) :
    chance R₀ C n Qr R A 1 j clean ≤ chance R₀ C n Qr R A 1 (j + 1) clean + (loss Γ.ρ.N R₀ * Q : ℕ) / 2 ^ 256 := by
  rw [chance, chance, ← mean_add_const]; exact mean_mono _ fun z _ => h Γ π R₀ C z _ Q (paid z)

theorem seals_of (h₁ : Unfolds) (h₂ : Follows) (h₃ : Watches) (h₄ : Guards) (h₅ : Logs) (h₆ : Costs) (h₇ : Hides) (h₈ : Parts) (h₉ : Shows)
    (h₁₀ : Channels) (h₁₁ : Folds) : Seals := fun Γ π test C n Qr R R₀ A row calls => by
  obtain ⟨paid, counted⟩ := h₆ Γ π test C n Qr R R₀ A row calls
  refine ⟨(h₁ Γ π test C n Qr R R₀ A row calls).trans ?_, counted⟩
  set Q := reads n Γ.ρ.N with hQ
  have N : 2 ≤ Γ.ρ.N := by revert row; generalize Γ.ρ = ρ; revert ρ; simp [rows]
  have chain : realChance R₀ C test n Qr R A ≤ chance R₀ C n Qr R A 2 4 (fun won clash _ => won ∧ ¬ clash) + (4 * Γ.ρ.N ^ 2 * R₀ * Q : ℕ) / 2 ^ 256 := by
    have a := (h₂ Γ π test C n Qr R R₀ A row calls).trans (chance_split 0 0)
    have b := ((h₄ Γ π test C n Qr R R₀ A row calls).trans (h₅ Γ π test C n Qr R R₀ A row calls)).trans (chance_hop h₇ paid)
    have c := (chance_hop h₉ paid).trans (add_le_add_left (h₁₀ Γ π test C n Qr R R₀ A row calls) _)
    refine a.trans ((add_le_add (b.trans (add_le_add_left ((chance_hop h₈ paid).trans (add_le_add_left c _)) _)) (h₃ Γ π test C n Qr R R₀ A row calls)).trans ?_)
    simp only [add_assoc, ← ENNReal.add_div, ← Nat.cast_add]
    gcongr
    have : 2 + 2 * Γ.ρ.N ≤ 2 * Γ.ρ.N ^ 2 := by nlinarith
    nlinarith [Nat.mul_le_mul_right (R₀ * Q) this]
  refine (toReal_le_add (ne_top_of_le_ne_top ENNReal.one_ne_top (chance_le_one ..)) (ENNReal.div_ne_top (ENNReal.natCast_ne_top _) (by simp)) chain).trans
    (add_le_add (h₁₁ Γ π test C n Qr R R₀ A row calls) ?_)
  rw [ENNReal.toReal_div, ENNReal.toReal_natCast, hQ, reads, wireLoss]
  refine le_add_of_le_of_nonneg (le_of_eq ?_) (by positivity)
  push_cast; simp

end Glaze.Game.Generated.Seal
