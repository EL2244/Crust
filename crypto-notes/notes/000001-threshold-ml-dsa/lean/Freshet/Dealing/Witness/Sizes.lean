import Freshet.Dealing.Witness.Committee
import Freshet.Dealing.Witness.Design
/-! # The printed sizes (proof of `Sizes`) -/
set_option exponentiation.threshold 1100
noncomputable section
namespace Freshet.Dealing.Witness
open Common ShortLived Classical Finset Function

/-- The weights of the two tests, as a pair. -/
def weightsEquiv (G : Setting) : Weights G ≃
    (Fin G.reps → (Fin G.chunks → Fq) × (Fin 128 → Fq)) ×
      (Fin G.repsE → (Lot G → Fq) × (Fin (G.views.Gp * 256) → Fq)) :=
  ⟨fun w => (w.f, w.e), fun p => ⟨p.1, p.2⟩, fun _ => rfl, fun _ => rfl⟩
/-- One answer of `weights` holds this many values modulo `q`. -/
theorem card_weights (G : Setting) : Nat.card (Weights G) =
    Common.q ^ (G.reps * (G.chunks + 128) + G.repsE * (G.Λ + (5 + G.ν - 1) / G.ν * 256)) := by
  have hq : Nat.card Fq = Common.q := Nat.card_zmod _
  rw [Nat.card_congr (weightsEquiv G)]
  simp only [Nat.card_prod, Nat.card_fun, hq, Nat.card_fin, ← pow_add, ← pow_mul]
  rw [mul_comm _ G.reps, mul_comm _ G.repsE]
  rfl
/-- One answer of `draw` holds this many bytes for the sampler. -/
theorem card_blocks : Nat.card RangeKeys.Sampler.Blocks = 256 ^ 200704 := by
  have h : ∀ b : ℕ, Nat.card (Fin b) = b → Nat.card ((Fin (5 * 256) → Fin 5 → Fin 16 → Fin b) × (Fin (6 * 256) → Fin 4 → Fin 16 → Fin b)) =
      b ^ (16 * 5 * (5 * 256) + 16 * 4 * (6 * 256)) := fun b _ => by
    simp only [Nat.card_prod, Nat.card_fun, Nat.card_fin, ← pow_add, ← pow_mul]
  exact (h 256 (Nat.card_fin _)).trans (congrArg (256 ^ ·) (by norm_num))

theorem sizes' : Sizes := by
  refine ⟨fun U pre first => ?_, by norm_num, by norm_num, by norm_num, by norm_num⟩
  have l1 : (design U 1 pre first).Λ = 433 := rfl
  have l16 : (design U 16 pre first).Λ = 6203 := rfl
  have v1 : (design U 1 pre first).V = 1024 := (show _ = 1 * 1024 from rfl).trans (by norm_num)
  have v16 : (design U 16 pre first).V = 16384 := (show _ = 16 * 1024 from rfl).trans (by norm_num)
  have hN : ∀ K, (design U K pre first).N = 25 := fun _ => rfl
  have hK : ∀ K, (design U K pre first).K = K := fun _ => rfl
  have hr : ∀ K, (design U K pre first).reps = 16 := fun _ => rfl
  have he : ∀ K, (design U K pre first).repsE = 10 := fun _ => rfl
  have hν : ∀ K, (design U K pre first).ν = 5 := fun _ => rfl
  have c1 : (design U 1 pre first).chunks = 348 := by show chunksOf 433 16 1024 = _; norm_num [chunksOf]
  have c16 : (design U 16 pre first).chunks = 5466 := by show chunksOf 6203 256 16384 = _; norm_num [chunksOf]
  refine ⟨l1, l16, ?_, ?_, ?_, ?_, ?_, ?_, card_blocks⟩
  · unfold Setting.perMove; rw [l1, v1, design_D, hN, hK]
  · unfold Setting.perMove; rw [l16, v16, design_D, hN, hK]
  · unfold Setting.perAsk; rw [l1, hN]
  · unfold Setting.perAsk; rw [l16, hN]
  · rw [card_weights, l1, c1, hr, he, hν]
  · rw [card_weights, l16, c16, hr, he, hν]

end Freshet.Dealing.Witness
