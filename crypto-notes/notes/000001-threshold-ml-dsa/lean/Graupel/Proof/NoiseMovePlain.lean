import Graupel.Proof.NoiseMoveBase
import Graupel.Proof.NoiseRuleSpec
open Graupel.Proof.Rows
noncomputable section
namespace Graupel.Proof.Noise.Moves
open Classical Finset Graupel.Proof.Rows

theorem seed_sound (seeded : Seeded) (b : Fin 48) : Sound (.seed b) := fun G h ws vs o B _ r => by
  obtain rfl : o = _ := r
  exact ⟨_, good ⟨rfl, rfl⟩ le_rfl (by simpa [primes_zero] using (B.turned b).1) (seeded _ h.rows b :), (B.turned b).2⟩
theorem extend_sound (x : ℕ) : Sound (.extend x) := fun G h ws vs o _ g r => by
  obtain ⟨s, top, e, c⟩ := r
  have g := g x (by simp [Step.inputs])
  have l : o.level = (ws x).level := by rw [e]
  have k := cong_left (Rows.tp ^ (ws x).e) (phase_cong h (ws x).sub c)
  refine ⟨_, ?_, rfl⟩
  rw [e]
  refine ⟨g.1, top, 0, cong_trans (l ▸ k) ?_, fun σ => by simp [s.2], (meets g :)⟩
  rw [phase_nsmul, mul_left_comm, mul_zero, add_zero]
  exact cong_append.2 ⟨cong_left _ (settled g s), cong_special _ _ _⟩
theorem raise_sound (scaled : Scaled) (x k : ℕ) : Sound (.raise x k) := fun G h ws vs o _ g r => by
  obtain ⟨s, rfl⟩ := r
  have g := g x (by simp [Step.inputs])
  refine ⟨_, good s g.1 ?_ ?_, rfl⟩
  · simpa only [pow_add, mul_comm (Rows.tp ^ (ws x).e), mul_assoc] using cong_left (Rows.tp ^ k) (settled g s)
  · exact meets_congr (scaled _ _ (fun σ => σ Rows.tp ^ k) _ _ (meets g)) fun σ => by simp
theorem widen_sound (x k : ℕ) : Sound (.widen x k) := fun G h ws vs o _ g r => by
  obtain ⟨s, e, c⟩ := r
  have g := g x (by simp [Step.inputs])
  have k := cong_left (Rows.tp ^ (ws x).e) (phase_cong h (ws x).sub c)
  rw [phase_smul, ← mul_assoc, ← pow_add, primes_zero] at k
  refine ⟨_, ?_, rfl⟩
  rw [e]
  exact good s g.1 (cong_trans k (settled g s)) (meets g :)
theorem fold_sound (folded : Folded) (x : ℕ) : Sound (.fold x) := fun G h ws vs o B g r => by
  obtain rfl : o = _ := r
  obtain ⟨l, s, K, c, k, m⟩ := g x (by simp [Step.inputs])
  exact ⟨_, ⟨l, s, K, c, k, folded _ _ _ _ B.inside m⟩, rfl⟩
theorem absorb_sound (absorbed : Absorbed) (x : ℕ) (a : Fin 8 → Fin 48 → RingSk) : Sound (.absorb x a) := fun G h ws vs o B g r => by
  obtain ⟨e, rfl⟩ := r
  obtain ⟨l, s, K, c, k, m⟩ := g x (by simp [Step.inputs])
  exact ⟨_, ⟨l, s, K, c, k, absorbed _ _ _ _ _ _ B.far e m⟩, rfl⟩
theorem cover_sound (covered : Covered) (x : ℕ) : Sound (.cover x) := fun G h ws vs o _ g r => by
  obtain ⟨e, big, key⟩ := r
  obtain ⟨l, s, K, c, k, m⟩ := g x (by simp [Step.inputs])
  refine ⟨_, ?_, rfl⟩
  rw [e]
  exact ⟨l, s, K, c, fun σ => (k σ).trans (key σ), covered _ _ _ _ _ big m⟩

theorem sum_sound (known : Known) (added : Added) (scaled : Scaled) (t : List (ℕ × RingSk)) (k0 : RingSk) : Sound (.sum t k0) :=
    fun G h ws vs o _ g r => by
  obtain ⟨l, s, fit, ⟨y, hy, c⟩, claim, key⟩ := r
  have all : ∃ K, Cong (primes o.level o.special) (Rows.tp ^ o.e * h.phase o.sub (t.map fun j => j.2 • (ws j.1).c).sum)
      ((specials o.special).prod * (t.map fun j => j.2 * vs j.1).sum + Rows.tp ^ o.e * K) ∧
      (∀ σ : Emb, ‖σ K‖ ≤ (t.map fun j => ‖σ j.2‖ * (ws j.1).key σ).sum) ∧
      Meets h.S h.rows (t.foldr (fun j k => ((ws j.1).claim.scale fun σ => σ j.2).add k) (.known (fun σ => σ k0) 0))
        fun σ => σ ((t.map fun j => j.2 * vs j.1).sum + k0) := by
    clear c claim key
    induction t with
    | nil => exact ⟨0, cong_of_eq (by simp [phase_zero]), by simp, known _ _ _ _ _ (by simp)⟩
    | cons j t ih =>
      obtain ⟨K, c, k, m⟩ := ih (fun i hi => g i (List.mem_cons_of_mem _ hi)) fun i hi => fit i (List.mem_cons_of_mem _ hi)
      obtain ⟨-, -, K', c', k', m'⟩ := g j.1 (by simp [Step.inputs])
      obtain ⟨low, e1, e2, e3⟩ := fit j (by simp)
      rw [e1, e2, e3] at c'
      refine ⟨j.2 * K' + K, ?_, fun σ => ?_, ?_⟩
      · have := cong_add (cong_left j.2 (cong_mono c' fun p => primes_mono low le_rfl)) c
        simp only [List.map_cons, List.sum_cons, phase_add, phase_smul]
        convert this using 1 <;> ring
      · simp only [List.map_cons, List.sum_cons, map_add, map_mul]
        exact (norm_add_le ..).trans (add_le_add (by rw [norm_mul]; gcongr; exact k' σ) (k σ))
      · exact meets_congr (added _ _ _ _ _ _ (scaled _ _ (fun σ => σ j.2) _ _ m') m) fun σ => by
          simp only [List.map_cons, List.sum_cons, map_add, map_mul, add_assoc, Pi.add_apply, Pi.mul_apply]
  obtain ⟨K, c', k, m⟩ := all
  refine ⟨_, ⟨l, s, K, cong_trans (cong_left _ (phase_cong h o.sub c)) ?_, fun σ => key ▸ k σ, claim ▸ m⟩, rfl⟩
  rw [phase_add, phase_left, mul_add]
  exact cong_trans (cong_add c' hy) (cong_of_eq (by ring))
end Graupel.Proof.Noise.Moves
