import Rime.Mldsa87.Proof.Commitments.Plan
import Rime.Mldsa87.Proof.Commitments.StepBase
open Rime.Lemmas.Tokens
noncomputable section
namespace Rime.Lemmas.OneRound.Tok
open Classical Function
open scoped ENNReal NNReal
open Rime.Lemmas.Binding
open Rime.Lemmas.GadgetBinding (piPMF prodPMF piPMF_apply prodPMF_apply)
variable {𝒜 Rm X Gf U Y Cn Dm Dt Hn M : Type} {n : ℕ} [Fintype M] [AddCommGroup Rm] [AddCommGroup Dm] [Fintype Y]
namespace Hop
variable [Fintype U] [Nonempty U] [Nonempty Y] [Fintype Cn] [Nonempty Cn] [Fintype Dm] [Inhabited X] [Inhabited Gf]
  (H : Hop 𝒜 Rm X Gf U Y Cn Dm Dt Hn M n)

theorem cells_le {b : ℝ≥0} (hb : H.Smooth b) {A : 𝒜} (hA : H.Good A) (R : Rm) (d : Dt) :
    (H.S A).P.map (H.S A).rd0 d ≤ b * (H.S A).mu d := by
  obtain ⟨u⟩ := ‹Nonempty U›
  rw [← Ex_single, Ex_map, Scheme.P, Ex_prod, Ex_comm]
  refine Ex_le_const _ fun g => ?_
  have h := (hb A hA ((H.S A).hint R u g) ((H.S A).D false R) u d).1
  rw [← Ex_single, Ex_map] at h
  simpa only [(H.S A).rdB_real] using h
theorem aborting_le {b : ℝ≥0} (hb : H.Smooth b) {A : 𝒜} (hA : H.Good A) (R : Rm) (t : Tape M U Y X Hn Dm Dt) :
    ((H.S A).P.bind fun w => tape ((H.S A).D false R) ((H.S A).rd0 w) blank) t ≤ b * H.mute A ((H.S A).D false R) t := by
  have h := bind_le_left (H.cells_le hb hA R) (fun d => tape (M := M) ((H.S A).D false R) d (blank (X := X) (Hn := Hn) (U := U) (Y := Y))) t
  rwa [PMF.bind_map] at h

theorem drop : H.Drop := by
  intro F b hb1 hb A hA
  have b1 : (1 : ℝ≥0∞) ≤ b := by exact_mod_cast hb1
  have key : ∀ (θ : Fin n) t, ((H.S A).PR.bind (H.realWith A (1 - (1 - H.η₁) * (1 - H.η₂)))) t ≤ b * H.first A 0 θ t := by
    intro θ t
    have e : H.first A 0 θ = (H.S A).PR.bind fun R => mix H.η₁ (H.mute A ((H.S A).D false R)) (H.realWith A H.η₂ R) := by
      rw [bind_mix]; simp only [first, Nat.not_lt_zero, if_false]; rfl
    rw [e]
    refine bind_le_right (fun R t => ?_) t
    have e2 : H.realWith A (1 - (1 - H.η₁) * (1 - H.η₂)) R = mix H.η₁
        ((H.S A).P.bind fun w => tape ((H.S A).D false R) ((H.S A).rd0 w) blank) (H.realWith A H.η₂ R) := by
      simp only [realWith, mix_split F.η₁_pos.le F.η₁_le F.η₂_nonneg F.η₂_le]
      rw [bind_mix]
    rw [e2, mix_apply F.η₁_pos.le F.η₁_le, mix_apply F.η₁_pos.le F.η₁_le, mul_add, mul_left_comm, mul_left_comm (b : ℝ≥0∞)]
    gcongr
    · exact H.aborting_le hb hA R t
    · exact le_mul_of_one_le_left' b1
  simpa using W_le (V := H.V A) (c := fun _ => (b : ℝ≥0∞)) key

theorem first_succ (A : 𝒜) (k : Fin n) :
    H.first A (k + 1) = update (H.first A k) k (mix H.η₁ (H.typeU A) (H.plain A false)) := by
  funext θ
  by_cases e : θ = k
  · subst e; simp [first]
  · have hne : θ.val ≠ k.val := fun h => e (Fin.ext h)
    have hiff : (θ.val < k + 1) ↔ (θ.val < k) := by omega
    rw [update_of_ne e]; simp only [first, hiff]
theorem first_self (A : 𝒜) (k : Fin n) : H.first A k = update (H.first A k) k
    (mix H.η₁ ((H.S A).PR.bind fun R => H.mute A ((H.S A).D false R)) (H.plain A false)) := by
  conv_lhs => rw [← update_eq_self k (H.first A k)]
  simp [first]

theorem cols : H.Cols := by
  intro F
  have one : ∀ A μ, W (H.V A) μ ≤ 1 := fun A μ => W_le_one (F.sound A).mass μ
  have top : ∀ A, H.first A n = H.typed A fun _ => false := fun A => by
    funext θ; simp [first, typed, θ.2]
  have h := sum_steps (fun k => (Ex H.ν fun A => W (H.V A) (H.first A k)).toReal)
    (fun k : Fin n => -(H.η₁ * H.gap (fun A => (H.S A).PR) fun A => H.testU A k)) fun k => by
      have ea : ∀ A, W (H.V A) (H.first A k) =
          ENNReal.ofReal H.η₁ * (Ex (H.S A).PR fun R => H.testU A k ((H.S A).D false R)) +
          ENNReal.ofReal (1 - H.η₁) * W (H.V A) (update (H.first A k) k (H.plain A false)) := fun A => by
        conv_lhs => rw [H.first_self A k]
        rw [W_update_mix _ _ _ F.η₁_pos.le F.η₁_le, W_update_bind]; rfl
      have eb : ∀ A, W (H.V A) (H.first A (k + 1)) = ENNReal.ofReal H.η₁ * Ex (unif Dm) (H.testU A k) +
          ENNReal.ofReal (1 - H.η₁) * W (H.V A) (update (H.first A k) k (H.plain A false)) := fun A => by
        rw [H.first_succ A k, W_update_mix _ _ _ F.η₁_pos.le F.η₁_le, typeU, W_update_bind]; rfl
      have t1 : ∀ A D, H.testU A k D ≤ 1 := fun A D => one A _
      simp only [ea, eb, Ex_add, Ex_mul_left, gap]
      rw [toReal_mix F.η₁_pos.le F.η₁_le (Ex_ne_top _ fun A => Ex_le_const _ fun D => t1 A _)
          (Ex_ne_top _ fun A => one A _),
        toReal_mix F.η₁_pos.le F.η₁_le (Ex_ne_top _ fun A => Ex_le_const _ fun D => t1 A _)
          (Ex_ne_top _ fun A => one A _)]
      ring
  simp only [top, Finset.sum_neg_distrib, ← Finset.mul_sum] at h
  linarith
end Hop
end Rime.Lemmas.OneRound.Tok
