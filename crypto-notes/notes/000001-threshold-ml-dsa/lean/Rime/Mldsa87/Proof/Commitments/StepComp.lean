import Rime.Mldsa87.Proof.Commitments.Plan
import Rime.Mldsa87.Proof.Commitments.StepBase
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

theorem others_succ (A : 𝒜) (κ : Fin n → Bool) (Ds : Dm) (k : Fin n) : H.others A κ Ds (k + 1) =
    update (H.others A κ Ds k) k (mix H.η₁ ((H.PP A).bind fun R' => H.mute A (Ds + (H.S A).D false R')) (H.plain A (κ k))) := by
  funext θ
  by_cases e : θ = k
  · subst e; simp [others]
  · have hne : θ.val ≠ k.val := fun h => e (Fin.ext h)
    have hiff : (θ.val < k + 1) ↔ (θ.val < k) := by omega
    rw [update_of_ne e]; simp only [others, hiff]
theorem others_self (A : 𝒜) (κ : Fin n → Bool) (Ds : Dm) (k : Fin n) : H.others A κ Ds k =
    update (H.others A κ Ds k) k (mix H.η₁ ((unif Dm).bind fun D => H.mute A (Ds + D)) (H.plain A (κ k))) := by
  have e : ((unif Dm).bind fun D => H.mute A (Ds + D)) = H.typeU A := Tokens.pmf_ext fun f => by
    rw [typeU, Ex_bind, Ex_bind]; exact Ex_unif_add Ds fun D => Ex (H.mute A D) f
  conv_lhs => rw [← update_eq_self k (H.others A κ Ds k)]
  simp [others, e]
theorem W_two_mix {α : Type} (V : Table n M U Y X Hn Dm Dt) (μ : Fin n → PMF (Tape M U Y X Hn Dm Dt)) (θ k : Fin n)
    {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) (p : PMF α) (g : α → PMF (Tape M U Y X Hn Dm Dt)) (q L : PMF (Tape M U Y X Hn Dm Dt)) :
    W V (update (update μ k (mix r (p.bind g) q)) θ L) =
      ENNReal.ofReal r * (Ex p fun a => W V (update (update μ k (g a)) θ L)) +
        ENNReal.ofReal (1 - r) * W V (update (update μ k q) θ L) := by
  by_cases e : k = θ
  · subst e
    simp only [update_idem, Ex_const]
    rw [← add_mul, ← ENNReal.ofReal_add h0 (by linarith)]; simp
  · simp only [update_comm e]
    rw [W_update_mix _ _ _ h0 h1, W_update_bind]

theorem comp_eq : H.Comp := by
  intro F b θ κ
  have one : ∀ A μ, W (upon (H.V A) θ true) μ ≤ 1 := fun A μ => W_le_one (upon_mass (F.sound A).mass θ true) μ
  rw [Finset.mul_sum]
  refine sum_steps (fun k => (Ex H.ν fun A => H.comp A (H.kind A b) b θ κ k).toReal) _ fun k => ?_
  let rest : 𝒜 → ℝ≥0∞ := fun A => Ex (H.PS A) fun R => Ex (H.PP A) fun R' => W (upon (H.V A) θ true)
    (update (update (H.others A κ ((H.S A).D b R) k) k (H.plain A (κ k))) θ (H.kind A b (R + R')))
  have ea : ∀ A, H.comp A (H.kind A b) b θ κ k =
      ENNReal.ofReal H.η₁ * Ex (unif Dm) (H.testS A b θ k κ) + ENNReal.ofReal (1 - H.η₁) * rest A := fun A => by
    unfold comp
    conv_lhs => enter [2, R, 2, R']; rw [H.others_self A κ _ k, W_two_mix _ _ _ _ F.η₁_pos.le F.η₁_le]
    simp only [Ex_add, Ex_mul_left]
    congr 2
    unfold testS
    rw [Ex_comm (unif Dm)]
    exact congrArg _ (funext fun R => Ex_comm _ _ _)
  have eb : ∀ A, H.comp A (H.kind A b) b θ κ (k + 1) =
      ENNReal.ofReal H.η₁ * (Ex (H.PP A) fun R => H.testS A b θ k κ ((H.S A).D false R)) +
        ENNReal.ofReal (1 - H.η₁) * rest A := fun A => by
    unfold comp
    conv_lhs => enter [2, R, 2, R']; rw [H.others_succ A κ _ k, W_two_mix _ _ _ _ F.η₁_pos.le F.η₁_le]
    simp only [Ex_add, Ex_mul_left]
    congr 2
    unfold testS
    rw [Ex_comm (H.PP A) (H.PS A)]
    exact congrArg _ (funext fun R => Ex_comm _ _ _)
  have t1 : ∀ A D, H.testS A b θ k κ D ≤ 1 := fun A D => Ex_le_const _ fun R => Ex_le_const _ fun R' => one A _
  have r1 : ∀ A, rest A ≤ 1 := fun A => Ex_le_const _ fun R => Ex_le_const _ fun R' => one A _
  simp only [ea, eb, Ex_add, Ex_mul_left, gap]
  rw [toReal_mix F.η₁_pos.le F.η₁_le (Ex_ne_top _ fun A => Ex_le_const _ fun D => t1 A _) (Ex_ne_top _ r1),
    toReal_mix F.η₁_pos.le F.η₁_le (Ex_ne_top _ fun A => Ex_le_const _ fun D => t1 A _) (Ex_ne_top _ r1)]
  ring
end Hop
end Rime.Lemmas.OneRound.Tok
