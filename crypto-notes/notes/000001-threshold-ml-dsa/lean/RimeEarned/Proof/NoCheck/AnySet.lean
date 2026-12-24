import RimeEarned.Proof.NoCheck.Levels
import RimeCapped.Proof.Any.Top.Join
/-! # Any signer set with no key check -/
noncomputable section
namespace RimeEarned
open Classical Finset Real Common RimeCapped Row
namespace Bare
variable {G : Sharing} {κ : Choice} {k ℓ : ℕ}

theorem fit_any (U : Unchecked G.ρ) (F : Any.Fit (AnySet.above G G.ρ.Z) κ ℓ) (hp : ∀ z, κ.p z = rate G.ρ (130 + ℓ) z) :
    Any.Fit (AnySet.above G (cut G.ρ (130 + ℓ))) (later κ (cut G.ρ (130 + ℓ))) ℓ :=
  ⟨⟨fit_above U F.row.1 (Nat.le_add_right ..) hp, F.row.2⟩, F.sizes, F.widths, F.pieces, F.joint,
    ⟨F.levels.1, fun z hz => (left_levels U hp z hz).2.2⟩, fun x s h => ⟨(F.check x s h).1, fun _ _ => few U _ _⟩⟩
theorem shared_of_fit (F : Any.Fit G κ ℓ) : Shared G ℓ := by
  obtain ⟨σ1, σ2, γ, -, r⟩ := F.widths
  refine ⟨⟨F.sizes.1, F.sizes.2.1.le, F.levels.1⟩, ⟨σ1, σ2, γ, fun k hk => (F.sizes.2.2 k hk).2.2⟩,
    fun i S hi => ⟨(r i S hi).1.ge, (r i S hi).2.ge⟩, fun hs => ?_⟩
  have h := F.pieces
  rw [if_pos hs] at h
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
theorem bracket_above (hk : k ≤ G.ρ.Z) (one : ∀ z < k, κ.p z = 1) (h : ℕ) :
    Any.bracket (AnySet.above G k) (later κ k) h = Any.bracket G κ h := by
  have := telescope (fun z => Any.psi G κ h (G.ρ.level z)) κ.p hk one
  unfold Any.bracket
  rw [← this]
  rfl
theorem anyLoss_above (hk : k ≤ G.ρ.Z) (one : ∀ z < k, κ.p z = 1) : Any.loss (AnySet.above G k) (later κ k) = Any.loss G κ := by
  unfold Any.loss
  simp only [bracket_above hk one]
  rfl
theorem anyCore_above (hk : k ≤ G.ρ.Z) (one : ∀ z < k, κ.p z = 1) (w : Win) (n : ℕ) (key target : ℝ) :
    Any.coreTerm (later κ k) ℓ (AnySet.above G k) w n key target = Any.coreTerm κ ℓ G w n key target := by
  unfold Any.coreTerm Any.overTerm
  rw [anyLoss_above hk one, show overTerm (AnySet.above G k).ρ = overTerm G.ρ from overTerm_above hk]
  cases w <;> rfl
theorem anyBound_above (hk : k ≤ G.ρ.Z) (one : ∀ z < k, κ.p z = 1) (w : Win) (q n : ℕ) (key target : ℝ) :
    Any.bound (G := AnySet.above G k) (later κ k) ℓ w q n key target ≤ Any.bound (G := G) κ ℓ w q n key target := by
  have z : (((G.ρ.Z - k : ℕ) : ℝ)) ≤ G.ρ.Z := Nat.cast_le.2 (Nat.sub_le ..)
  have good : Any.goodTerm (later κ k) (AnySet.above G k) ≤ Any.goodTerm κ G :=
    mul_le_mul_of_nonneg_left (rpow_le_rpow (by positivity) (div_le_div_of_nonneg_right (add_le_add z le_rfl) (by positivity)) (by norm_num))
      (exp_pos _).le
  unfold Any.bound Any.coreBound
  dsimp only
  rw [anyCore_above hk one]
  exact add_le_add le_rfl (add_le_add (add_le_add le_rfl good) le_rfl)
theorem fails_le (F : Any.Fit G κ ℓ) (hc : ∀ x s, InRange G.ρ x → G.check x s) {D : Any.Draws G} (N : D.Near κ) :
    AnySet.fails D ≤ drawn G κ.piece (2 ^ ℓ / 2 ^ 275) := by
  refine ENNReal.toReal_le_of_le_ofReal (by unfold drawn; positivity) (le_trans (mean_mono _ fun k _ => mean_le _ fun s _ => ind_mono fun h => ?_)
    (out_of_range (shared_of_fit F) F.row.1.pieces.1 F.row.1.pieces.2.1 N.piece.1 N.piece.2))
  by_contra n
  exact h fun i hi S hS => hc _ _ (not_not.1 fun e => n ⟨i, hi, S, hS, e⟩)
end Bare
open Bare

theorem AnySet.noCheck_of (hT : AnySet.ToCounts) (hU : Any.Unforgeable) (hC : Any.UnforgeableContinuous) : AnySet.NoCheck := by
  intro G κ ℓ U F hp hc pr cp E D N V w 𝒜 q n c B right
  have F' := fit_any U F hp
  have N' : D.Near (later κ (cut G.ρ (130 + ℓ))) := ⟨N.piece, N.nonce, N.finer, N.accept, N.pair⟩
  obtain ⟨-, -, -, -, -, p1, p2⟩ := F'.row.1.shares
  obtain ⟨a, b⟩ := hT (AnySet.above G (cut G.ρ (130 + ℓ))) pr cp E p1 p2 D V 𝒜
  exact ⟨(a true w).trans (add_le_add (fails_le F' hc N') ((hU _ _ ℓ F' D N' w _ q _ (b q n c)).trans
    (anyBound_above (cut_le _ _) (rate_one U hp) w q _ _ _))), fun g => (a true w).trans (add_le_add (fails_le F' hc N')
    ((hC _ _ ℓ F' g D N' w _ q _ (b q n c)).trans (anyBound_above (cut_le _ _) (rate_one U hp) w q _ _ _)))⟩
end RimeEarned
