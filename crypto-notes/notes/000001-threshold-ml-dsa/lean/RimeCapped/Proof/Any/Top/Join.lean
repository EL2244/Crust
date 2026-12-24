import RimeCapped.Proof.Any.Top.Ends
import RimeCapped.Proof.Top.Join
/-! # Any signer set: the bound on the core, and the theorem, from the lemmas and steps -/
noncomputable section
namespace RimeCapped.Any
open Classical Finset Function Real Common Row RimeCapped.Outer
open scoped ENNReal
namespace Outer
variable {G : Sharing} {κ : Choice} {ℓ : ℕ} {D : Draws G} {w : Win} {B : Core.Caller G}

theorem over_nonneg : 0 ≤ overTerm ℓ G := by
  have := RimeCapped.Outer.over_nonneg (ρ := G.ρ)
  unfold overTerm; positivity
theorem old_nonneg (n : ℕ) : 0 ≤ oldTerm κ G n := by unfold oldTerm; positivity
theorem good_nonneg : 0 ≤ goodTerm κ G := by unfold goodTerm; positivity

/-- Games 7 to 9′. -/
theorem guarded_le (hR : Rejection) (hG : Fit G κ ℓ) (hD : D.Near κ) {n : ℕ} (hn : ∀ i, Law.Calls Core.Call.isHash (B i) n) :
    guarded κ ℓ D w B ≤ .ofReal (overTerm ℓ G + oldTerm κ G n) +
      .ofReal (exp (loss G κ / κ.a)) * (.ofReal (sumFactor κ G) * nine D w B κ trueImage) ^ (1 - 1 / κ.a0) := by
  obtain ⟨h0, h1⟩ := end_exponent hG.row.1
  have hn' := add_nonneg (over_nonneg (G := G) (ℓ := ℓ)) (old_nonneg (G := G) (κ := κ) n)
  have hs : 0 ≤ sumFactor κ G := (exp_pos _).le
  calc _ ≤ mean (unif (Rho × Mat)) fun a => mean (unif (Seed → Out)) fun g => mean D.mixed fun k => mean D.checks fun s =>
        .ofReal (overTerm ℓ G + oldTerm κ G n) + .ofReal (exp (loss G κ / κ.a)) * (.ofReal (sumFactor κ G) * (ind (Good G.ρ κ a.2) *
          law (ideal w a k (image a.2 (nearest (k.piece G.C))) (B (a, k.shown, s))) (preload g) True)) ^ (1 - 1 / κ.a0) := by
        refine mean_mono _ fun a _ => mean_mono _ fun g _ => ?_
        by_cases h : Good G.ρ κ a.2 ∧ Balanced g
        swap; · rw [ind_neg h, zero_mul]; exact zero_le
        rw [ind_pos h, ind_pos h.1, one_mul]
        refine mean_mono _ fun k _ => mean_mono _ fun s _ => ?_
        by_cases hk : GoodRests κ ℓ k
        swap; · rw [ind_neg hk, zero_mul]; exact zero_le
        have h2 := mul_nonneg hs (odds_nonneg (ideal w a k (image a.2 (nearest (k.piece G.C))) (B (a, k.shown, s))) (preload g))
        rw [ind_pos hk, one_mul, one_mul, ← ofReal_odds, ← ofReal_odds, ← ENNReal.ofReal_mul hs, ENNReal.ofReal_rpow_of_nonneg h2 h0.le,
          ← ENNReal.ofReal_mul (exp_pos _).le, ← ENNReal.ofReal_add hn' (mul_nonneg (exp_pos _).le (rpow_nonneg h2 _))]
        exact ENNReal.ofReal_le_ofReal (hR G κ ℓ hG D hD a g k h.1 h.2 hk w _ n (hn _))
    _ ≤ _ := by
        simp only [mean_add, mean_mul, mean_const]
        refine add_le_add le_rfl (mul_le_mul_right ((mean_le_rpow _ h0 h1 fun a _ =>
          mean_le_rpow _ h0 h1 fun g _ => mean_le_rpow _ h0 h1 fun x _ => mean_le_rpow _ h0 h1 fun s _ => le_rfl).trans_eq ?_) _)
        simp only [nine, across, trueImage, mean_pure', law_preload, ← mean_mul]
        refine congrArg (· ^ _) (congrArg _ (funext fun a => (mean_comm ..).trans (congrArg _ (funext fun x => mean_comm ..))))

theorem _root_.RimeCapped.Any.coreStep_of (hK : RestCheck) (hR : Rejection) (hS : Slots) (hM : Embedding) (hE : EndStep) : CoreStep := by
  intro G κ ℓ hG D hD w B n hn
  obtain ⟨h0, -⟩ := end_exponent hG.row.1
  have h9 : sumFactor κ G * (nine D w B κ trueImage).toReal ≤ _ :=
    if hs : G.stock then nine_stock hS hE hG hs else nine_grid hS hM hE hG hs
  have hs : 0 ≤ sumFactor κ G := (exp_pos _).le
  have hY := (mul_nonneg hs ENNReal.toReal_nonneg).trans h9
  have ho := over_nonneg (G := G) (ℓ := ℓ); have ho' := old_nonneg (G := G) (κ := κ) n; have hδ := hG.row.1.smoothing.2.2.2.2.1
  have hg : guarded κ ℓ D w B ≤ .ofReal (coreTerm κ ℓ G w n (keyTerm D w B) (World.rom.stmsis65 (toTarget D B))) := by
    refine (guarded_le hR hG hD hn).trans ?_
    rw [coreTerm, ENNReal.ofReal_add (q := exp _ * _) (by positivity) (by positivity), ENNReal.ofReal_mul (exp_pos _).le,
      ← ENNReal.ofReal_rpow_of_nonneg hY h0.le, ← ENNReal.ofReal_toReal (nine_ne_top _), ← ENNReal.ofReal_mul hs]
    gcongr
  have hc : 0 ≤ coreTerm κ ℓ G w n (keyTerm D w B) (World.rom.stmsis65 (toTarget D B)) := by unfold coreTerm; positivity
  have hb := good_nonneg (G := G) (κ := κ)
  rw [chance_eq, coreBound]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ((chance_le_guarded w B hK hG hD).trans ?_)
  rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity) hb, ENNReal.ofReal_add hδ (by positivity),
    ENNReal.ofReal_mul (exp_pos _).le, ← ENNReal.ofReal_rpow_of_nonneg hc (by norm_num)]
  gcongr
end Outer

theorem unforgeable_of (hF : FrontStep) (hC : CoreStep) (hH : Hosts) : Unforgeable := by
  intro G κ ℓ hG D hD w 𝒜 q n hq
  have hρ := hG.row.1
  obtain ⟨-, -, hη, -, hP, -⟩ := hρ.shares
  refine (hF G hρ.sizes.1 hρ.sizes.2.1 (mul_nonneg hη hρ.variances.1.le) (mul_nonneg hη hρ.variances.2.1.le) hP.le hG.sizes.1
    D w 𝒜 q n hq).trans (add_le_add le_rfl (hC G κ ℓ hG D hD w _ _ fun x => calls_mono ((hH G κ ℓ hG D).1 𝒜 q n hq x) ?_))
  unfold hashes; nlinarith [Nat.zero_le ((2 * G.N + 3 * G.ρ.K) * (n + 1))]
end RimeCapped.Any
