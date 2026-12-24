import RimeCapped.Levers.Proof.Top.Ends
import RimeCapped.Proof.Top.Join
/-! # The bound on the core, and Theorem 1, from the lemmas and steps -/
noncomputable section
namespace RimeCapped.Levers
open Classical Finset Function Real Common Levers.Row
open scoped ENNReal
namespace Outer
open RimeCapped.Outer
variable {ρ : Row} {κ : Choice} {D : Draws ρ} {w : Win} {B : Core.Caller ρ}

theorem over_nonneg : 0 ≤ overTerm ρ := by unfold overTerm offers topRate meanRate; positivity
theorem old_nonneg (n : ℕ) : 0 ≤ oldTerm ρ κ n := by unfold oldTerm; positivity
theorem end_exponent (hρ : Fit ρ κ) : 0 < 1 - 1 / κ.a0 ∧ 1 - 1 / κ.a0 ≤ 1 := by
  have h := hρ.orders.2.2.2.1
  exact ⟨sub_pos.2 ((div_lt_one (by linarith)).2 h), sub_le_self _ (by positivity)⟩

/-- Games 7 to 9 of proofs/rime-capped.md. -/
theorem guarded_le (hK : KeyCheck) (hR : Rejection) (hρ : Fit ρ κ) (hD : D.Near κ) {n : ℕ} (hn : ∀ i, Law.Calls Core.Call.isHash (B i) n) :
    guarded D w B κ ≤ .ofReal ((ρ.Z + 1) / 2 ^ 130) + .ofReal (overTerm ρ + oldTerm ρ κ n) +
      .ofReal (exp (loss ρ κ / κ.a)) * (nine D w B κ trueImage + .ofReal (stopTerm ρ)) ^ (1 - 1 / κ.a0) := by
  obtain ⟨h0, h1⟩ := end_exponent hρ
  have hn' := add_nonneg (over_nonneg (ρ := ρ)) (old_nonneg (ρ := ρ) (κ := κ) n)
  have hs := stop_nonneg (ρ := ρ)
  calc _ ≤ mean (unif (Rho × Mat)) fun a => mean (unif (Seed → Out)) fun g => mean ρ.piece fun x => mean D.samples fun s =>
        ind (ρ.check x s ∧ ¬ GoodKey ρ κ x) + .ofReal (overTerm ρ + oldTerm ρ κ n) + .ofReal (exp (loss ρ κ / κ.a)) *
          (ind (Good ρ κ a.2) * law (ideal w a x (image a.2 (whole x)) (B (a, s))) (preload g) True + .ofReal (stopTerm ρ)) ^
            (1 - 1 / κ.a0) := by
        refine mean_mono _ fun a _ => mean_mono _ fun g _ => ?_
        by_cases h : Good ρ κ a.2 ∧ Even ρ g
        swap; · rw [ind_neg h, zero_mul]; exact zero_le
        rw [ind_pos h, ind_pos h.1, one_mul]
        refine mean_mono _ fun x _ => mean_mono _ fun s _ => ?_
        by_cases hc : ρ.check x s
        swap; · rw [ind_neg hc, zero_mul]; exact zero_le
        rw [ind_pos hc, one_mul, one_mul]
        by_cases hx : GoodKey ρ κ x
        swap; · rw [ind_pos (And.intro hc hx)]; exact (law_le_one ..).trans (le_self_add.trans le_self_add)
        rw [add_assoc, ← ofReal_odds, ← ofReal_odds, ← ENNReal.ofReal_add (odds_nonneg ..) hs, ENNReal.ofReal_rpow_of_nonneg (add_nonneg (odds_nonneg ..) hs) h0.le,
          ← ENNReal.ofReal_mul (exp_pos _).le, ← ENNReal.ofReal_add hn' (mul_nonneg (exp_pos _).le (rpow_nonneg (add_nonneg (odds_nonneg ..) hs) _))]
        exact (ENNReal.ofReal_le_ofReal (hR ρ κ hρ D hD a g x h.1 h.2 hx w _ n (hn _))).trans le_add_self
    _ ≤ _ := by
        simp only [mean_add, mean_mul, mean_const]
        refine add_le_add (add_le_add (hK ρ κ hρ D hD) le_rfl) (mul_le_mul_right ((mean_le_rpow _ h0 h1 fun a _ =>
          mean_le_rpow _ h0 h1 fun g _ => mean_le_rpow _ h0 h1 fun x _ => mean_le_rpow _ h0 h1 fun s _ => le_rfl).trans_eq ?_) _)
        simp only [nine, across, trueImage, mean_pure', law_preload, ← mean_mul, mean_add_const]
        refine congrArg (fun v => (v + _) ^ _) (congrArg _ (funext fun a => (mean_comm ..).trans (congrArg _ (funext fun x => mean_comm ..))))
end Outer
open Levers.Outer
open RimeCapped.Outer (law_le_one calls_mono trueImage)

theorem coreStep_of (hK : KeyCheck) (hR : Rejection) (hS : Slots) (hM : Embedding) (hE : EndStep) : CoreStep := by
  intro ρ κ hρ D hD w B n hn
  obtain ⟨h0, -⟩ := end_exponent hρ
  have h9 : (nine D w B κ trueImage).toReal ≤ _ := if hs : ρ.stock then nine_stock hS hE hρ hs else nine_grid hS hM hE hρ hs
  have fin : nine D w B κ trueImage ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (across_le_one fun a x s t => mul_le_one' (ind_le_one _) (law_le_one ..))
  have hs := stop_nonneg (ρ := ρ)
  have one : 1 ≤ exp (endLoss κ ρ) := one_le_exp (by have := sub_nonneg.2 (one_le_e1 hρ); unfold endLoss; positivity)
  have h10 : (nine D w B κ trueImage).toReal + stopTerm ρ ≤ exp (endLoss κ ρ) * (keyTerm D w B + 2 * stopTerm ρ +
      (κ.δ + stopTerm ρ + flip ρ w * (World.rom.stmsis65 (toTarget D B) + stopTerm ρ))) := by
    exact (add_le_add h9 (le_mul_of_one_le_left hs one)).trans_eq (by ring)
  have hY := (add_nonneg ENNReal.toReal_nonneg hs).trans h10
  have ho := over_nonneg (ρ := ρ); have ho' := old_nonneg (ρ := ρ) (κ := κ) n; have hδ := hρ.smoothing.2.2.2.2.1
  have hg : guarded D w B κ ≤ .ofReal (coreTerm κ ρ w n (keyTerm D w B) (World.rom.stmsis65 (toTarget D B))) := by
    refine (guarded_le hK hR hρ hD hn).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), coreTerm, add_assoc _ (overTerm ρ),
      ENNReal.ofReal_add (q := exp _ * _) (by positivity) (by positivity), ENNReal.ofReal_mul (exp_pos _).le,
      ← ENNReal.ofReal_rpow_of_nonneg hY h0.le]
    gcongr
    rw [← ENNReal.ofReal_toReal fin, ← ENNReal.ofReal_add ENNReal.toReal_nonneg hs]
    exact ENNReal.ofReal_le_ofReal h10
  have hc : 0 ≤ coreTerm κ ρ w n (keyTerm D w B) (World.rom.stmsis65 (toTarget D B)) := by unfold coreTerm; positivity
  rw [chance_eq, coreBound]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ((chance_le_guarded w B hρ hD).trans ?_)
  rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add hδ (by positivity), ENNReal.ofReal_mul (exp_pos _).le,
    ← ENNReal.ofReal_rpow_of_nonneg hc (by norm_num)]
  gcongr

theorem unforgeable_of (hF : FrontStep) (hC : CoreStep) (hH : Hosts) : Unforgeable := by
  intro ρ κ hρ D hD i w 𝒜 q n hq
  obtain ⟨-, -, hη, -, hP, -⟩ := hρ.shares
  refine (hF ρ hρ.sizes.1 hρ.sizes.2.1 (mul_nonneg hη hρ.variances.1.1.le) (mul_nonneg hη hρ.variances.2.1.le) hP.le D i w 𝒜 q n hq).trans
    (add_le_add le_rfl (div_le_div_of_nonneg_right (hC ρ κ hρ D hD w _ _ fun x => calls_mono
      ((hH ρ D fun c hc => (hρ.passes c hc).2).1 i 𝒜 q n hq x) ?_) ENNReal.toReal_nonneg))
  unfold hashes; nlinarith [Nat.zero_le ((ρ.T + (2 * ρ.G + 2) * ρ.K) * (n + 1))]

/-- The bound does not fall when a count or an advantage rises. -/
theorem coreBound_mono {ρ κ} (hρ : Fit ρ κ) (w : Win) {n n' : ℕ} {key key' target target' : ℝ} (hn : n ≤ n') (k0 : 0 ≤ key) (hk : key ≤ key')
    (t0 : 0 ≤ target) (ht : target ≤ target') : coreBound κ ρ w n key target ≤ coreBound κ ρ w n' key' target' := by
  obtain ⟨h0, -⟩ := end_exponent hρ
  have hf := zero_le_one.trans (one_le_flip w hρ); have hs := stop_nonneg (ρ := ρ); have hδ := hρ.smoothing.2.2.2.2.1
  have ho := over_nonneg (ρ := ρ)
  unfold coreBound coreTerm oldTerm
  gcongr
theorem bound_mono {ρ κ} (hρ : Fit ρ κ) (D : Draws ρ) (w : Win) {q q' n n' : ℕ} {key key' target target' : ℝ} (hq : q ≤ q') (hn : n ≤ n')
    (k0 : 0 ≤ key) (hk : key ≤ key') (t0 : 0 ≤ target) (ht : target ≤ target') :
    bound κ D w q n key target ≤ bound κ D w q' n' key' target' := by
  have hh : hashes ρ q n ≤ hashes ρ q' n' := by unfold hashes; gcongr
  have hp : 0 ≤ D.passRate := ENNReal.toReal_nonneg
  have := coreBound_mono hρ w hh k0 hk t0 ht
  unfold bound onceTerm guessTerm
  dsimp only
  gcongr
end RimeCapped.Levers
