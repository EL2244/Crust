import Glaze.Finer.Game.Proof.Generated.PlantWritesCoin
import Glaze.Finer.Game.Proof.Generated.PlantWritesPlain
import Glaze.Finer.Game.Proof.Generated.PlantWritesEarly
import Glaze.Finer.Game.Proof.Generated.PlantWritesCommit
-- A copy of `Glaze.Game.Proof.Generated.PlantWrites` for cells of 11 bits and more signers.
/-! # Writing a deal into the oracles -/
noncomputable section
namespace Glaze.Game.Generated.Plant.Writing
open Common hiding Vec
open Common.Threshold Common.KeyOnly Common.Subgaussian Function Classical JointTest
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting} {R : ℕ} {σ : Type} {test : Pair → Prop} {C : Finset (Party Γ.ρ)} {n : Numbers} {Qr R₀ Q q : ℕ}
  {μ : Deals' Γ R} {ν : Noises Γ R} {m : Mach Γ R} {v : Entries Γ.ρ} {i : Party Γ.ρ}

theorem step (y) : Step test C n Qr R₀ y := by
  by_cases a : ∃ i run v, y = .act i run (.coin v)
  · obtain ⟨i, run, v, rfl⟩ := a; exact step_coin i run v
  by_cases b : ∃ i run t salt A, y = .act i run (.commit t salt A)
  · obtain ⟨i, run, t, salt, A, rfl⟩ := b; exact step_commit i run t salt A
  exact step_plain y (fun i run v e => a ⟨i, run, v, e⟩) fun i run t salt A e => b ⟨i, run, t, salt, A, e⟩
/-- A test of the end that reads no cell and no fresh string. -/
structure Final {α : Type} (φ : (α × Mach Γ R) × σ → ℝ≥0∞) : Prop where
  one : ∀ r, φ r ≤ 1
  stop : ∀ r, r.1.2.stop → φ r = 0
  put : ∀ a m T h, φ ((a, put m T), h) = φ ((a, m), h)
  strip : ∀ a m h, φ ((a, strip m), h) = φ ((a, m), h)
theorem run_le {α : Type} (H : Host Γ σ) (X₀ : Fin R → Full Γ) {φ : (α × Mach Γ R) × σ → ℝ≥0∞} (f : Final φ) (D : Prog (Inner Γ) Inner.Ans α)
    (paid : Hybrid.Paid cost D q) (I : Inv C R₀ Q q μ ν m) (h : σ) : mean (lawWith H (D.serve (machine test C n Qr R₀ 3 X₀) m) h) φ ≤
      both C μ ν (fun X => mean (lawWith H (D.serve (machine test C n Qr R₀ 4 X) (strip m)) h) φ) + left R₀ Q m := by
  induction D using Prog.induction_do generalizing q μ ν m h with
  | hp a => simp only [serve_pure, mean_lawWith_pure, both, mean_const, f.strip]; exact le_self_add
  | hs β l k ih =>
    simp only [serve_seq, serve_sample, _root_.bind_map_left, mean_lawWith_sample_seq, both, mean_comm ν l, mean_comm μ l]
    rw [← mean_add_const]
    exact mean_mono _ fun b hb => ih b (paid b hb) I h
  | hc y k ih =>
    simp only [serve_seq, serve_call, mean_lawWith_seq]
    have zero (r : (y.Ans × Mach Γ R) × σ) (s : r.1.2.stop) : mean (lawWith H ((k r.1.1).serve (machine test C n Qr R₀ 3 X₀) r.1.2) r.2) φ = 0 :=
      le_zero_iff.1 (mean_le _ fun z hz => (f.stop z (lawWith_leaves (run_stop X₀ _ _ s) _ z hz)).le)
    by_cases a : m.Allows C n Qr R₀ y
    · refine step y R σ H X₀ Q (q - cost y) _ _ m h μ ν ⟨fun r => mean_le_one _ f.one, zero, fun a m h => ?_,
        fun a m h μ ν I => ih a (paid.2 a) I h⟩ (I.mono (Nat.sub_add_cancel paid.1).le) a
      exact run_fills H X₀ (k a) φ (fun a m h c T _ _ => by simp only [f.put, mean_const]) m h
    · exact (mean_le _ fun r hr => (zero r (lawWith_leaves (machine_stop X₀ y m (.inr a)) _ r hr)).le).trans zero_le
theorem mean_draws (G : (Fin R → Full Γ) → ℝ≥0∞) : mean (each R fun _ => fullDraw C) G =
    both C (indep fun _ => drawing (deal Γ.ρ)) (indep fun _ => ownNoise Γ.ρ) G := by
  have curry : pi (fun _ : Fin R => pi fun _ : Party Γ.ρ => ownNoise Γ.ρ) =
      (pi fun _ : Fin R × Party Γ.ρ => ownNoise Γ.ρ).map (Equiv.curry ..) := by
    ext z; rw [map_equiv_apply]; simp only [pi_apply, Fintype.prod_prod_type]; rfl
  have one : fullDraw C = (drawing (deal Γ.ρ)).bind fun x => (Subgaussian.pi fun _ => ownNoise Γ.ρ).map fun ψ => ((x.1, ⟨x.2.1.piece, update x.2.1.estimate ∅
      (if Γ.ρ.α₀ = none then 0 else ∑ U, x.2.1.piece U + ∑ l ∈ Cᶜ, ψ l)⟩, x.2.2), ψ) := by
    rw [← Seeding.indep_pi]; rfl
  simp only [← pi_eq_each, one, pi_bind, pi_map, curry, both, Seeding.indep_pi, mean_bind, mean_map]; rfl
theorem start : Inv C R₀ Q Q (indep fun _ => drawing (deal Γ.ρ)) (indep fun _ => ownNoise Γ.ρ) ({} : Mach Γ R) :=
  ⟨⟨id, fun _ => ⟨Nat.zero_le _, by simp⟩, nofun, nofun, nofun, nofun, fun _ _ => ⟨∅, rfl, nofun⟩, fun _ _ => ⟨fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩⟩,
    by simp [names], fun _ _ => nofun, fun r _ => anew_indep _ r, fun r i _ => anew_indep _ (r, i)⟩
/-- The test at the end of `chance`. -/
def ending (C : Finset (Party Γ.ρ)) (r : (Result Γ × Mach Γ R) × (world₃ Γ).env.σ) : ℝ≥0∞ :=
  mean (lawWith (world₃ Γ).env.answer (accepts (world₃ Γ).hash 55 r.1.1.1.k.pk r.1.1.2.1 r.1.1.2.2) r.2) fun z =>
    ind (z.1 ∧ r.1.2.Won C r.1.1.1 r.1.1.2.1)
theorem chance_eq (k) (D : Caller Γ) : chance R test C n Qr R₀ k D = (mean (world₃ Γ).env.start fun h => mean (each R fun _ => fullDraw C) fun X =>
    mean (lawWith (world₃ Γ).env.answer (D.serve (machine test C n Qr R₀ k X) ({} : Mach Γ R)) h) (ending C)).toReal := by
  simp only [chance, World.Pr, Env.pr_eq_mean, mean_lawWith_seq, mean_lawWith_sample, mean_lawWith_pure]; rfl
theorem final : Final (ending (R := R) C) :=
  ⟨fun _ => mean_ind_le_one .., fun _ s => le_zero_iff.1 (mean_le _ fun _ _ => (ind_neg fun w => w.2.1 s).le), fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩
theorem _root_.Glaze.Game.Generated.Plant.writes : Writes := by
  intro Γ test C n Qr R R₀ D Q _ _ _ paid
  rw [chance_eq, chance_eq]
  have e : (R₀ * (3 * Q / 2 ^ 256) : ℝ≥0∞).toReal = 3 * R₀ * Q / 2 ^ 256 := by
    simp only [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_pow, ENNReal.toReal_ofNat]
    ring
  beta_reduce
  rw [← e]
  refine toReal_le_add (mean_ne_top _ fun _ => mean_le_one _ fun _ => mean_le_one _ final.one) (by finiteness) ?_
  rw [← mean_add_const]
  refine mean_mono _ fun h _ => mean_le _ fun X₀ _ => ?_
  rw [mean_draws]
  exact run_le _ X₀ final D paid start h

end Glaze.Game.Generated.Plant.Writing
