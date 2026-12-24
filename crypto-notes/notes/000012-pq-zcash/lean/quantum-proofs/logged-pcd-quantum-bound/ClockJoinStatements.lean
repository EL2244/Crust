import QuantumRewinding.ClockMainTheorem
/-! main_extraction_bound with the filters and reads of the clock. -/
open scoped InnerProductSpace
open LinearMap hiding range
open Finset QuantumRewinding
noncomputable section
namespace LoggedPcdResults
open Classical

section joined
set_option synthInstance.maxSize 1024
variable {M : Data} [Fintype M.Msg] {𝒜 : Adv M.A M.Pt M.Val} {P : CPar M 𝒜} (h : M.Hyp)
/-- The error with the clock.  P.Hyp: d ≥ 1, δ ≤ 1, segments, sites, q', and the parameters of Tests and reads.
The extractor and the games are those of main_extraction_bound with the filters and reads of the clock (P.apar). -/
theorem clock_error_bound (b : P.Hyp) {Φ : FP M} (hΦ : Φ.Hyp P.apar.ν) (e1 : Φ.ζ = P.δ / 4) (e2 : Φ.ζ' = P.δ / 4 / M.d)
    {t : Tree M} (ht : t.Hyp) {Cdg Ctr Cnm Xdg Xtr : ℝ} (a : APar.AdvFinal (b.apar h) h Φ t 𝒜.φ Cdg Ctr Cnm Xdg Xtr) :
    ‖pj M.acc 𝒜.φ‖ ^ 2 - (APar.extractor (b.apar h) h Φ).pr (fun o => APar.wit o.1 o.2.1 o.2.2) 𝒜.φ ≤
      1.07 * (2 * 𝒜.q + √M.rb) ^ 2 * P.εh + P.δ + 5 * M.d / (Fintype.card M.K - 1) + (M.d + 1) *
        (Φ.Jmax / 2 * (M.r * Cdg + t.lb * Ctr) + (Xdg + Xtr) + (3 + M.r * (1 + P.εh / P.τ0)) * Cnm) :=
  CPar.main_clock h b Φ hΦ e1 e2 (a.games _ h hΦ ht)
/-- The programs behind its hash terms are collapsing games; finder and extractor are programs. -/
theorem clock_error_programs (b : P.Hyp) {Φ : FP M} (hΦ : Φ.Hyp P.apar.ν) {t : Tree M} (ht : t.Hyp) :
    (∀ i j, (APar.fillG (b.apar h) h Φ t i j 0).Valid M.hdg) ∧
    (∀ i j l, (APar.fillG (b.apar h) h Φ t i j (l + 1)).Valid t.htr) ∧
    P.apar.nameG.Valid M.hnm ∧ P.apar.nameG1.Valid M.hnm ∧ P.apar.nameG2.Valid M.hnm ∧
    (∀ x, (APar.finder (b.apar h) h Φ).wt x ≤ ‖x‖ ^ 2) ∧ ∀ x, (APar.extractor (b.apar h) h Φ).wt x ≤ ‖pj M.acc x‖ ^ 2 :=
  have k := b.apar h
  ⟨fun i j => APar.fillG_valid k h hΦ ht i j 0, fun i j l => APar.fillG_valid k h hΦ ht i j (l + 1),
    APar.nameG_valid k h, APar.nameG1_valid k h, APar.nameG2_valid k h, APar.finder_wt k h hΦ, APar.extractor_wt k h hΦ⟩
include h in
/-- Parameters exist: tests and reads; segments; q' = 2q under a bound on q. -/
theorem clock_error_params : (P.Base → ∃ ψ μT μR nT nR n' m k',
      CPar.Hyp { P with ψ := ψ, μT := μT, μR := μR, nT := nT, nR := nR, n' := n', m := m, k' := k' }) ∧
    (∀ q n : ℕ, 1 ≤ q → 1 ≤ n → ∃ v : Fin (q + 1) → Fin (n + 1), Monotone v ∧ (∀ t, v t = Fin.last n ↔ t = Fin.last q) ∧
      ∀ j, ((univ.filter fun t => v t = j).card : ℝ) ≤ 2 * q / n + 2) ∧
    ∀ q r d bb δ : ℝ, 1 ≤ r → 1 ≤ d → 1 ≤ bb → 0 < δ → δ ≤ 1 → 1250 * r * d ^ 2 * bb / δ ≤ q →
      q + 8 * bb * (r * (d + 1)) ≤ 2 * q ∧ 1250 * d ^ 2 * bb / δ ≤ 2 * q :=
  ⟨CPar.Base.ex h, fun _ _ => segments, fun _ _ _ _ _ => two_q⟩
end joined

end LoggedPcdResults
