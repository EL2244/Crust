import Rime.Proof.Bound.NumCert
import Rime.Proof.FewerAttempts.Entries
namespace Rime.Num
open Rime.Constants
open Rime.Lemmas.Hybrids.TN (expUp1)
open Rime.Lemmas.RenyiNumbers (expNeg)
theorem FitsMasked.fewer {ρ : Row} {lam high k c K} (h : FitsMasked ρ lam high k c) (hK : K ≤ ρ.K) : FitsMasked { ρ with K := K } lam high k c := by
  refine ⟨h.1, h.2.1, fun l hl => ?_⟩
  have u := h.2.2 l hl
  have v : (0 : ℚ) ≤ pick high (lam.getD l (0, 0)) := Nat.cast_nonneg _
  have w : (2 : ℚ) ^ 64 * K ≤ 2 ^ 64 * ρ.K := mul_le_mul_of_nonneg_left (Nat.cast_le.2 hK) (by positivity)
  exact (le_total 0 _).elim (fun p => (mul_le_mul_of_nonneg_right w p).trans u)
    fun p => (mul_nonpos_of_nonneg_of_nonpos (by positivity) p).trans v
theorem low_entries : ∀ x ∈ entriesMasked, ∃ y : ℕ × Cert, FitsMasked x.1 x.2.lam false y.1 y.2 :=
  entries_of fun x hx _ _ b => (low_masked x hx).imp fun _ h => h.2.fewer b
theorem high_entries : ∀ x ∈ entriesMasked, ∃ y : ℕ × Cert, FitsMasked x.1 x.2.lam true y.1 y.2 :=
  entries_of fun x hx _ _ b => (high_masked x hx).imp fun _ h => h.2.fewer b
theorem rest_entries : ∀ x ∈ entriesMasked, x.2.lam.length = x.1.t ∧ x.1.t ≤ x.1.n ∧ x.1.t ≤ 5 ∧ x.1.K ≤ 250 ∧ 1000 < x.2.flip ∧
    x.1.Z ≤ 4 * x.1.lnMZ ∧ expNeg (x.1.lnMZ / x.1.Z) ≤ 1 - 1000 / x.2.flip := entries_of fun x hx _ _ b =>
  have r := rest_masked x hx; ⟨r.1, r.2.1, r.2.2.1, b.trans r.2.2.2.1, r.2.2.2.2⟩
end Rime.Num
