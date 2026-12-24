import Rime.Mldsa87.Masked.Proof.NumMean
import Rime.Mldsa87.Masked.Proof.NumSpec
namespace Rime.Mldsa87.MaskedForm.Num
open Rime.Mldsa87.MaskedForm.Constants
open Rime.Lemmas.Hybrids.TN (expUp1)
open Rime.Lemmas.RenyiNumbers (expNeg)
instance (s : Shape) (c : Cert) : Decidable (gOk s c) := by unfold gOk; infer_instance
def gammaUp (L : ℚ) (lo m : ℕ) : ℚ := ((List.range (m + 1)).map fun h => if lo ≤ h then h * expNeg (h * L) else 0).foldr max 0
def Meets (ρ : Row) (lam : List (ℕ × ℕ)) (high : Bool) (c : Cert) : Prop := let a := order ρ high; let L : ℚ := ρ.lnMZ / ρ.Z
  shapeOk (ofRow ρ) a c = true ∧ gOk (ofRow ρ) c ∧ ∀ l < ρ.t, let m := min ρ.t (ρ.n - l)
    2 ^ 64 * ρ.K * (gammaUp L (ρ.t - l) m * ((1 + 1 / 2 ^ 14) * (expUp1 L * (gUp (ofRow ρ) c + a ^ 2 / 2 ^ 115))) +
      m * (a ^ 2 * (mUp (ofRow ρ) a c + 3 / 2 ^ 58) ^ 2 * (3 / 5) / L + a / 2 ^ 108)) ≤ (pick high (lam.getD l (0, 0)) : ℕ) / 100
instance (ρ lam high c) : Decidable (Meets ρ lam high c) := by unfold Meets; infer_instance
theorem rest : ∀ x ∈ rows.zip table, x.2.lam.length = x.1.t ∧ x.1.t ≤ x.1.n ∧ x.1.t ≤ 8 ∧ x.1.K ≤ 240 ∧ 1000 < x.2.flip ∧
    expNeg (x.1.lnMZ / x.1.Z) ≤ 1 - 1000 / x.2.flip := by decide +kernel
theorem of_parts {α : Type} {l : List α} {P : α → Prop} {k n : ℕ} (h : 0 < k ∧ l.length ≤ k * n)
    (p : ∀ j < n, ∀ x ∈ (l.drop (k * j)).take k, P x) : ∀ x ∈ l, P x := fun x hx => by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  have a := Nat.mod_lt i h.1; have b := Nat.div_add_mod i k
  refine p (i / k) (Nat.div_lt_of_lt_mul (hi.trans_le h.2)) _ (List.mem_iff_getElem.2 ⟨i % k, by simp only [List.length_take, List.length_drop]; omega, ?_⟩)
  simp only [List.getElem_take, List.getElem_drop, b]
end Rime.Mldsa87.MaskedForm.Num
