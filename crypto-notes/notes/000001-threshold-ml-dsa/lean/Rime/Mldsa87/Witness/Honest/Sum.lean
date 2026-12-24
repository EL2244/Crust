import Common.Regularity.Proof.Ring
import Common.Tools.GaussMeasure
import Rime.Mldsa87.Model.FewerAttempts
import Rime.Mldsa87.Model.Game
import Rime.Proof.Oracle.Lifted.Base
import Shared.Circuit.Base1
import Shared.Shell.Base
import Shared.Shell.Base.Via
open Rime.Mldsa87.MaskedForm.Model
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Witness.Honest.Meet
open Classical Finset Function Shared.Games Shared.GamesRime Common
theorem cancel {n : ℕ} {M : Type} [AddCommGroup M] (S : Finset (Fin n)) (μ : Fin n → Fin n → M) (s : ∀ i j, j ≠ i → μ i j = μ j i) :
    ∑ i ∈ S, ∑ j, (if i < j then (if j ∈ S.erase i then μ i j else 0) else -(if j ∈ S.erase i then μ i j else 0)) = 0 := by
  have e (i) : ∑ j, (if i < j then (if j ∈ S.erase i then μ i j else 0) else -(if j ∈ S.erase i then μ i j else 0)) =
      ∑ j ∈ S, (if i < j then μ i j else if j < i then -μ i j else 0) := by
    rw [← sum_subset (subset_univ S) fun j _ m => by simp [m]]
    refine sum_congr rfl fun j m => ?_
    rcases lt_trichotomy i j with l | rfl | l
    · simp [l, m, l.ne']
    · simp
    · simp [l, m, l.ne, l.asymm]
  simp only [e, ← sum_product']
  refine sum_involution (fun x _ => x.swap) (fun ⟨i, j⟩ _ => ?_) (fun ⟨i, j⟩ _ a b => a ?_) (fun x m => by simpa [and_comm] using m)
    fun _ _ => rfl
  · rcases lt_trichotomy i j with l | rfl | l
    · simp [l, l.asymm, s i j l.ne']
    · simp
    · simp [l, l.asymm, s i j l.ne]
  · obtain rfl : j = i := congrArg Prod.fst b
    simp
theorem scale_sum {ι : Type} {n : ℕ} (S : Finset ι) (c : Challenge) (v : ι → Vec n Fq) : scale c (∑ i ∈ S, v i) = ∑ i ∈ S, scale c (v i) := by
  funext k; simp only [scale, ringMul, Finset.sum_apply, mul_sum]; exact sum_comm
theorem modq_sum {ι : Type} {n : ℕ} (S : Finset ι) (v : ι → Vec n ℤ) : modq (∑ i ∈ S, v i) = ∑ i ∈ S, modq (v i) := by
  funext k; simp [modq]
variable {ρ : Row} {W : World ρ.n}
theorem weights (hρ : ρ ∈ allowed) (S : SignerSet (setting ρ W)) (C : PieceSet (setting ρ W)) : ∑ i ∈ S.1, (setting ρ W).weight i S.1 C.1 = ρ.L := by
  have a : ∀ ρ ∈ allowed, 1 ≤ ρ.t ∧ ρ.t ≤ ρ.n ∧ ∀ m ∈ Icc 1 (min ρ.t (ρ.n - ρ.t + 1)), m ∣ ρ.L := by decide +kernel
  obtain ⟨t₁, t₂, d⟩ := a ρ hρ
  have s : #S.1 = ρ.t := S.2
  have c : #C.1 = ρ.t - 1 := C.2
  have l₁ := le_card_sdiff C.1 S.1
  have l₂ := card_le_card (sdiff_subset (s := S.1) (t := C.1))
  have l₃ := card_le_card (sdiff_subset_sdiff (subset_univ S.1) (Subset.refl C.1))
  rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin] at l₃
  change _ ≤ ρ.n - _ at l₃
  show ∑ i ∈ S.1, (if i ∉ C.1 then ρ.L / #(S.1 \ C.1) else 0) = ρ.L
  rw [← sum_filter, sum_const, filter_notMem_eq_sdiff, smul_eq_mul]
  exact Nat.mul_div_cancel' (d _ (mem_Icc.2 ⟨by omega, by omega⟩))
theorem shares (hρ : ρ ∈ allowed) (S : SignerSet (setting ρ W)) (E : PieceSet (setting ρ W) → Pair) (P : Fin ρ.n → PieceSet (setting ρ W) → Pair)
    (h : ∀ i C, i ∉ C.1 → P i C = E C) : ∑ i ∈ S.1, (ρ.L : Fq)⁻¹ • modq (shareOf (P i) i S).1 = modq (∑ C, (E C).1) := by
  have e (i) : shareOf (P i) i S = shareOf E i S := sum_congr rfl fun C _ => by
    by_cases m : i ∈ C.1
    · simp [m]
    · rw [h i C m]
  have u : (ρ.L : Fq)⁻¹ * ρ.L = 1 := by
    rw [mul_comm]; exact ZMod.coe_mul_inv_eq_one _ ((by decide +kernel : ∀ ρ ∈ allowed, ρ.L.Coprime q) ρ hρ)
  have s : ∑ i ∈ S.1, (shareOf E i S).1 = ρ.L • ∑ C, (E C).1 := by
    simp only [shareOf, Prod.fst_sum, Prod.smul_fst, scaled]
    rw [sum_comm, smul_sum]
    exact sum_congr rfl fun C _ => by rw [← sum_smul, weights hρ]
  rw [← smul_sum, ← modq_sum, sum_congr rfl fun i _ => congrArg Prod.fst (e i), s]
  funext k; simp [modq, ← mul_assoc, u]
end Rime.Mldsa87.MaskedForm.Witness.Honest.Meet
