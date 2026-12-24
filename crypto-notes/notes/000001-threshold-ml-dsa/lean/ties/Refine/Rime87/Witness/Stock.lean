import Refine.Rime87.Proof.Bound
import Refine.Rime87.Statement.Bodies
import Refine.Rime87.Witness.Outside
import Refine.Rime.Witness.Stock
/-! # The premises of the bounds, but for Rarely, hold with the bodies of F and of the identity keys' ML-DSA-87 -/
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Tie.Witness
open Classical Function Common Fips204 Refine.Mldsa
export Rime.Tie.Witness (stock_sound)
variable [Form] [Shown]
/-- At each row of each mode, with T - 1 corrupt parties and 2^64 sessions, the premises of Bounded, but for Rarely, hold with the translated
bodies of KMACXOF256 and of the identity keys' ML-DSA-87. -/
def Stocked : Prop := ∀ φ : Fns, ∀ ρ ∈ served, ∃ (κ : Caps ρ.n) (X : Tables φ.stock κ → rime.Ext), ∃ U i,
  κ.C.card = ρ.t - 1 ∧ (∀ g, Computes (X := keyed (X g)) φ.stock g.oracles) ∧
  Premises φ.stock κ U i ⟨0, 8, 1, 2 ^ 69 - 1, 2 ^ 68, 2 ^ 64⟩ ∧ Model.Closed.Capped (φ.stock.world87 κ)
theorem bodies_at (hB : Bodies) (φ : Fns) {ρ : Row} (κ : Caps ρ.n) (O : Oracles φ.stock κ) : ∃ X, Computes (X := keyed X) φ.stock O := by
  obtain ⟨a, b⟩ := O
  exact ⟨_, (hB _ φ κ ⟨a, b⟩ (outside_computes φ ⟨a, b⟩)).1⟩
omit [Form] in
theorem pick (n t : ℕ) (h2 : 2 ≤ t) (tn : t ≤ n) : ∃ (C : Finset (Fin n)) (i : Fin n), C.card = t - 1 ∧ i ∉ C ∧
    (List.finRange n).find? (· ∉ C) = some i := by
  obtain ⟨C, -, hC⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin n))) (n := t - 1) (by simp; omega)
  have ex : ∃ j, j ∉ C := by
    by_contra c
    have : C = Finset.univ := Finset.eq_univ_iff_forall.2 fun j => by_contra fun h => c ⟨j, h⟩
    rw [this] at hC; simp at hC; omega
  obtain ⟨j, hj⟩ := ex
  have fs : ((List.finRange n).find? (· ∉ C)).isSome := List.find?_isSome.2 ⟨j, List.mem_finRange j, by simpa using hj⟩
  obtain ⟨i, hi⟩ := Option.isSome_iff_exists.1 fs
  exact ⟨C, i, hC, by simpa using List.find?_some hi, hi⟩
theorem stocked (hB : Bodies) : Stocked := fun φ ρ hρ => by
  have s : 2 ≤ ρ.t ∧ ρ.t ≤ ρ.n := have a := (allowed_sizes ρ (served_rows hρ)).1; ⟨a.1, a.2.1⟩
  obtain ⟨C, i, hC, hiC, hi⟩ := pick ρ.n ρ.t s.1 s.2
  let κ : Caps ρ.n := ⟨C, i, 1, 8, 2 ^ 70, 2 ^ 68, 2 ^ 64⟩
  choose X hX using fun g : Tables φ.stock κ => bodies_at hB φ κ g.oracles
  have p := premises φ.stock κ ⟨C, hC⟩ i ⟨0, 8, 1, 2 ^ 69 - 1, 2 ^ 68, 2 ^ 64⟩ hiC (Finset.Subset.refl _)
    (by unfold dealer; convert hi) (stock_sound φ) (by simp [κ]) (by simp [κ])
  exact ⟨κ, X, _, _, hC, hX, p, by simp [Model.Closed.Capped, κ]⟩
end Rime.Mldsa87.MaskedForm.Tie.Witness
