import MoulinMajority.Sealed.OnBytes.Chosen.Witness.Beside.KeyValTop2
/-! # The run beside a corrupt member: KeyAlgVal -/
open Moulin Moulin.Engine
noncomputable section
namespace MoulinMajority.Witness.Beside
open MoulinMajority.Witness hiding KeyEarly KeyLate keepK keyR key_early_of' key_late_of key_late_of' make_early make_ok make_values mk0 mk0_ok trio trio_ok trio_on_zero
open Classical Finset Function MoulinMajority Shared.Games Moulin.Proof Common
theorem key_early_of' (planned : Planned) (hS : Shifts) (sg : ℕ → Fp) (hsg : ∀ n, sg n ≠ 0) (δ : Row → ℕ → Pair)
    (hδ : ∀ row : Row, δ row ∈ (nth <$> each 64 fun _ => dither row).support) (r : ℕ → Broadcast (trio 1))
    (hnonce : ∀ j, (r 0).nonces j = .inl j.val ∧ ∀ j' i, (r 0).nonces j' = .inl i → i < 3) (haud : (r 2).audited = ∅)
    (hgood : ∀ t : Task (trio 1), t = .keygen 0 → ∀ T : Table (trio 1),
      (∀ n < 36616, seen (Find.totals t (own' t T δ)) n = sg n) → ProgramSure t (own' t T δ)) :
    ∃ (T : Table (trio 1)) (N : ℕ) (κ : PrepResult (trio 1)),
      (∀ n < 36616, seen (Find.totals mk0 (own' mk0 T δ)) n = sg n) ∧ KeyEarly T δ r N (fun _ => κ) := by
  obtain ⟨t, htm⟩ : ∃ t : Task (trio 1), t = .keygen 0 := ⟨_, rfl⟩
  have hF : t.plan.Fits t := planned (trio 1) (trio_ok 1) t (htm ▸ mk0_ok) (by rw [htm]; rfl)
  obtain ⟨T, zero, hb, hT⟩ : ∃ T : Table (trio 1), (∀ j c, c ∈ (trio 1).corrupt → T j c = 0 ∧ T c j = 0) ∧ ¬ Find.Bad t (Find.totals t (own' t T δ)) ∧
      ∀ n < 36616, seen (Find.totals t (own' t T δ)) n = sg n := by
    subst htm; exact make_values hS hF δ sg hsg
  have hg : ProgramSure t (own' t T δ) := hgood t htm T hT
  obtain ⟨N, κ, hE⟩ := make_early planned t htm T δ r hδ hnonce haud hb hg zero
  subst htm
  exact ⟨T, N, κ, hT, hE⟩
def keyR : ℕ → Broadcast (trio 1) := fun n => if n = 0 then { nonces := fun j => .inl j.val } else {}
end MoulinMajority.Witness.Beside
