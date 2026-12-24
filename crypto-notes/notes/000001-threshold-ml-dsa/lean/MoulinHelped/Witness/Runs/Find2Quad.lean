import MoulinHelped.Witness.Runs.Find2Early
import MoulinHelped.Witness.Runs.Find2Late
open MoulinMajority
noncomputable section
namespace MoulinHelped.Witness
open Classical Finset Function MoulinHelped Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)

def QuadAlgebra : Prop := ∃ (T : Table quad) (δ : Row → ℕ → Pair) (r : ℕ → Broadcast quad),
  (∀ j c, c ∈ quad.corrupt → T j c = 0 ∧ T c j = 0) ∧
  (∀ row : Row, δ row ∈ (Moulin.Engine.nth <$> each 64 fun _ => dither row).support) ∧
  (∀ j ∈ hon (Task.keygen 0 : Task quad), (r 0).nonces j = .inl (numberedC (.keygen 0) 0 j) ∧
    ∀ j' i, (r 0).nonces j' = .inl i → i < 3) ∧ (r 2).audited = ∅ ∧
  (∀ t : Task quad, t = .keygen 0 → ¬ Find.Bad t (Find.totals t (own' t T δ)) ∧ ProgramSure t (own' t T δ)) ∧
  ∀ (N : ℕ) (κ : PrepResult quad), KeyEarlyC T δ r N (fun _ => κ) → ∃ (g : Oracles) (wd : Party quad → Vals) (key : KeyInfo),
    (∀ z, g z ∈ (Ora.law z).support) ∧ (∀ j, wd j ∈ (fixed g drawWideMask).support) ∧
    (∀ n < 9, ∀ j ∈ hon (Task.keygen 0 : Task quad), lq g (.keygen 0) (hon (Task.keygen 0 : Task quad))
      (keepC T δ r N (fun _ => κ) wd) (keyQ (.keygen 0) (D (.keygen 0) T δ r N)) n j ≠ .fail) ∧
    (∀ j ∈ hon (Task.keygen 0 : Task quad), ∃ m ≤ 9, ∃ sh, Ask.store key sh ∈ (lateAt g (.keygen 0) (hon (Task.keygen 0 : Task quad))
      (keepC T δ r N (fun _ => κ) wd) (keyQ (.keygen 0) (D (.keygen 0) T δ r N)) m j).1) ∧
    (∀ j ∈ hon (Task.keygen 0 : Task quad), ∃ m ≤ 9, Ask.report key ∈ (lateAt g (.keygen 0) (hon (Task.keygen 0 : Task quad))
      (keepC T δ r N (fun _ => κ) wd) (keyQ (.keygen 0) (D (.keygen 0) T δ r N)) m j).1) ∧
    key.committee = 0

theorem quad_values_of (planned : Planned) (h : QuadAlgebra) :
    ∃ (g : Oracles) (T : Table quad) (δ : Row → ℕ → Pair) (r : ℕ → Broadcast quad) (N : ℕ) (κ : Party quad → PrepResult quad)
      (wd : Party quad → Vals) (M : ℕ) (key : KeyInfo), (∀ z, g z ∈ (Ora.law z).support) ∧ KeyEarlyC T δ r N κ ∧
        KeyLateX g T δ r N κ wd M key := by
  obtain ⟨T, δ, r, hT, hδ, hnonce, haud, hv, hlate⟩ := h
  obtain ⟨t, htm⟩ : ∃ t : Task quad, t = .keygen 0 := ⟨_, rfl⟩
  obtain ⟨N, κ, he⟩ := key_earlyC_of planned t htm T δ r hT hδ hnonce haud (hv t htm).1 (hv t htm).2
  obtain ⟨g, wd, key, hg, hwd, hnf, hst, hrep, hh⟩ := hlate N κ he
  exact ⟨g, T, δ, r, N, _, wd, 9, key, hg, he, key_late_ofX g hwd hnf hst hrep hh⟩

theorem misfit_of_quad (hP : Pins) (planned : Planned) (h : QuadAlgebra) : Misfit :=
  misfit_of_valuesX hP (quad_values_of planned h)

theorem paired_of_quad (hP : Pins) (planned : Planned) (h : QuadAlgebra) : Paired :=
  paired_of_valuesX hP (quad_values_of planned h)
end MoulinHelped.Witness
