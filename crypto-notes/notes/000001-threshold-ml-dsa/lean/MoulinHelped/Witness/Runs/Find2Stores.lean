import MoulinHelped.Witness.Runs.Find2Quad
import MoulinHelped.Witness.Runs.ReqGen
open Moulin.Engine MoulinMajority
noncomputable section
namespace MoulinHelped.Witness
open Classical Finset Function MoulinHelped Shared.Games Moulin.Proof _root_.Common
open Moulin.Proof.Box (Ora X)
variable (g : Oracles)

abbrev mkq : Task quad := .keygen 0

def QuadAlgebra2 : Prop := ∃ (T : Table quad) (δ : Row → ℕ → Pair) (r : ℕ → Broadcast quad),
  (∀ j c, c ∈ quad.corrupt → T j c = 0 ∧ T c j = 0) ∧
  (∀ row : Row, δ row ∈ (nth <$> each 64 fun _ => dither row).support) ∧
  (∀ j ∈ hon (Task.keygen 0 : Task quad), (r 0).nonces j = .inl (numberedC (.keygen 0) 0 j) ∧
    ∀ j' i, (r 0).nonces j' = .inl i → i < 3) ∧ (r 2).audited = ∅ ∧
  (∀ t : Task quad, t = .keygen 0 → ¬ Find.Bad t (Find.totals t (own' t T δ)) ∧ ProgramSure t (own' t T δ)) ∧
  ∀ (N : ℕ) (κ : PrepResult quad), KeyEarlyC T δ r N (fun _ => κ) → ∃ (g : Oracles) (wd : Party quad → Vals),
    (∀ z, g z ∈ (Ora.law z).support) ∧ (∀ j, wd j ∈ (fixed g drawWideMask).support) ∧
    KeyGoes g mkq (hon mkq) (keepC T δ r N (fun _ => κ) wd) (D mkq T δ r N)

theorem quadAlgebra_of (h : QuadAlgebra2) : QuadAlgebra := by
  obtain ⟨T, δ, r, hT, hδ, hn, ha, hv, hl⟩ := h
  refine ⟨T, δ, r, hT, hδ, hn, ha, hv, fun N κ he => ?_⟩
  obtain ⟨g, wd, hg, hwd, hgo⟩ := hl N κ he
  obtain ⟨key, hh, hst, hrep⟩ := hgo.stores
  exact ⟨g, wd, key, hg, hwd, fun n hn j _ => hgo.nofail n hn j, fun j _ => ⟨8, by norm_num, hst j⟩,
    fun j _ => ⟨9, le_rfl, hrep j⟩, hh⟩

theorem ora_law_all (g : Oracles) : ∀ z, g z ∈ (Ora.law z).support := by
  intro z; cases z <;> exact PMF.mem_support_uniformOfFintype _

def QuadAlgebra3 : Prop := ∃ (T : Table quad) (δ : Row → ℕ → Pair) (r : ℕ → Broadcast quad),
  (∀ j c, c ∈ quad.corrupt → T j c = 0 ∧ T c j = 0) ∧
  (∀ row : Row, δ row ∈ (nth <$> each 64 fun _ => dither row).support) ∧
  (∀ j ∈ hon (Task.keygen 0 : Task quad), (r 0).nonces j = .inl (numberedC (.keygen 0) 0 j) ∧
    ∀ j' i, (r 0).nonces j' = .inl i → i < 3) ∧ (r 2).audited = ∅ ∧
  (∀ t : Task quad, t = .keygen 0 → ¬ Find.Bad t (Find.totals t (own' t T δ)) ∧ ProgramSure t (own' t T δ)) ∧
  ∀ (N : ℕ) (κ : PrepResult quad), KeyEarlyC T δ r N (fun _ => κ) → ∃ (g : Oracles) (wd : Party quad → Vals),
    (∀ j, wd j ∈ (fixed g drawWideMask).support) ∧ KeyGoes g mkq (hon mkq) (keepC T δ r N (fun _ => κ) wd) (D mkq T δ r N)

theorem quadAlgebra2_of (h : QuadAlgebra3) : QuadAlgebra2 := by
  obtain ⟨T, δ, r, hT, hδ, hn, ha, hv, hl⟩ := h
  refine ⟨T, δ, r, hT, hδ, hn, ha, hv, fun N κ he => ?_⟩
  obtain ⟨g, wd, hwd, hgo⟩ := hl N κ he
  exact ⟨g, wd, ora_law_all g, hwd, hgo⟩
end MoulinHelped.Witness
