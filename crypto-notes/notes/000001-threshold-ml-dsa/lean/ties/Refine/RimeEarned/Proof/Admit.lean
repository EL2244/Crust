import Refine.RimeEarned.Proof.Admit.Top
import Refine.RimeEarned.Proof.Params
/-! # Admission -/
noncomputable section
namespace Refine.RimeEarned
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime_earned rime_earned.capped RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly Red AllRed rq ri si vq IsMatrix)
open Rime (ascii xorBytes)
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns} {x : params.Row} {ρ : Row} {gx : group.Group} {g : Group}
open Adm
theorem admit_returns (h : IsRow x ρ) : ∃ y, admit.Admit.new x = ok y := let ⟨y, e, _⟩ := spec_imp_exists (new_spec h); ⟨y, e⟩
theorem admits_spec (h : IsGroup gx g) (s : Array U32 128#usize) {z u I} (hs : NatsAre 128 s.val (Spec z)) (hz : Passes g.ρ z)
    (hu : IsPlaces g.ρ u I) : admit.Admit.admits gx.admit gx.tables s u ⦃ r => (r = true ↔ Admits g.ρ I z) ⦄ := by
  obtain ⟨-, -, -, hT, hA, -⟩ := h.tables
  obtain ⟨y, e, hy⟩ := spec_imp_exists (new_spec h.row)
  obtain rfl : y = gx.admit := by rw [hA, ok.injEq] at e; exact e.symm
  exact admits_row h.row.1 hy hT s hs (fun t ht => (hz.2 t ht).trans h.row.sizes.pick.2.2.2.2.1.le) hu
end Refine.RimeEarned
