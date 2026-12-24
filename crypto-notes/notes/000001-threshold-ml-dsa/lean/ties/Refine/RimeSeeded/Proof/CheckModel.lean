import Refine.RimeSeeded.Proof.Links
/-! # Check at fixed functions -/
noncomputable section
namespace Rime.Tie.Seeded
attribute [local instance] flagsForm
open Classical Common
variable {φ : Fns} {ρ : Estimates.Row} {κ : Tie.Caps ρ.n} (O : Oracles (ρ := ρ.toRow) φ κ) {δ : Type} (v : δ)
variable (p : Description (G φ κ)) (r : RecoveryData (G φ κ))
def gidAt : Dig := hk O (.group (Seeded.pid O p) r.view (hk O (.publicValues r.publicValues)))
def Certified (j : Party (G φ κ)) : Prop := φ.verify (p.keys j) (context "certify")
  (hk O (.certify (gidAt O p r) (number j) (r.certifications j).1)).bytes (r.certifications j).2 = true
theorem run_check {b : Bytes} (h : IsRecord p b r) : run O v (check p r) =
    if ∀ j, Certified O p r j then some (groupOf O (gidAt O p r) r.publicValues) else none := by
  unfold Estimates.Repair.check
  simp only [run_bind, run_H, run_expandA, Option.bind_some, run_test, run_pure, run_all, Rime.Tie.ite_some_iff]
  rw [if_pos h.1, Option.bind_some, Rime.Tie.ite_bind]
  exact if_congr ⟨fun k j => k j (List.mem_finRange j), fun k j _ => k j⟩ rfl rfl
theorem HoldsKey.gid {O : Oracles (ρ := ρ.toRow) φ κ} {p x gid P} (h : HoldsKey O p x gid P) : dig x.gid = gid := h.group.gid
end Rime.Tie.Seeded
