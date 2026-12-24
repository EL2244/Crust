import Refine.Glaze.Statement.Crate
import Refine.Glaze.Witness.Controls
import Refine.Glaze.Witness.Game
/-! # A group with the game's key, matrix and low part -/
noncomputable section
namespace Refine.Glaze.Play
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze Classical Witness

def six : alloc.vec.Vec Ints := .from (.replicate 6 none256) (by have := big; simp; omega)
theorem six_val : six.val = .replicate 6 none256 := by simp [six]
theorem six_low : six.val.map ip = (Fips204.ofVec (Common.low (0 : Common.Vec 6 Common.Fq))).toList := by
  have l0 : Common.low (0 : Common.Vec 6 Common.Fq) = fun _ => 0 := funext fun i => by
    show Common.modpm (0 : Common.Fq).val 8192 = 0
    rw [ZMod.val_zero]; decide
  have z : (Vector.ofFn fun _ : Fin 256 => (0 : ℤ)) = Vector.replicate 256 0 := Vector.ext fun i hi => by simp
  rw [l0, six_val, List.map_replicate, ip_none, Fips204.ofVec, Vector.toList_ofFn, z, List.ofFn_const]
theorem fits_blocks {κ : Key} {O O' : Outside} {Γ : Setting} (n) (e : O.H = O'.H) : κ.Fits O Γ ↔ κ.Fits O' { Γ with perBlock := n } := by
  simp only [Key.Fits, Key.Serves, e]
theorem fits_of {g g' : session.Group} {A A' L K Z} (e : ∀ n, { setting g with perBlock := n } = { setting g' with perBlock := n })
    (h : (keyOf K).Fits (own g A L K Z) (setting g)) : (keyOf K).Fits (own g' A' L K Z) (setting g') := by
  have a := (fits_blocks (O' := own g' A' L K Z) 0 (.trans (b := cshake) rfl rfl)).1 h
  rw [e] at a
  exact (fits_blocks 0 rfl).2 a

theorem steerMet : SteerMet := by
  intro a ea r hr f
  have row : IsRow r := .inl ⟨a, ea, hr⟩
  obtain ⟨g, A, K, w, sc, -, ⟨-, ap⟩, pk, -⟩ := plain r row Argument.level192 (by simp [Argument.levels])
  let _ := Witness.zeros
  obtain ⟨d, ed, D, S⟩ := spec_imp_exists (rowsHold.1 r row)
  have m := w.made
  have pb : g.row.per_block.val ≤ 2 ^ 10 := by rw [w.row.1]; have := S.sizes.2.2.1; omega
  have gr := w.row.1
  have gf : g.row.format = .MlDsa65 := by rw [gr, f]
  have t0 : (Mldsa.par (setOf g.row.format)).k ≤ six.length ∧ ∀ x ∈ six.val, Refine.Glaze.Small 40 (ip x) :=
    ⟨by show _ ≤ six.val.length; rw [gf, six_val]; decide, fun x hx => by
      rw [six_val] at hx
      rw [(List.mem_replicate.1 hx).2]; exact small_none _⟩
  have cell : 0 ≤ g.derived.cell.val ∧ g.derived.cell.val < 2 ^ 14 := by
    rcases m.cell with ⟨c, -⟩ | ⟨c, -⟩ <;> rw [c] <;> decide
  have sz := S.sizes
  obtain ⟨T, eT, -⟩ := spec_imp_exists (steers_at { g.public with t0 := six } g.row.format m.key.1.format A g.row.dev2 g.derived.cell m.key.1.matrix t0
    ⟨by rw [gr]; omega, by rw [gr]; omega⟩ cell)
  rw [f] at pk
  let g' : session.Group := { g with per_block := g.row.per_block, «public» := { g.public with t0 := six }, steering := T }
  have pub : PublicIs g' A := ⟨m.key.1.format, m.key.1.pk, m.key.1.matrix, m.key.1.t1, m.key.1.tr, m.key.1.centre, m.key.1.rho⟩
  have made : Made g' A Argument.level192 := ⟨m.row, m.derived, ⟨pub, t0⟩, eT, m.samplers, m.proof, pb, m.plain⟩
  have fit : (keyOf K).Fits (own g' A Argument.level192 K Witness.prover) (setting g') := fits_of (g := g) (g' := g') (fun _ => rfl) w.fits
  have pk' : (setting g').pk = _ := pk
  exact ⟨Witness.zeros, g', A, K, Witness.prover, gr, made, rfl, fit, fun h => ⟨sc.trans (scale_one (g := g') (gr ▸ h)).symm, ap⟩, fun A' _ =>
    ⟨((0, fun r s x => (Fips204.intt (A'[r])[s])[x]), 0), pk'.trans (zero_key _), fun _ _ _ => rfl, six_low⟩⟩

end Refine.Glaze.Play
