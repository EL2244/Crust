import Refine.GlazeNamed.Proof.Own.Rows
import Refine.GlazeNamed.Proof.Game.Base
import Refine.Glaze.Witness.Listed
import Glaze.Centred.Game.Witness.Defs
/-! # A group, a key and an order at each row -/
noncomputable section
namespace Refine.Glaze.Play
open Aeneas Aeneas.Std Aeneas.Std.WP Rust glaze Classical
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting Series Shape

theorem fits_perBlock {κ : Key} {O O' : Outside} {Γ : Setting} (n) (e : O.H = O'.H) : κ.Fits O Γ ↔ κ.Fits O' { Γ with perBlock := n } := by
  simp only [Key.Fits, Key.Serves, e]
theorem ownMet : OwnMet := fun hw σ hσ => by
  obtain ⟨r, hr, pr⟩ := sameRows.2 σ hσ
  obtain ⟨g, A, file, K, w⟩ := Witness.listing hw r hr Argument.level192 (by simp [Argument.levels])
  let _ := Witness.zeros
  obtain ⟨d, -, -, S⟩ := spec_imp_exists (Wide.rowsHold.1 r hr)
  have m := w.made
  have pb : g.row.per_block.val ≤ 2 ^ 10 := by rw [w.row.1]; have := S.sizes.2.2.1; omega
  obtain ⟨-, fn, -, -, -, -, -, -, f0, -⟩ := pr.fields
  have tag : ∃ nm : Option Common.Dig, (setting g).tag = (nm.map (σ.number, ·)).map nameBytes := by
    by_cases c : r.dev0.val = 0
    · have := m.steering
      rw [w.file.2 c] at this
      exact ⟨none, by simp only [setting, this.2]; rfl⟩
    · obtain ⟨n, -, e⟩ := w.tag c
      rw [e, Centred.steeringName, show r.number.val = σ.number by exact_mod_cast fn]
      generalize hx : digest _ _ _ = x
      obtain ⟨y, rfl⟩ := exists_str (n := 64) (b := x) (by rw [← hx, digest]; simp [Mldsa.read])
      exact ⟨some y, rfl⟩
  obtain ⟨nm, tag⟩ := tag
  let Δ := Glaze.Game.Witness.dealer σ fun _ _ => True
  refine ⟨Witness.zeros, { g with per_block := g.row.per_block }, A, file, K, Witness.prover,
    ⟨σ, Δ, Δ.steering, fun r => Heavy.sampler (Δ.row r) 1, fun _ _ _ => (0, 0), ([], []), 0, ∅, .proved 0 0 0 0 0, 0⟩, ⟨0, σ.number, nm, []⟩, rfl,
    ⟨m.row, m.derived, ⟨⟨m.key.1.format, m.key.1.pk, m.key.1.matrix, m.key.1.t1, m.key.1.tr, m.key.1.centre, m.key.1.rho⟩, m.key.2⟩, m.steering,
      m.samplers, m.proof, pb⟩, rfl, (fits_perBlock (Γ := setting g) g.row.per_block.val (.trans (b := cshake) rfl rfl)).1 w.fits, w.row.1 ▸ pr, rfl, ?_, tag⟩
  have : ∀ σ ∈ rows, σ.dev₀ ≠ 0 → σ.ten = false := by decide +kernel
  show (if σ.Centred then _ else _ : JointTest.Rules).ten = σ.ten
  split
  · exact (this σ hσ ‹_›).symm
  · rfl

end Refine.Glaze.Play
