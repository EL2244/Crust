import Refine.Glaze.Statement.ShapeMet
import Refine.Glaze.Witness.Shape
import Refine.Glaze.Witness.Listed
import Refine.Glaze.Proof.Shape.Loaded
import Refine.Glaze.Proof.Listed.Load
/-! # A loaded key in a group on its row -/
noncomputable section
namespace Refine.Glaze.Play
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze Classical
open Witness

theorem loadedMet : LoadedMet := by
  intro hw r hr L hL
  have hS : Shapes := shapes ⟨Glaze.Start.computes, Glaze.Start.sharp⟩
  obtain ⟨G, A, file, K₀, w⟩ := listing hw r hr L hL
  obtain ⟨rfl, -⟩ := w.row
  let X : glaze.Ext := zeros
  have m : MadeListed G A L file := { w.made with }
  have pr : Proves G.proof prover := { proves G.proof with }
  obtain ⟨l, e, d, y, ap, made, n, nm, ed, stamp, sh, v⟩ := entry_met G.row hr K₀.group
  obtain rfl : d = G.derived := by have := m.derived; rw [ed] at this; simpa only [Result.ok.injEq] using this
  obtain ⟨K, h1, h2, h3, h4, h5, h6, ⟨P, -⟩, h7⟩ := loaded_of hS Listed.claim.2.1 Listed.claim.2.2.1 Listed.claim.2.2.2.2.2 K₀.group l e
    G.row _ y hw hr n nm ed stamp sh v
  have D := Wide.rowsHold.1 G.row hr
  rw [ed, spec_ok] at D
  have e0 : bytes K₀.group.val = digest cshake "glaze/pool-group" [(setting G).pk] := by simpa only [keyOf, own] using w.fits.1
  have fits := h7 G (ownWith G A L K prover (file.map fun b => Centred.decode (bytes b.val))) rfl rfl (by simpa only [ownWith, own] using e0)
    w.fits.2.2.2.2.2.2.2.2.2.2.2.2.1
  have same : K.group = K₀.group := Std.Array.ext _ _ (bytes_injective (by
    rw [e0]; simpa only [keyOf, ownWith, own] using fits.1))
  have kept : K.id = e.id ∧ K.pairs = e.pairs ∧ K.set = e.set ∧ K.scale = e.scale := by
    have a := (Listed.claim.2.2.2.2.2 K₀.group l e hw).2 _ _ hr n nm ed
    split at a
    · obtain ⟨κ, eκ, a⟩ := a
      obtain rfl : κ = K.tested.kappa := by
        have e : ip κ = ip K.tested.kappa := eκ.trans h3.symm
        refine Std.Array.ext _ _ (List.ext_getElem (by simp) fun i h1 h2 => IScalar.eq_of_val_eq ?_)
        have hi : i < 256 := by simpa using h1
        have := (ip_get κ i hi).symm.trans ((congrArg (fun v : Fips204.R => v[i]) e).trans (ip_get K.tested.kappa i hi))
        rwa [getElem!_pos κ.val i h1, getElem!_pos K.tested.kappa.val i h2] at this
      obtain ⟨T, c, -⟩ := spec_imp_exists (hS _ _ _ _ _ hw P)
      rw [h1, c, bind_tc_ok] at a
      have a := core.result.Result.Ok.inj (Result.ok.injEq .. ▸ a)
      rw [a]; exact ⟨rfl, rfl, rfl, rfl⟩
    · rw [h1] at a; simp at a
  have sound : (keyOf K).Sound (setting G) := ⟨by simp only [keyOf, setting, kept.2.2.2]; exact nm.2.2.2.2.2.1,
    decide_eq_true (by rw [kept.1, kept.2.1, kept.2.2.1]; exact ap)⟩
  refine ⟨X, G, A, file, l, e, K, prover, rfl, m, w.file, made, same ▸ h1, ⟨y, by rw [h4.copied.1, h3]; exact v⟩, fits, sound,
    (joinedListed G A L file K prover hw m).2 ⟨fun x hx => ?_, h5⟩ ?_ pr⟩
  · simp only [keyOf, List.mem_map, h2] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    exact sh.1 y hy
  · have : (setting G).l = (Listed.rowOf G.derived).l ∧ (setting G).k = (Listed.rowOf G.derived).k := by
      simp [setting, Listed.rowOf, KeyCheck.rowOf, D.1.format.1]
    rw [this.1, this.2]; exact h6

end Refine.Glaze.Play
