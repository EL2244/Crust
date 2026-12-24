import Refine.Frazil.Proof.Draw.Base
/-! # Lengths and ranges of what is drawn -/
noncomputable section
namespace Refine.Frazil.Draw
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil Refine.SeedEngine Classical
open frazil.profile (Profile)
open frazil.items (Order)
open _root_.MoulinTables.Two (scaled near)
open Refine.SeedEngine.Large (P room IsP pointP)
open Refine.Mldsa (read)

theorem residues_sized {ty : UScalarTy} {M n : ℕ} (hM : 0 < M) {l : List (UScalar ty)} {f : ℕ → ZMod M} (h : nats l = residues n f) :
    Sized n M l := by
  haveI : NeZero M := ⟨by omega⟩
  refine ⟨by simpa [residues] using congrArg List.length h, fun x hx => ?_⟩
  have : x.val ∈ residues n f := h ▸ List.mem_map.2 ⟨x, hx, rfl⟩
  obtain ⟨i, -, e⟩ := List.mem_map.1 this
  exact e ▸ ZMod.val_lt _
theorem planes_length {m n : ℕ} (count : ℕ) (x : ℕ → GR m n) : (planes count x).length = m * count := by
  simp [planes, List.length_flatMap]

end Refine.Frazil.Draw
