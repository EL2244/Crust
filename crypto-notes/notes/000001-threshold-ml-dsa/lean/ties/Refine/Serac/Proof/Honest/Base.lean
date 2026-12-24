import Refine.Serac.Proof.Honest.Parts
import Refine.NunatakCores.Proof.Honest.Base
/-! # Pads between two honest signers are one -/
noncomputable section
namespace Refine.Serac.Proof.Honest
open Aeneas Aeneas.Std Rust serac Refine.SeedEngine Refine.SeedEngine.Proof Classical
open Refine.NunatakCores (Pads)
open Refine.NunatakCores.Proof.Honest (Paired cancel mem_listed sum_listed sum_others)
open Refine.SeedEngine.Batch (listed)
open Common (Bytes)

theorem _root_.Refine.Serac.Team.paired {g S sh layer} (h : Team g S sh layer) (d : Bytes) :
    Paired S fun j => padsOf (sh j) (layer j) S d := by
  refine ⟨fun j hj => ⟨(h.own j hj).2.1, rfl⟩, fun j hj l hl label i => ?_⟩
  show Pads.tape _ _ _ _ = Pads.tape _ _ _ _
  unfold Pads.tape padsOf
  dsimp only
  rw [(h.own j hj).1, (h.own j hj).2.1, (h.own l hl).1, (h.own l hl).2.1, h.keys j hj l hl, min_comm j l, max_comm j l]

theorem _root_.Refine.Serac.Team.pairTape {g S sh layer} (h : Team g S sh layer) (vw : Bytes) (label : String) {j l : ℕ}
    (hj : j ∈ members S) (hl : l ∈ members S) :
    Refine.Serac.pairTape (sh j) (layer j) vw label l = Refine.Serac.pairTape (sh l) (layer l) vw label j := by
  unfold Refine.Serac.pairTape
  rw [(h.own j hj).1, (h.own j hj).2.1, (h.own l hl).1, (h.own l hl).2.1, h.keys j hj l hl, min_comm j l, max_comm j l]

theorem _root_.Refine.Serac.Team.me {g S sh layer} (h : Team g S sh layer) {j : ℕ} (hj : j ∈ members S) : (sh j).me.val = j :=
  (h.own j hj).2.1
theorem _root_.Refine.Serac.Team.group {g S sh layer} (h : Team g S sh layer) {j : ℕ} (hj : j ∈ members S) : (sh j).group = g :=
  (h.own j hj).1

/-- The sum over the members of O, as a sum over the signers that open: the others give zero. -/
theorem sumOver_eq {R : Type} [AddCommMonoid R] (O : ℕ) (y : ℕ → R) : sumOver O y = ∑ j ∈ members O, y j := rfl

end Refine.Serac.Proof.Honest
