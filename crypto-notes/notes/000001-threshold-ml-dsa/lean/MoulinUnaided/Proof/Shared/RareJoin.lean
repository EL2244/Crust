import Moulin.Proof.Majority.Keep.Digest
import MoulinUnaided.Proof.Shared.RarePlan
open Moulin.Engine
noncomputable section
namespace MoulinUnaided.Whole.CrsLayer.Fourth
open Classical Finset
open scoped ENNReal
open _root_.Common (avg Near)
open Common.Hop (avg_le_avg)
open Shared.Gauss.Tool.Hyb (avg_add avg_mono avg_le_one avg_const avg_sum avg_map val_le_one)

theorem played_one {G : Setup} {F : Face G} {α τ : Type} {D} (name gate) (K : SeedLayer.Taking F α) (ρ) (k : Supply D G) (π A)
    (S : Coiner G τ) (μ E t) : played name gate K ρ k π A S μ E t ≤ 1 :=
  avg_le_one _ fun _ => val_le_one _ _ (fun _ _ => by split_ifs <;> simp) _ _
end MoulinUnaided.Whole.CrsLayer.Fourth
