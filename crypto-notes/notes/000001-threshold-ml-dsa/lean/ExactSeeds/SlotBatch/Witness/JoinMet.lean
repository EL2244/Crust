import ExactSeeds.SlotBatch.Witness.JoinSession
import ExactSeeds.SlotBatch.Witness.KeyMet
/-! # All premises on key generation, batches and runs can be met at once, among 25 holders on nine slots -/
noncomputable section
namespace ExactSeeds.SlotBatch.Witness.Join
open Classical Finset Function Common Joined
open SlotRuns (Engine Rg Wire)
open Prep.Key
open scoped BigOperators ENNReal

variable (κ : Eight) (lever brief again : Bool) (expandA : Rho → Mat)
/-- Key generation gives out the sharings that the holders keep, and no others. -/
def given (s : ExactSeeds.Prep.Ring) (x : Fin 2816) (t : Fin 9) : Prop :=
  ∃ c w, Setup.ring c = s ∧ Suite.address c w = some x ∧ keyed lever c w t
/-- Key generation and batches among the 25 holders. -/
def suite : Suite (profile lever) (engine κ lever brief) where
  K := Wide.design κ expandA again
  X := Wide.profile κ expandA again (given lever)
  π := Wide.picker κ expandA again (given lever)
  holder := .refl _
  slot := .refl _
  J := setup κ lever brief
  keyed := keyed lever
theorem suite_fits : (suite κ lever brief again expandA).Fits expandA κ.C (Engine.least brief) where
  design := Wide.design_ok ..
  matrix := rfl
  sets := ⟨rfl, (map_refl (s := κ.C)).symm, (map_refl (s := κ.plus.1)).symm⟩
  points _ := ⟨rfl, rfl⟩
  stands _ := ⟨rfl, rfl⟩
  keyed := ⟨fun _ => rfl, fun x z h c w s k o a => by
    cases h
    refine Wide.out_ne κ expandA again (given lever) ?_ ⟨c, w, rfl, a, k⟩
    cases c
    exacts [by cases w <;> exact k.elim, nofun, nofun]⟩
  rings := ⟨(by decide : 2 ≤ 25), ⟨.two, mem_univ _⟩, Subset.rfl, (engine_fits κ lever brief).size.1, fun c hc => (least_le brief).trans
    (SeedEngine.Proof.least_paired (Wide.paired κ expandA again) (Wide.rings κ expandA again (given lever)) c hc)⟩
  programs x z h :=
    let ⟨a, b, c, d⟩ := (Wide.serves κ expandA again (given lever)).each x z h
    ⟨a, b, c, d, by cases h; exact ⟨rfl, rfl⟩⟩
/-- **The suite meets all premises.** -/
theorem suite_met : (suite κ lever brief again expandA).Met expandA κ.C lever brief again where
  fits := suite_fits ..
  rings := ⟨Wide.paired .., Wide.rings .., (by decide : 25 ≤ 2 ^ 32)⟩
  counts := ⟨rfl, rfl, rfl, (Wide.places_le κ expandA again).trans (by decide)⟩
  inputs := ⟨fun ν => ⟨ν, _, rfl, rfl⟩, fun x z h => by
    cases h
    exact ⟨Wide.last_le .., fun _ f => f rfl, fun _ => Framed.framed_packed _ _ _⟩⟩
  plan := ⟨_, Wide.plan_fits κ expandA again (given lever)⟩
  family := ⟨fun B => by rw [show B.map (suite κ lever brief again expandA).holder.toEmbedding = B from map_refl]; rfl, fun A B => by
    rw [show B.map (((suite κ lever brief again expandA).J A).holder.symm.trans
      (suite κ lever brief again expandA).holder).toEmbedding = B from map_refl]
    rfl⟩
  batches := setup_met κ lever brief

theorem keysMet : KeysMet := fun lever brief again => ⟨profile lever, wide lever, fun expandA C few => by
  obtain ⟨U, sub, card⟩ := exists_superset_card_eq (s := C) (n := 8) few (by decide : 8 ≤ Fintype.card (Fin 25))
  exact ⟨_, suite ⟨C, ⟨U, card⟩, sub⟩ lever brief again expandA, runs_met .., suite_met ..⟩⟩
end ExactSeeds.SlotBatch.Witness.Join
