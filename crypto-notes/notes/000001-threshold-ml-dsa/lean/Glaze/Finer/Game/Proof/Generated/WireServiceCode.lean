import Glaze.Finer.Game.Proof.Generated.WireServiceTools
-- A copy of `Glaze.Game.Proof.Generated.WireServiceCode` for cells of 11 bits and more signers.
/-! # A step uses the listed keys alone, and enrols none -/
noncomputable section
namespace Glaze.Game.Generated.WireService
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
open Gyre.Links (Primitives closed Nil)
variable {Γ : Setting} {π : Suite Γ.ρ} (test : Pair → Prop) (keys : Party Γ.ρ → π.sig.PK × π.kem.EK)

/-- The call enrols no key, and it names the listed key of the party that it names. -/
def Fits : (Hash₆ Γ ⊕ Ask₆ π) ⊕ Crypt π → Prop
  | .inl (.inr (.enrol ..)) => False
  | .inr (.verify l vk _ _) => vk = (keys l).1
  | .inr (.encaps _ l ek) => ek = (keys l).2
  | _ => True
theorem answering_fits (i es sigs y w) : Only (Fits keys) (answering i keys es sigs y w) := by
  have ora (z) : Only (Fits keys) (ora₆ (π := π) z) := Only.call trivial
  have key {c : Prop} [Decidable c] (z z' : Party Γ.ρ × Party Γ.ρ × Shared32 × Shared32) (v) : Only (Fits keys)
      (if c then ora₆ (π := π) (.inr (.link v z.1 z.2.1 z.2.2.1 z.2.2.2)) else ora₆ (.inr (.link v z'.1 z'.2.1 z'.2.2.1 z'.2.2.2)) : Code₆ π B32) :=
    .ite (ora _) (ora _)
  rcases y with z | x
  · exact (ora _).map
  cases x with
  | sign x => exact Only.map (Only.call trivial)
  | check l x =>
    refine Only.map ?_
    cases sigs l with
    | none => trivial
    | some s => exact Only.call rfl
  | send v U l s => exact .ite trivial (.bind (key (_, _, _, _) (_, _, _, _) v) fun _ => .bind (ora _) fun _ => trivial)
  | read v U =>
    simp only [answering]
    cases anyOf (Deals · U) with
    | none => trivial
    | some l => exact .ite trivial (.bind (key (_, _, _, _) (_, _, _, _) v) fun _ => .bind (ora _) fun _ => trivial)
  | mask v l => exact .bind (key (_, _, _, _) (_, _, _, _) v) fun _ => (ora _).map
  | coins x y => exact Only.map (Only.call trivial)
/-- A step reads the description first. -/
theorem wired_fits (i run x s) : ∃ body, wired (π := π) test i run x s = ask₆ .describe >>= body ∧ ∀ keys, Only (Fits keys) (body keys) := by
  refine ⟨_, rfl, fun keys => ?_⟩
  have inner (es sigs y z w) : Only (Fits keys) (((scheme₅ Γ test).step i run y () z).serve (answering i keys es sigs) w) :=
    Only.serve (answering_fits keys i es sigs) _ _
  rcases x with t | y
  · cases t with
    | keygen c a =>
      exact .ite (.bind (.each fun l => .ite trivial (Only.map (Only.call rfl))) fun e => (inner ..).map) trivial
    | _ => exact (inner ..).map
  · cases y with
    | next es sigs =>
      refine .ite (.bind (.each fun l => ?_) fun got => .bind (inner ..) fun r => Only.map ?_)
        (.bind (.pure _) fun got => .bind (inner ..) fun r => Only.map ?_)
      · exact .ite (.pure _) (Only.call trivial)
      all_goals exact .ite (inner ..) (.pure _)
    | last sigs =>
      refine .bind (inner ..) fun r => ?_
      dsimp only
      split
      · exact .bind (Only.call trivial) fun _ => trivial
      · trivial
    | session y z => exact (inner ..).map

end Glaze.Game.Generated.WireService
