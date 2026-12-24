import Graupel.Flat.Statement.Seeded
import Graupel.KeySeed.Proof
/-! # Flat Graupel: the game starts from the dealer's keys -/
noncomputable section
namespace Graupel.Flat
open Common Common.Threshold Graupel.KeySeed
variable {E : Evaluator} (F : Primitives E) (T N : ℕ)
theorem deal_eq : deal F T N = Graupel.keyGen.via dealerCalls >>= dealFrom F T N := by
  simp only [deal, keyGen, Graupel.keyGen, LawfulMonad.bind_assoc, bind_map_left]
  rfl
theorem keyed_eq {τ : Types} {O α : Type} {RO : O → Type} {S : Scheme τ O RO} (M : Model S) (ν up rest)
    (e : S.setup = Graupel.keyGen.via up >>= rest) (C) (win : Goal S α) (A) :
    (ofModel M ν up rest C win).chance A = M.adv (.random ν) C win A := by
  simp only [Keyed.chance, ofModel, Model.adv, Model.game, Model.play, e, LawfulMonad.bind_assoc, bind_map_left]
theorem seeded_of (u : Unforgeable) : Seeded := fun E F T N C A qS D hq => by
  intro B
  have e (win) : (keyedGame F T N C win).chance B = (model F T N).adv (.random Oracle.dist) C win B :=
    keyed_eq _ _ _ _ (deal_eq F T N) _ _ _
  have l (win) := ((transfer _ _ _ _ _ _ (keyedGame F T N C win) A).1 qS D hq).trans (add_le_add (e win).le le_rfl)
  exact ⟨fun win => ⟨e win, l win⟩, fun ε qH M tn most few pos right caps =>
    (l _).trans (add_le_add (u E F T N C ε B qH M tn most few pos right caps) le_rfl)⟩
end Graupel.Flat
