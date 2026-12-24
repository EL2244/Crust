import Graupel.Proof.CommitGuard
import Graupel.Proof.WholeWideJoinDefs
open Graupel.Proof.Commit
noncomputable section
namespace Graupel.Proof.Whole.Wide.Ground
open Classical Finset Function Common Graupel.Proof.Up
open Graupel.Proof.Games
open Common.Hop (val)
open Graupel.Proof.Sign (Engine Top Caps)
open scoped ENNReal
variable {E : Engine} {C : Caps} {ℓ ℓ' : State (seals C E)}
  {st st' : Stem} {c c' : Dig} {h : Handle (seals C E)}

theorem firm_opened (a : Apart ℓ) {y} (e : ℓ.stage h = .opened st (c, y)) : Firm ℓ st c :=
  ⟨fun ⟨h', u⟩ => by obtain rfl := a.2 h h' c (by rw [e]; rfl) (by rw [u]; rfl); simp [e] at u, .inr ⟨h, y, e⟩⟩

end Graupel.Proof.Whole.Wide.Ground
