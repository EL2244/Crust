import Refine.Pingo.Statement.Plays
import Refine.Pingo.Statement.Joined
/-! # The code's own draws beside the model's programs -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
variable {Γ : Family}
namespace World
variable (W : World Γ)

/-- W with no draw. Agree then asks nothing of draws. -/
def resting : World Γ := { W with O := { W.O with fix _ _ := none }, drew _ _ := False, kept _ _ := False }
/-- W with the draws of Statement.Joined, joined to the direction, radius and latent that the model's programs hold. vec gives the
vectors of a string, and S the shape of a turn. -/
def onPrograms (vec : Γ.tw.W → Squares.Vectors) (S : ℕ → Pingo.Shaped) : World Γ :=
  let O := own W.O Γ.row (fun w => vec (W.toW w)) S W.key.1.2
  let values (l : List I128) (t : Fin 257) : ℤ := (l[t.val]!).val
  { W with
    O
    drew x h := (∃ f i j, O.fix f i = some (x, j)) ∧ HEq h (values x.direction.val, (0 : ℤ), (0 : Fin 257 → ℤ))
    kept l h := ∃ hat : Fin 257 → ℤ, HEq h (hat, l.rho.val, values l.g.val) }
end World

/-- If the draws of the family are the model's programs, rotations hold the vectors of their strings, and the shape of each own turn
is that of its part, then the draws of Statement.Joined meet the premise Agree wherever the rest of it holds. -/
def AtPrograms : Prop := ∀ [Ext], Words64 → ∀ (Γ : Family) (W : World Γ) D vec (S : ℕ → Shaped),
  Γ.draws = Scores.programs Γ.row D Γ.tw vec → W.resting.Agree →
  (∀ tr b k p, ∀ w ∈ W.O.twist tr b k p, w.shift.val < 2 ^ 32 ∧ IsRotation w.rotation (vec (W.toW w))) →
  (∀ n, Γ.Active n W.K.j → let x := W.part (W.L.team n)
    S (n % Γ.turns) = ⟨D, Scores.scaledRest D x, Scores.inv x.kappa, Scores.phi Γ.row D (Scores.scaledRest D x) x.kappa⟩) →
  (W.onPrograms vec S).Agree

end Refine.Pingo
