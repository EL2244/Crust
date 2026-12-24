import Gyre.Async.Statement.Game.Run
open Gyre.Async.Game Common
noncomputable section
namespace Gyre.Async.Hashed.Doom.Ground
open Gyre.Async.Arith Gyre.Async Gyre.Async.Base Gyre.Async.Game
variable {L : Type} [Field L] [Algebra Fq L] (p : Game.Setup L) (t : Stmts ℕ (V L) → ℕ)
theorem said_tag (H k s η vals) : ∀ j, ({ p with tag := t } : Game.Setup L).said H k s η vals j = p.said H k s η vals j
  | 0 => rfl
  | j + 1 => by
    simp only [Setup.said, said_tag H k s η vals j]
    rfl
theorem base_tag (H k) : ({ p with tag := t } : Game.Setup L).base H k = p.base H k := by
  have e1 (s η vals j) : ({ p with tag := t } : Game.Setup L).step H k s η vals j = p.step H k s η vals j := by
    simp only [Setup.step, said_tag]
    rfl
  have e2 (s η vals j) : ({ p with tag := t } : Game.Setup L).ready H k s η vals j = p.ready H k s η vals j := by
    simp only [Setup.ready, said_tag]
  simp only [Setup.base, Setup.last, Setup.told, e1, e2]
  congr 1
theorem circuit_tag (u H) : ({ p with tag := t } : Game.Setup L).circuit u H = p.circuit u H := by
  have e : ({ p with tag := t } : Game.Setup L).whole u H = p.whole u H := by
    simp only [Setup.whole, base_tag]
    congr 1
  rw [Setup.circuit, e]
  rfl
end Gyre.Async.Hashed.Doom.Ground
