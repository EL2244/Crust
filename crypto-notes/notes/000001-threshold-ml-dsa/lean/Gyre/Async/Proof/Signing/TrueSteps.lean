import Gyre.Async.Statement.Game.Values
import Gyre.Async.Statement.Model.Knowledge
open Common
noncomputable section
namespace Gyre.Async.Base
open Gyre.Async.Arith Gyre.Async.Arith.Forms Gyre.Async.Join Classical
variable {L : Type} [Field L] [Algebra Fq L]

variable {s : Sid ℕ (V L)}

variable {c : Ctx Fq (V L) ℕ} {D : Stmts ℕ (V L)}
abbrev trueW (c : Ctx Fq (V L) ℕ) (s : Sid ℕ (V L)) (D : Stmts ℕ (V L)) : Wire → V L :=
  c.wires .none s ⟨[D], [], none, []⟩ (c.truePt s 0)
theorem shape_of {pub : Pub ℕ (V L)} (h : pub.deals = [D]) : c.shapeOn .none s pub = c.shape .none s 1 D := by
  simp [Ctx.shapeOn, Ctx.shapes, Shape.first, h]
theorem wires_of {pub : Pub ℕ (V L)} (h : pub.deals = [D]) : c.wires .none s pub (c.truePt s 0) = trueW c s D := by
  simp only [Ctx.wires, h]
theorem first_true : onFirst (trueW c s D) = trueW c s D := by
  simp only [trueW, Ctx.wires]
  rw [Values.wire_first]
  rfl
end Gyre.Async.Base
