import Gyre.Async.Proof.Signing.Check
import Gyre.Async.Statement.Game.Calls
open Common
noncomputable section
namespace Gyre.Async.Base
open Gyre.Async.Arith Gyre.Async.Arith.Forms Gyre.Async.Join Gyre.Async.Whole Classical
variable {L : Type} [Field L] [Algebra Fq L]
variable {s : Sid ℕ (V L)}

omit [Field L] [Algebra Fq L] in
theorem committee_out {o : Out ℕ (V L)} (h : s.out = some o) : s.committee = o.body.committee := by
  obtain ⟨hd, _ | ⟨x, rest⟩⟩ := s
  · cases h
  · obtain rfl := Option.some.inj h
    rfl
theorem draw_part (p : Setup L) (o : V L) (st : Step) (v : ℕ) {d : V L} (hd : d ∈ Set.range (algebraMap Fq (V L))) :
    p.draw (o + d) (.part st v) = p.draw o (.part st v) + d := by
  obtain ⟨a, rfl⟩ := hd
  show algebraMap Fq (V L) (p.sc (o 0 + algebraMap Fq L a)) = algebraMap Fq (V L) (p.sc (o 0)) + _
  rw [map_add, map_add, sc_alg]
end Gyre.Async.Base
