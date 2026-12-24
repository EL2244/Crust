import Graupel.Proof.CommitVia
import Graupel.Statement.Reductions.Ciphertexts
open Graupel.Proof.Commit
noncomputable section
namespace Graupel.Proof.Up
open Classical Finset Function Graupel.Proof.Games Common
open Common (Layer onBelow Nothing)
open Common.Hop (Weigh)
open Graupel.Proof.Sign (Engine Top Caps)
variable {Z : Type} {V : Z → Type}

section
variable {G : Commit.Setup} (s : State G) {c : Z → Bool}
theorem calls_lot (first h st b) : Law.Calls c (s.lot first h st b : Prog Z V _) 0 := by
  by_cases ok : s.stage h = .new ∧ G.kind st = h.1
  · rw [lot_new ok.1 ok.2]; exact fun _ _ _ _ => trivial
  · rw [lot_no ok]; trivial
theorem calls_opens (h x) : Law.Calls c (s.opens h x : Prog Z V _) 0 := by
  unfold State.opens; split
  exacts [fun _ _ => trivial, trivial]
theorem calls_test {cell : Cell G → Prog Z V (Value G)} (h : ∀ k, Law.Calls c (cell k) 0) (g st y n) :
    Law.Calls c (s.test cell g st y n) 0 := by
  unfold State.test State.read; split_ifs
  · trivial
  · refine Law.calls_map.2 ?_
    cases s.place st n
    exacts [trivial, h _]
end

end Graupel.Proof.Up
