import Aggregate.Circuit.Statement.Sponge

open Aggregate.Circuit.Compact

namespace Aggregate.Circuit.Rounds.Circ

theorem padL_length (lanes : List WordExpr) (len : ℕ) (h : lanes.length ≤ (len / 136 + 1) * 17) :
    (padL lanes len).length = (len / 136 + 1) * 17 := by
  simp only [padL, List.length_set, List.length_append, List.length_replicate]
  omega

theorem spongeUnits_length (tl u0 : ℕ) (lanes : List WordExpr) :
    (spongeUnits tl u0 lanes).length = lanes.length / 17 := by simp [spongeUnits]

theorem linStep_length (e : WordExpr) (n : ℕ) (l : List AndW) (at_ : ℕ) :
    (linStep e n l at_).1.length ≤ l.length + 1 := by
  simp only [linStep, List.length_set]
  split_ifs <;> simp

theorem linearAux_length (e : WordExpr) (n : ℕ) (l : List AndW) (at_ : ℕ) :
    (linearAux e n l at_).length ≤ l.length + (n - at_) := by
  fun_induction linearAux e n l at_ with
  | case1 l at_ h ih =>
    have := linStep_length e n l at_
    have := linStep_advances e n l at_ h
    omega
  | case2 => omega

theorem linear_length (l : List AndW) (e : WordExpr) (n : ℕ) : (linear l e n).length ≤ l.length + (n + 1) :=
  (linearAux_length e n l 0).trans (by omega)

end Aggregate.Circuit.Rounds.Circ
