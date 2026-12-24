import NistP.Formulas.Shipped.LadderDouble4m4s
import NistP.Formulas.Shipped.LadderDoubleLast3m3s
import NistP.Formulas.Shipped.LadderAdd10m3s
import NistP.Formulas.Shipped.LadderStart1m1s
/-!
# The ladder with a tangent that lags

The method keeps the state `[X, N, Z, L]` as `[X, N, Z, a, D]`, where `L = a N + D`, and a doubling makes `L` first.  With `seven` it takes
seven multiplications, as `2 L S + G ^ 2 = (G + S - L) (G - S + L) + L ^ 2 + S ^ 2`.  Without it, an addition makes `Z ^ 3 u` as `(Z u) Z ^ 2`.
-/
namespace NistP.Portable
open NistP.Formulas

/-- `L, G, Z', V, L ^ 2, X', S, S ^ 2, N'` -/
def lagLines (seven : Bool) : List Expr :=
  [.add (.mul (.var 3) (.var 1)) (.var 4), .sq (.var 1), .mul (.var 2) (.var 1), .neg (.mul (.var 0) (.var 6))] ++
  if seven then
    [.sq (.var 5), .add (.var 9) (.smul 2 (.var 8)), .add (.var 10) (.var 8), .sq (.var 11),
     .add (.add (.mul (.sub (.add (.var 6) (.var 11)) (.var 5)) (.add (.sub (.var 6) (.var 11)) (.var 5))) (.var 9)) (.var 12)]
  else
    [.const 0, .add (.sq (.var 5)) (.smul 2 (.var 8)), .add (.var 10) (.var 8), .sq (.var 11),
     .add (.smul 2 (.mul (.var 5) (.var 11))) (.sq (.var 6))]

def dblP (seven : Bool) : Slp := ⟨5, lagLines seven, [10, 13, 7, 5, 12]⟩
def lastP (seven : Bool) : Slp := ⟨5, lagLines seven, [10, 13, 7]⟩
def addP (seven : Bool) : Slp :=
  let l := ladder_add_10m3s.prog.lines.take 12
  ⟨6, (if seven then l else (l.set 2 (.mul (.var 2) (.var 4))).set 4 (.sub (.mul (.var 8) (.var 6)) (.var 1))) ++
    [.mul (.var 16) (.sub (.var 16) (.var 12))], [14, 17, 15, 13, 18]⟩

/-- The rows of the first state after `Z`. -/
def tangentP : Slp := ⟨2, ladder_start_1m1s.prog.lines ++ [.const 0], [4, 3]⟩

variable {F : Type} [CommRing F] {seven : Bool} {s t : List F}

/-- The rows `s` stand for the state `t`. -/
def Stands (s t : List F) : Prop := ∃ X N Z a D, s = [X, N, Z, a, D] ∧ t = [X, N, Z, a * N + D]

theorem Stands.dbl (h : Stands s t) : Stands ((dblP seven).eval s) (ladder_double_4m4s.prog.eval t) := by
  obtain ⟨X, N, Z, a, D, rfl, rfl⟩ := h
  cases seven <;> refine ⟨_, _, _, _, _, rfl, ?_⟩ <;>
    simp only [dblP, lagLines, ladder_double_4m4s.prog, Slp.eval, Slp.runLines, Expr.eval, List.cons_append, List.nil_append, List.map_cons,
      List.map_nil, List.getD_cons_succ, List.getD_cons_zero, Int.cast_ofNat, List.cons.injEq, Bool.false_eq_true, if_true, if_false, true_and,
      and_true] <;> generalize a * N + D = L
  · ring
  · constructor <;> ring

theorem Stands.iter (h : Stands s t) : ∀ k, Stands ((dblP seven).eval^[k] s) (ladder_double_4m4s.prog.eval^[k] t)
  | 0 => h
  | k + 1 => by rw [Function.iterate_succ_apply', Function.iterate_succ_apply']; exact (h.iter k).dbl

theorem Stands.take (h : Stands s t) : s.take 3 = t.take 3 := by
  obtain ⟨X, N, Z, a, D, rfl, rfl⟩ := h
  rfl

theorem Stands.last (h : Stands s t) : (lastP seven).eval s = ladder_double_last_3m3s.prog.eval t := by
  have := (h.dbl (seven := seven)).take
  obtain ⟨X, N, Z, a, D, rfl, rfl⟩ := h
  exact this

theorem Stands.add : ∀ {l : List F}, l.length = 6 → Stands ((addP seven).eval l) (ladder_add_10m3s.prog.eval l)
  | [X, N, Z, x, u, h], _ => by
    cases seven <;>
      simp only [addP, ladder_add_10m3s.prog, Slp.eval, Slp.runLines, Expr.eval, List.take, List.set, List.cons_append, List.nil_append,
        List.map_cons, List.map_nil, List.getD_cons_succ, List.getD_cons_zero, Bool.false_eq_true, if_true, if_false]
    · rw [show Z * u * (Z * Z) = Z * (Z * Z) * u by ring]
      exact ⟨_, _, _, _, _, rfl, by rw [add_comm (_ * _) (_ * (_ - _))]⟩
    · exact ⟨_, _, _, _, _, rfl, by rw [add_comm (_ * _) (_ * (_ - _))]⟩

theorem Stands.first (X N Z x f : F) : Stands (X :: N :: Z :: tangentP.eval [x, f]) (X :: N :: Z :: ladder_start_1m1s.prog.eval [x, f]) :=
  ⟨X, N, Z, _, _, rfl, congrArg (fun x => [_, _, _, x])
    ((congrArg (· + _) ((congrArg (· * N) Int.cast_zero).trans (zero_mul N))).trans (zero_add _)).symm⟩

theorem Stands.length (h : Stands s t) : s.length = 5 := by
  obtain ⟨X, N, Z, a, D, rfl, rfl⟩ := h
  rfl

end NistP.Portable
