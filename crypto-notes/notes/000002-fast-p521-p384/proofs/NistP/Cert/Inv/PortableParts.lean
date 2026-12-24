import NistP.Cert.Inv.Bridge
import NistP.Inversion.InverseWord
/-!
# Small word functions, unfolded
-/
namespace NistP.Cert.Inv
open Isa NistP.Inversion

variable {F : Calls}

theorem ext_bit0 (a : W) : a.ext 0 1 = a &&& 1 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, show (1 : W).toNat = 1 from rfl, Nat.and_one_is_mod]
  simp only [W.ext, BitVec.toNat_ofNat, Nat.shiftRight_zero]; omega

/-- Unfolds the value of a small function on a list of words. -/
macro "run_part" p:ident : tactic => `(tactic|
  simp [$p:ident, Fn.eval, Fn.nodes, Stmt.exec, Atom.eval, Op.eval, List.range, List.range.loop])

theorem callFn_eval {f k : Nat} {x : List W} (hx : x.length = k) (hy : (F.fn f x).length = k) :
    (callFn f k).eval F x = F.fn f x := by
  have w : wfBody k [Stmt.app f (nodesTo 0 k) k] = true := by
    simp [wfBody, Stmt.atoms, nodesTo, Atom.lt]
  have s := ((callFn f k).nodes_sat F x w).1
  have e : (nodesTo 0 k).map (·.eval ((callFn f k).nodes F.fn x)) = x := by
    rw [← range_map_getD hx, nodesTo, List.map_map]
    apply List.map_congr_left
    intro i hi
    simp only [Function.comp, Atom.eval, Nat.zero_add]
    rw [(callFn f k).nodes_in F _ i (by simpa [callFn] using hi), range_map_getD hx]
  rw [← range_map_getD hy]
  simp only [Fn.eval, callFn, nodesTo, List.map_map]
  apply List.map_congr_left
  intro i hi
  have := s i (by simpa using hi)
  rw [e] at this
  exact this

end NistP.Cert.Inv
