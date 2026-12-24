import LedgerRules.GlueRowsToSteps
/-! Row back end, any t: the pair of row n of a glue passes G (the premise sg of Gl.Good), off a collision of the two openings of the row file's word. -/
namespace CompiledCircuits.FrameRows
open TowerField RowChecker Leaf LedgerRules.ChainCircuits LedgerRules.RecursiveRows LedgerRules.Safe
theorem grp_take : ∀ z : List K, (grp (z.take 4))[0]? = (grp z)[0]?
  | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ => rfl
theorem grp_drop : ∀ j (z : List K), (grp (z.drop (4 * j)))[0]? = (grp z)[j]?
  | 0, _ | _ + 1, [] | _ + 1, [_] | _ + 1, [_, _] | _ + 1, [_, _, _] => rfl
  | j + 1, _ :: _ :: _ :: _ :: z => grp_drop j z
theorem row_sg {Lg : Calls} {I : Inst} (hL : ∀ t lf k p q lo hi, Lg t lf k p q lo hi → realC t lf k p q = (lo, hi)) {d alg D G j p L g n i} {y : Gl} (s : y.x.Sat Lg) (k : y.k ≤ 2) (m : y.os[n]? = some i)
    (e : (glueR d alg y.k y.os).checkD I.cv y.x.1.b y.x.1.cap y.ds y.p y.L = true) (c : rowR.checkCL I.cv [G] y.x.1.b y.x.1.cap j false p L [g] = true)
    (f : (p.port.map (·.2)).take 4 = ((y.p.port.map (·.2)).drop (4 * (y.k + 1 + n))).take 4) (nc : NC I.o.H (zero I.o) D) (a : (1033, [y.v.w i, y.v.w (i + 2)]) ∈ D)
    (b : (1033, [(wit L decW y.x.2).w 0, (wit L decW y.x.2).w 1]) ∈ D) : Mets realC [G] ((encW (y.v.w i)).l ++ (encW (y.v.w (i + 2))).l) [fun i => ev y.x.2 (g.2.var i)] := by
  have r := row_met hL s c
  have q := congrArg (·[y.k + 1 + n]?) (glue_ok (sg := fun _ _ => true) (relD hL (glue_nat _ _ _ _) s e) (kn := [_]) fun _ => .head _).2.2
  have t := r.1; rw [List.head?_eq_getElem?, List.getElem?_map, ← grp_take, ← List.map_take, f, List.map_take, List.map_drop, grp_take, grp_drop, ← List.getElem?_map] at t
  have l : ∀ (u v w z : W4), (if y.k < 2 then u :: [v].take y.k else [v, w, z]).length = y.k + 1 := fun _ _ _ _ => match y.k, k with | 0, _ | 1, _ | 2, _ => rfl
  simp only [t] at q; rw [List.getElem?_append_right (by rw [l]; omega), l, Nat.add_sub_cancel_left, List.getElem?_map, m] at q
  have := List.cons.inj (nc.args a b (Option.some.inj q).symm).2
  rw [this.1, (List.cons.inj this.2).1]; exact r.2
#print axioms row_sg
end CompiledCircuits.FrameRows
