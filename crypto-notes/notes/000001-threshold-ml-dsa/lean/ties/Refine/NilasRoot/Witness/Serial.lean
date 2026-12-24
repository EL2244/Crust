import Refine.NilasRoot.Statement.Game
import Refine.Nilas.Witness.Calls
/-! # Under the calls built from tables, the hashes for serial numbers and for lists of the other set are fixed -/
namespace Refine.NilasRoot.Code
open Common Refine.Nilas Refine.Nilas.Code

theorem serial_with (Y : Setting) (g a F) : serial (oraclesWith Y g a F) = fun _ => first 0 20 := funext fun x => by
  have e : point Y (label "nilas-root/serial", x) = none := dif_neg fun ⟨z, _, e⟩ => by
    have := congrArg Prod.fst e
    cases z <;> exact absurd this (by dsimp only [asked]; decide)
  simp only [serial, oraclesWith, if_neg (show label "nilas-root/serial" ≠ label "nilas/rho" by decide), e, Option.elim_none]
theorem apart_with (Y : Setting) (g a F) : Apart Y (oraclesWith Y g a F) fun _ => Rust.fix 64 (first 0 64) := fun x wf ne => by
  have e : point Y (label "nilas/list", encodeList (listOf x).2 (listOf x).1) = none := dif_neg fun ⟨z, _, e⟩ => by
    have e1 := congrArg Prod.fst e
    cases z <;> try exact absurd e1 (by dsimp only [asked]; decide)
    have e2 := congrArg (fun y => (y.2.getD 0 0).val) e
    have s : Y.set < 256 := by show setNo Y.ids < 256; cases Y.ids <;> decide
    have s' : (listOf x).2 < 256 := (x.getD 0 0).isLt
    simp only [asked, encodeList, Nilas.le, List.ofFn_succ, List.ofFn_zero, List.append_assoc, List.cons_append, List.getD_cons_zero,
      Fin.val_ofNat, Fin.val_zero, pow_zero, Nat.div_one, Nat.mod_eq_of_lt s, Nat.mod_eq_of_lt s'] at e2
    exact ne e2.symm
  simp only [ans, oraclesWith, if_neg (show label "nilas/list" ≠ label "nilas/rho" by decide), e, Option.elim_none]
end Refine.NilasRoot.Code
