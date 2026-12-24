import Mathlib
import Gyre.Async.Proof.Model.OutputList
import Gyre.Async.Statement.Model.Values

set_option linter.unusedSectionVars false

noncomputable section
namespace Gyre.Async
namespace Join

section Lists
variable {A : Type} [CommRing A] [DecidableEq A]

theorem padded_prefix (f : ℕ) (xs : List A) : xs <+: padded f xs := by
  have hl : xs.length ≤ (padded f xs).length := by
    have e := Output.flatten_range_map (fun i => xs.getD i 0) (f + 1) ((xs.length + f) / (f + 1))
    have e2 : padded f xs = (List.range ((xs.length + f) / (f + 1) * (f + 1))).map fun i => xs.getD i 0 := e
    rw [e2, List.length_map, List.length_range]
    have h1 := Nat.div_add_mod' (xs.length + f) (f + 1)
    have h2 := Nat.mod_lt (xs.length + f) (show 0 < f + 1 by omega)
    omega
  rw [List.prefix_iff_eq_take]
  refine List.ext_getElem (by simp; omega) fun i h1 h2 => ?_
  have k := Output.padded_getD f xs i
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega),
    List.getElem?_eq_getElem h1] at k
  simp only [Option.getD_some] at k
  rw [List.getElem_take, ← k]

end Lists

end Join
end Gyre.Async
