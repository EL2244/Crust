import Mathlib

open Finset Polynomial
namespace Mldsa.LawG.Tab

def expand (rows : List (ℕ × ℕ)) : List ℤ := rows.flatMap fun r => List.replicate r.1 (r.2 : ℤ)
def layout (z : ℕ) (rows : List (ℕ × ℕ)) : List ℤ :=
  ((expand rows).map Neg.neg).reverse ++ List.replicate z 0 ++ expand rows

abbrev F := Fin 769

end Mldsa.LawG.Tab
