import MoulinUnaided.Whole.Crs
open Moulin.Engine
noncomputable section
namespace MoulinUnaided.Whole.CrsLayer
variable {G : Setup}

abbrev Values := Option Piece → Option Block
def Unset (T : Values) : Prop := ∀ s, T s = none
def Strings (T : Values) (n : ℕ) : Prop := {s | T (some s) ≠ none}.encard ≤ n
abbrev Points (G : Setup) := ((Point G → Option (Val G)) × ℕ) × Values × ℕ
def Sparse (d : Points G) : Prop := {p | d.1.1 p ≠ none}.encard ≤ d.1.2 ∧ Strings d.2.1 d.2.2
end MoulinUnaided.Whole.CrsLayer
