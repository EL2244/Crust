import Refine.OwnKeys.Statement
/-! # The crate's strings as finite types

An array of bytes has 256^n values, and a slice has at most Usize.max bytes, so the draws of a game at the crate's
types are uniform over finite sets. -/
noncomputable section
namespace Refine.OwnKeys
open Aeneas Aeneas.Std Rust

def arrays (n : Usize) : Array U8 n ≃ (Fin n.val → Fin 256) where
  toFun a := fixed n.val a.val
  invFun := arr n
  left_inv a := Aeneas.Std.Array.ext _ _ (bytes_inj.1 (by rw [bytes_arr, ofFn_fixed _ _ a.property]))
  right_inv := fixed_arr n
scoped instance {n : Usize} : Fintype (Array U8 n) := .ofEquiv _ (arrays n).symm
theorem card_array (n : Usize) : Fintype.card (Array U8 n) = 256 ^ n.val := by
  rw [Fintype.card_congr (arrays n), Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
scoped instance : Finite (Slice U8) :=
  have := (List.finite_length_le (Fin 256) Usize.max).to_subtype
  .of_injective (β := {l : List (Fin 256) | l.length ≤ Usize.max}) (fun s => ⟨bytes s.val, by simp⟩)
    fun a b h => (Slice.eq_iff a b).2 (bytes_inj.1 (congrArg Subtype.val h))
scoped instance : Fintype Place := .ofFinite _
end Refine.OwnKeys
