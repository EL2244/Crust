import Refine.SeedEngine.Statement.Sizes
import Rust.Std.Spec
/-! # Words and vectors from numbers and lists -/
noncomputable section
namespace Refine.SeedEngine.Batch.Witness
open Aeneas Aeneas.Std Rust seed_engine
open seed_engine.program hiding Ring Unit

def u (n : Fin (2 ^ 31)) : Usize := .ofNatCore n.val (by have := n.isLt; scalar_tac)
def s (n : Fin (2 ^ 32)) : U32 := .ofNatCore n.val n.isLt
def w (n : Fin (2 ^ 64)) : U64 := .ofNatCore n.val n.isLt
def v {T : Type} (l : List T) : alloc.vec.Vec T := .from (l.take 1000) (by have := usize_big; simp only [List.length_take]; omega)
def us (l : List (Fin (2 ^ 31))) : alloc.vec.Vec Usize := v (l.map u)

end Refine.SeedEngine.Batch.Witness
