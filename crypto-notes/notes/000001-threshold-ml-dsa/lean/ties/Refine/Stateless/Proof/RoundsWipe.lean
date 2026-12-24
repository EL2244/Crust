import Refine.Stateless.Proof.Pieces
import Rust.NunatakStateless.Funs.Party
/-! # Wiping returns -/
namespace Refine.Stateless.Round
open Aeneas Aeneas.Std Aeneas.Std.WP Result Refine.Nunatak

instance clearsWords : Clears (nunatak_stateless.zeroize.Zeroize.Blanket nunatak_stateless.U64.Insts.ZeroizeDefaultIsZeroes) :=
  ⟨fun _ => .ret trivial⟩
instance clearsVec {Z : Type} (inst : zeroize.Zeroize Z) [Clears inst] :
    Clears (nunatak_stateless.alloc.vec.Vec.Insts.ZeroizeZeroize inst) := ⟨fun a => vec_zeroize_spec inst a⟩
/-- A wiped value that is not read again drops out. -/
theorem wipe_vec {Z β : Type} (inst : zeroize.Zeroize Z) [Clears inst] (v : alloc.vec.Vec Z) (f : Result β) :
    (alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize inst v >>= fun _ => f) = f := by
  obtain ⟨_, e, -⟩ := spec_imp_exists (vec_zeroize_spec inst v)
  rw [e, bind_tc_ok]
theorem wipe_array {Z β : Type} {N : Usize} (inst : zeroize.Zeroize Z) [Clears inst] (v : Std.Array Z N) (f : Result β) :
    (Array.Insts.ZeroizeZeroize.zeroize inst v >>= fun _ => f) = f := by
  obtain ⟨_, e, -⟩ := spec_imp_exists (array_zeroize_spec inst v)
  rw [e, bind_tc_ok]

end Refine.Stateless.Round
