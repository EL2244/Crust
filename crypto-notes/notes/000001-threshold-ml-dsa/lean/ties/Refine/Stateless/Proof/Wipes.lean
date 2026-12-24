import Rust.NunatakStateless.Funs.ZeroizeSrcLib
import Refine.Nunatak.Proof.Wipe
/-! # Wiping changes no result

Each call of zeroize returns, and no later step reads its value, so a call can be struck from a program. -/
namespace Refine.Stateless
open Aeneas Aeneas.Std Aeneas.Std.WP Result
open Refine.Nunatak (Clears vec_zeroize_spec array_zeroize_spec)

instance clearsU8 : Clears (nunatak_stateless.zeroize.Zeroize.Blanket nunatak_stateless.U8.Insts.ZeroizeDefaultIsZeroes) :=
  ⟨fun _ => .ret trivial⟩
instance clearsU32 : Clears (nunatak_stateless.zeroize.Zeroize.Blanket nunatak_stateless.U32.Insts.ZeroizeDefaultIsZeroes) :=
  ⟨fun _ => .ret trivial⟩
instance clearsU64 : Clears (nunatak_stateless.zeroize.Zeroize.Blanket nunatak_stateless.U64.Insts.ZeroizeDefaultIsZeroes) :=
  ⟨fun _ => .ret trivial⟩
instance clearsI32 : Clears (nunatak_stateless.zeroize.Zeroize.Blanket nunatak_stateless.I32.Insts.ZeroizeDefaultIsZeroes) :=
  ⟨fun _ => .ret trivial⟩
instance clearsArray {Z : Type} (N : Usize) (inst : zeroize.Zeroize Z) [Clears inst] :
    Clears (nunatak_stateless.Array.Insts.ZeroizeZeroize N inst) := ⟨fun a => array_zeroize_spec inst a⟩
instance clearsVec {Z : Type} (inst : zeroize.Zeroize Z) [Clears inst] :
    Clears (nunatak_stateless.alloc.vec.Vec.Insts.ZeroizeZeroize inst) := ⟨fun a => vec_zeroize_spec inst a⟩

theorem vec_wipe {Z β : Type} (inst : zeroize.Zeroize Z) [Clears inst] (v : alloc.vec.Vec Z) (g : Result β) :
    (alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize inst v >>= fun _ => g) = g := by
  obtain ⟨m, e, -⟩ := spec_imp_exists (vec_zeroize_spec inst v)
  rw [e, bind_tc_ok]
theorem array_wipe {Z β : Type} {N : Usize} (inst : zeroize.Zeroize Z) [Clears inst] (a : Std.Array Z N) (g : Result β) :
    (Array.Insts.ZeroizeZeroize.zeroize inst a >>= fun _ => g) = g := by
  obtain ⟨m, e, -⟩ := spec_imp_exists (array_zeroize_spec inst a)
  rw [e, bind_tc_ok]
theorem bind_ok_id {β : Type} (x : Result β) : (x >>= fun y => ok y) = x := bind_pure x

end Refine.Stateless
