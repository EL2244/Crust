import Refine.LargeEngine.Proof.List.Take
import Refine.LargeEngine.Proof.List.Relay
/-! The claim on lists, and its calls as steps. -/
noncomputable section
namespace Refine.LargeEngine
open Aeneas Aeneas.Std Aeneas.Std.WP Rust large_engine Classical Refine.SeedEngine
open large_engine.base (Ring Planes)
open large_engine.points (Terms)
open large_engine.keys (Keys Salt Request)
open large_engine.list (Part)
open seed_engine (Abort)
open Common (Bytes)
open Proof.Pairs

theorem onLists_holds : OnLists := fun W => have := Fact.mk W
  ⟨list_put_spec, fun t l ht hl => ⟨bytes_spec t l ht hl, fun m => relay_spec m t l ht hl⟩, relay_refuses,
    fun k ν own v w hk ho hv => ⟨send_spec k ν own v w hk ho hv, fun l reply => take_spec k ν l own v reply w hk ho hv⟩⟩

namespace Calls
variable [W : Fact Words64]
@[step] theorem list.put_spec (x : base.Data) (v : Vector) (hx : IsData x v) (out : alloc.vec.Vec U8) (hv : Light [v])
    (h : out.val.length < 2 ^ 59) : list.put x out ⦃ r => bytes r.val = bytes out.val ++ v.bytes ⦄ := (onLists_holds W.out).1 x v out hx hv h
@[step] theorem list.bytes_spec (t : Terms) (l : Slice Part) (ht : Valid t) (hl : PartsOk l.val) :
    list.bytes t l ⦃ a b => a.val = ownBytes l.val + 32 * (t.n.val - 1) ∧ b.val = handedBytes l.val + 32 ⦄ :=
  ((onLists_holds W.out).2.1 t l ht hl).1
@[step] theorem list.relay_spec (t : Terms) (l : Slice Part) (m : Slice (alloc.vec.Vec U8)) (ht : Valid t) (hl : PartsOk l.val) :
    list.relay t l m ⦃ r => Matches (fun a b => owned a.1.val = b.1 ∧ AreData a.2.val b.2) r (listRelayed t l.val (owned m.val)) ⦄ :=
  ((onLists_holds W.out).2.1 t l ht hl).2 m
@[step] theorem list.send_spec (k : Keys) (ν : Digest) (own : Slice base.Data) (v : List Vector) (ho : AreData own.val v) (w : U64)
    (hk : Fit k) (hv : Light v) : list.send k ν own w ⦃ r => bytes r.val = listSent k (bytes ν.val) v ⦄ :=
  ((onLists_holds W.out).2.2.2 k ν own v w hk ho hv).1
@[step] theorem list.take_spec (k : Keys) (ν : Digest) (l : Slice Part) (own : Slice base.Data) (v : List Vector) (ho : AreData own.val v)
    (reply : Slice U8) (w : U64) (hk : Fit k) (hv : Light v) (hl : PartsOk l.val) : list.take k ν (l, own) reply w ⦃ r =>
      Matches (fun a b => AreData a.val b) r (listTaken k (bytes ν.val) l.val v (bytes reply.val)) ⦄ :=
  ((onLists_holds W.out).2.2.2 k ν own v w hk ho hv).2 l reply hl
end Calls

end Refine.LargeEngine
