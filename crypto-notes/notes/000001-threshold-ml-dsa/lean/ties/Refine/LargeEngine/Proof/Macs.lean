import Refine.LargeEngine.Proof.Macs.Sums
import Refine.LargeEngine.Proof.Macs.Pads
/-! The claims on MACs and pads, and their calls as steps. -/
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

theorem onMacs_holds : OnMacs := fun W => have := Fact.mk W
  ⟨by simp [macs.JOIN], by simp [macs.FIRST], by simp [macs.SECOND],
    fun k use g w hk => ⟨fun out => put_macs_spec k use g out w hk, fun sum => holds_spec k use g sum w hk⟩, sums_spec, chain_spec, list_name_spec⟩
theorem onPads_holds : OnPads :=
  ⟨fun W => have := Fact.mk W; pads_spec, fun B _ _ => add_pads_spec B, fun W => have := Fact.mk W; put_spec⟩

namespace Calls
section
variable [W : Fact Words64]
theorem macs.JOIN_val : macs.JOIN.val = 0 := (onMacs_holds W.out).1
theorem macs.FIRST_val : macs.FIRST.val = 1 := (onMacs_holds W.out).2.1
theorem macs.SECOND_val : macs.SECOND.val = 2 := (onMacs_holds W.out).2.2.1
@[step] theorem macs.put_macs_spec (k : Keys) (use : U8) (g : Digest) (out : alloc.vec.Vec U8) (w : U64) (hk : Fit k)
    (h : out.val.length < 2 ^ 60) : macs.put_macs k use g out w ⦃ r => bytes r.val = bytes out.val ++ macsTo k use.val (bytes g.val) ⦄ :=
  ((onMacs_holds W.out).2.2.2.1 k use g w hk).1 out h
@[step] theorem macs.holds_spec (k : Keys) (use : U8) (g : Digest) (sum : Slice U8) (w : U64) (hk : Fit k) :
    macs.holds k use g sum w ⦃ r => (r = true ↔ bytes sum.val = macsFrom k use.val (bytes g.val)) ⦄ :=
  ((onMacs_holds W.out).2.2.2.1 k use g w hk).2 sum
@[step] theorem macs.sums_spec (m : Slice (alloc.vec.Vec U8)) (h : m.val.length < 2 ^ 32) :
    macs.sums m ⦃ r => Matches (fun a b => owned a.val = b) r (macSums (owned m.val)) ⦄ := (onMacs_holds W.out).2.2.2.2.1 m h
@[step] theorem macs.chain_spec (r : Usize) (g : Digest) (b : Slice U8) :
    macs.chain r g b ⦃ d => bytes d.val = chained r.val (bytes g.val) (bytes b.val) ⦄ := (onMacs_holds W.out).2.2.2.2.2.1 r g b
@[step] theorem macs.list_name_spec (which : U8) (g : Digest) :
    macs.list_name which g ⦃ d => bytes d.val = listName which.val (bytes g.val) ⦄ := (onMacs_holds W.out).2.2.2.2.2.2 which g
@[step] theorem macs.pads_spec (k : Keys) (r : Usize) (g : Digest) (hk : Fit k) :
    macs.pads k r g ⦃ st => AreFrom st.val (padsOf k r.val (bytes g.val)) ⦄ := onPads_holds.1 W.out k r g hk
@[step] theorem macs.put_spec (t : text.Text) (l : Bits) (ht : Wrote t l) (x : Slice base.Data) (v : List Vector) (hx : AreData x.val v)
    (h : l.length < 2 ^ 59) (hv : Light v) : macs.put t x ⦃ r => Wrote r (l ++ v.flatMap Vector.text) ⦄ :=
  onPads_holds.2.2 W.out t l x v ht h hx hv
end
@[step] theorem macs.add_pads_spec {Self : Type} {ty : UScalarTy} (B : base.Base Self (UScalar ty)) {ρ : Ring} [Laws B ρ] (me : Usize)
    (st : Slice mldsa.keccak.Stream) (s : List Source) (hs : AreFrom st.val s) (x : Planes Self (UScalar ty)) (g : Grid) (hx : Holds ρ x g)
    (y : Grid × List Source) (e : underPads ρ me.val s g = some y) (h : g.planes * g.count < 2 ^ 44) :
    macs.add_pads B me st x ⦃ st' x' => AreFrom st'.val y.2 ∧ Holds ρ x' y.1 ⦄ := onPads_holds.2.1 B ρ me st s x g y hs hx h e
end Calls

end Refine.LargeEngine
