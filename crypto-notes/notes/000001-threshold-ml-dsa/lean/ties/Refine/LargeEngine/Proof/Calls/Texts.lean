import Refine.LargeEngine.Proof.Calls.Rings
import Refine.LargeEngine.Proof.Texts
/-! The claims on texts as steps. -/
noncomputable section
namespace Refine.LargeEngine.Calls
open Aeneas Aeneas.Std Aeneas.Std.WP Rust large_engine Finset Classical Refine.SeedEngine
open large_engine.base (Ring Planes)
open large_engine.points (Terms)
open large_engine.text (Text)
open seed_engine (Abort)
open Proof
section
variable [Fact Words64]
@[step] theorem Text.default_spec : text.Text.Insts.CoreDefaultDefault.default ⦃ r => Wrote r [] ⦄ := (onTexts_holds onBit.BaseInst .Bit).1
@[step] theorem Text.end_spec (t : Text) (l : Bits) (ht : Wrote t l) (out : alloc.vec.Vec U8) (h : l.length < 2 ^ 60)
    (ho : out.val.length < 2 ^ 60) : Text.end t out ⦃ r => bytes r.val = bytes out.val ++ textBytes l ⦄ :=
  ((onTexts_holds onBit.BaseInst .Bit).2.1 t l ht h).1 out ho
@[step] theorem Text.of_spec (b : Slice U8) (h : b.val.length < 2 ^ 56) : Text.of b ⦃ r => Reads r (textOf (bytes b.val)) ⦄ :=
  (onTexts_holds onBit.BaseInst .Bit).2.2.1 b h
@[step] theorem Text.done_spec (t : Text) (l : Bits) (ht : Reads t l) :
    Text.done t ⦃ r => r = if Spent l then .Ok () else .Err .Malformed ⦄ := ((onTexts_holds onBit.BaseInst .Bit).2.2.2 t l ht).1
end
variable {Self : Type} {ty : UScalarTy} (B : base.Base Self (UScalar ty)) {ρ : Ring} [L : Laws B ρ]
include L
@[step] theorem Text.put_spec (t : Text) (l : Bits) (ht : Wrote t l) (x : Slice (UScalar ty)) (count bits : Usize) (h : l.length < 2 ^ 60)
    (hw : Width ρ bits.val) (hc : count.val < 2 ^ 52) (hx : count.val ≤ per ρ * x.val.length) : Text.put B t x count bits ⦃ r =>
      Wrote r (l ++ (List.range count.val).flatMap fun i => toBits bits.val (lane ρ x.val i)) ⦄ :=
  (((onTexts_holds B ρ).2.1 t l ht h).2 bits hw).1 x count hc hx
@[step] theorem Text.put_all_spec (t : Text) (l : Bits) (ht : Wrote t l) (x : Planes Self (UScalar ty)) (g : Grid) (hx : Holds ρ x g)
    (bits : Usize) (h : l.length < 2 ^ 60) (hw : Width ρ bits.val) (hc : g.planes * g.count < 2 ^ 52) :
    Text.put_all B t x bits ⦃ r => Wrote r (l ++ g.text ρ bits.val) ⦄ := (((onTexts_holds B ρ).2.1 t l ht h).2 bits hw).2 x g hx hc
@[step] theorem Text.take_spec (t : Text) (l : Bits) (ht : Reads t l) (out : Slice (UScalar ty)) (a count bits : Usize)
    (hw : Width ρ bits.val) (hc : count.val < 2 ^ 52) (h : a.val + count.val ≤ per ρ * out.val.length) (ha : a.val < 2 ^ 62)
    (ho : Reduced ρ out.val) : Text.take B t out a count bits ⦃ r t' out' => out'.val.length = out.val.length ∧
      match takeValues ρ bits.val count.val l with
      | .ok y => r = .Ok () ∧ Reads t' y.2 ∧ Became ρ out.val out'.val fun i =>
          see ρ out.val i + if a.val ≤ i ∧ i < a.val + count.val then ((y.1.getD (i - a.val) 0 : ℕ) : ZMod (size ρ)) else 0
      | .error e => r = .Err e ∧ ∃ l', Reads t' l' ⦄ := (((onTexts_holds B ρ).2.2.2 t l ht).2 count bits hw).1 out a hc h ha ho
@[step] theorem Text.take_all_spec (t : Text) (l : Bits) (ht : Reads t l) (planes count bits : Usize) (hw : Width ρ bits.val)
    (h : planes.val < 2 ^ 16) (hc : count.val < 2 ^ 44) : Text.take_all B t planes count bits ⦃ r t' =>
      Matches (fun x y => Holds ρ x y.1 ∧ Reads t' y.2) r (takeGrid ρ bits.val planes.val count.val l) ∧ ∃ l', Reads t' l' ⦄ :=
  (((onTexts_holds B ρ).2.2.2 t l ht).2 count bits hw).2 planes h hc

end Refine.LargeEngine.Calls
