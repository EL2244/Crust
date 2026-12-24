import Refine.OutsideTables.Proof.Calls.Values
import Refine.OutsideTables.Proof.Shares
/-! # The calls on byte forms and on a signer's shares, one by one -/
noncomputable section
namespace Refine.OutsideTables.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust outside_tables Refine.SeedEngine Classical
open outside_tables.profile (Profile)
open outside_tables.order (Order)
open outside_tables.forms (Both)
open Common (Bytes)
open Refine.Mldsa (Gives read)
open Refine.SeedEngine.Large (P Fp IsP RedP)
open Refine.Frazil (signed IsPick)

variable (W : Words64)
include W
section
variable {l : Lens} (h₁ : l.1 < 2 ^ 32) (h₂ : l.2 < 2 ^ 32)
include h₁ h₂
theorem bytes_spec (a) (ha : IsLens a l) : hand.bytes a ⦃ r => r.val = valLen l ⦄ := (packs_holds W a l ha h₁ h₂).1
theorem take_spec (b : Slice U8) (a) (ha : IsLens a l) : hand.take b a ⦃ r => Matches (Has l) r (orElse .Malformed (readVals l (bytes b.val))) ⦄ :=
  (packs_holds W a l ha h₁ h₂).2.2.1 b
theorem some_lens : ∃ a, IsLens a l := by
  have := umax W
  exact ⟨Array.make 2#usize [⟨.ofNat _ l.1⟩, ⟨.ofNat _ l.2⟩], by
    simp only [IsLens, nats, Array.make, Array.from_val, List.map_cons, List.map_nil, UScalar.val, BitVec.toNat_ofNat, UScalarTy.numBits]
    rw [show System.Platform.numBits = 64 from W, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]⟩
theorem put_spec {x v} (out : alloc.vec.Vec U8) (hx : Has l x v) (ho : out.val.length < 2 ^ 50) :
    hand.put x out ⦃ r => bytes r.val = bytes out.val ++ valBytes l v ⦄ :=
  let ⟨a, ha⟩ := some_lens W h₁ h₂; (packs_holds W a l ha h₁ h₂).2.1 x v out hx ho
theorem valBytes_length (v) : (valBytes l v).length = valLen l := let ⟨a, ha⟩ := some_lens W h₁ h₂; ((packs_holds W a l ha h₁ h₂).2.2.2 v).1
end
variable {p : Profile} (h : Row p) (layer : Layer) (j : Usize) (hl : layer.val.length = parties p)
include h hl
theorem shares_spec (O : Slice Usize) (z) (v : Array U8 2#usize) (s : Usize) (a) {w l y} (n : (nats O.val).Nodup) (hO : ∀ a ∈ nats O.val, a < p.m.val)
    (hv : nats v.val = [w.1, w.2]) (hs : s.val < slots p) (ha : IsLens a l) (h₁ : l.1 < 2 ^ 32) (h₂ : l.2 < 2 ^ 32)
    (e : share p (keysOf layer) j.val (home z) w (nats O.val) s.val l.1 = some y) : hand.shares p (layer, j) (z, v) O s a ⦃ r => Has l r y ⦄ :=
  ((expands_holds W p layer j h hl).1 O n hO).1 z v w s a l y hv hs ha h₁ h₂ e
theorem round_spec (O : Slice Usize) (x) (w : Usize) {y} (n : (nats O.val).Nodup) (hO : ∀ a ∈ nats O.val, a < p.m.val) (hw : w.val = 1 ∨ w.val = 4)
    (e : roundShare p (keysOf layer) j.val (item x) (nats O.val) w.val = some y) :
    hand.round p (layer, j) x O w ⦃ r => Holds (256 * w.val) r.val.val y ⦄ := ((expands_holds W p layer j h hl).1 O n hO).2 x w y hw e
theorem keyed_spec (kid : Digest) (S : U64) {y} (e : keyShare p (keysOf layer) j.val (bytes kid.val) S.val = some y) :
    hand.keyed p (layer, j) kid S ⦃ r => HasKey r y ⦄ := (expands_holds W p layer j h hl).2 kid S y e

end Refine.OutsideTables.Proof
