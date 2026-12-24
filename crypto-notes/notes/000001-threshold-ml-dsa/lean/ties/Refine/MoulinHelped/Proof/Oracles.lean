import Refine.MoulinHelped.Core.Proof.Field.Fp
import Refine.MoulinHelped.Core.Proof.Field.Fq
import Refine.MoulinHelped.Core.Proof.Fips.BitsMath
import Refine.MoulinHelped.Core.Proof.Stream.Hash
import Refine.MoulinHelped.Statement.Tables
open MoulinHelped
/-! # The hash functions of the shared crate at the game's tables

A name that spells "m/1/" and then s gives the game's label of s, so each call gives the game's oracle at that label. -/
namespace Refine.Helped
open Rust hiding slice_eq array_eq
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_core
open Common (Bytes)

/-- The code's name l is this protocol's name s. -/
def Labels (l : Str) (s : String) : Prop := Spells l ("m/1/" ++ s)
theorem Labels.labelled {l s} (h : Labels l s) : hash.labelled l = label s := by
  rw [Spells.labelled h, label, ← String.append_assoc]; rfl
/-- A literal of the form "m/1/" and then s names s. -/
theorem names_toStr (w s : String) (e : w = "m/1/" ++ s := by decide +kernel) (h : w.toList.length ≤ 200 := by decide +kernel)
    (ha : w.toList.all (fun c => c.toNat < 128) = true := by decide +kernel) : Labels (Rust.toStr w) s :=
  show Spells _ _ from e ▸ spells_toStr w h ha
theorem reads_whole (g : MoulinHelped.Stream) (more : ℕ → Fin 256) : Xof.Reads' (Tables.whole g more) g 0 := reads_join g more

namespace Tables
variable (T : Tables) {l : Str} {s : String}
theorem hash_spec (h : Labels l s) (p : Slice (Slice U8)) :
    hash.hash (X := T.core) l p ⦃ r => r = arr 64#usize (T.hashOf s (parts p.val)) ⦄ :=
  spec_mono (Helped.hash_spec (X := T.core) p) fun r e => by rw [e, h.labelled]; rfl
theorem hash_owned_spec (h : Labels l s) (p : Slice (alloc.vec.Vec U8)) :
    hash.hash_owned (X := T.core) l p ⦃ r => r = arr 64#usize (T.hashOf s (owned p.val)) ⦄ :=
  spec_mono (Helped.hash_owned_spec (X := T.core) p) fun r e => by rw [e, h.labelled]; rfl
theorem hash_long_spec (h : Labels l s) (y : Slice U8) :
    hash.hash_long (X := T.core) l y ⦃ r => r = arr 64#usize (T.hashOf s (T.core.longParts' (Rust.bytes y.val))) ⦄ :=
  spec_mono (Helped.hash_long_spec (X := T.core) y) fun r e => by rw [e, h.labelled]; rfl
theorem g_spec (h : Labels l s) (p : Slice (Slice U8)) : hash.g (X := T.core) l p ⦃ r => Opens r (T.gOf s (parts p.val)) ⦄ :=
  spec_mono (Helped.g_spec (X := T.core) p) fun r e => ⟨_, e, by rw [h.labelled]; exact reads_whole _ _⟩
theorem g_under_spec (key : Slice U8) (h : Labels l s) (p : Slice (Slice U8)) :
    hash.g_under (X := T.core) key l p ⦃ r => Opens r (T.gOf s (Rust.bytes key.val :: parts p.val)) ⦄ :=
  spec_mono (Helped.g_under_spec (X := T.core) key p) fun r e => ⟨_, e, by rw [h.labelled]; exact reads_whole _ _⟩
theorem prf_spec (key : Slice U8) (h : Labels l s) (p : Slice (Slice U8)) :
    hash.prf (X := T.core) key l p ⦃ r => Opens r (T.prfOf (Rust.bytes key.val) s (parts p.val)) ⦄ :=
  spec_mono (Helped.prf_spec (X := T.core) key p) fun r e => ⟨_, e, by rw [h.labelled]; exact reads_whole _ _⟩
theorem prf_owned_spec (key : Slice U8) (h : Labels l s) (p : Slice (alloc.vec.Vec U8)) :
    hash.prf_owned (X := T.core) key l p ⦃ r => Opens r (T.prfOf (Rust.bytes key.val) s (owned p.val)) ⦄ :=
  spec_mono (Helped.prf_owned_spec (X := T.core) key p) fun r e => ⟨_, e, by rw [h.labelled]; exact reads_whole _ _⟩
end Tables
end Refine.Helped
