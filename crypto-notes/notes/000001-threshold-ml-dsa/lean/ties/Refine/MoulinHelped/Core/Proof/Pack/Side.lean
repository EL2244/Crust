import Refine.MoulinHelped.Core.Proof.Pack.Forms
open MoulinMajority MoulinHelped
/-! # Packing for code that is generic over the field

Side says that an instance of Scalar is the field mod q (true) or mod P (false). Code that is generic over Scalar is proved
once under Side, and then read in either field. -/
noncomputable section
namespace Refine.Helped
open Rust hiding slice_eq array_eq
open Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_core Refine.Helped.Bits
variable {F : Type} {I : field.Scalar F} {m : ℕ} {L : Laws I m} {h : Bool} {n : ℕ} {z : Vals}

/-- The instance has the modulus and the bits of the half h of the protocol's values. -/
structure Side (L : Laws I m) (h : Bool) : Prop where
  modulus : m = modulus h
  bits : ∃ b, I.BITS = ok b ∧ b.val = width h
theorem side_p : Side fpLaws false := ⟨rfl, _, rfl, bits_p⟩
theorem side_q : Side fqLaws true := ⟨rfl, _, rfl, bits_q⟩
/-- The list holds the first n values of the half h of z. -/
def HoldsIn (L : Laws I m) (h : Bool) (l : List F) (n : ℕ) (z : Vals) : Prop :=
  (∀ a ∈ l, L.good a) ∧ residues L l = wordsOf h n z
theorem HoldsIn.length {l : List F} (e : HoldsIn L h l n z) : l.length = n := by simpa using congrArg List.length e.2
theorem holdsIn_p {l : List U64} : HoldsIn fpLaws false l n z ↔ HoldsP l n z := by
  have e : (∀ a ∈ l, FpOk a) → residues fpLaws l = nats l := fun ok =>
    List.map_congr_left fun x hx => ZMod.val_natCast_of_lt (ok x hx)
  exact ⟨fun ⟨a, b⟩ => (e a).symm.trans b, fun a => ⟨(holdsP_iff.1 a).1, (e (holdsP_iff.1 a).1).trans a⟩⟩
theorem holdsIn_q {l : List U32} : HoldsIn fqLaws true l n z ↔ HoldsQ l n z := by
  have e : (∀ a ∈ l, FqOk a) → residues fqLaws l = nats l := fun ok =>
    List.map_congr_left fun x hx => ZMod.val_natCast_of_lt (ok x hx)
  exact ⟨fun ⟨a, b⟩ => (e a).symm.trans b, fun a => ⟨(holdsQ_iff.1 a).1, (e (holdsQ_iff.1 a).1).trans a⟩⟩
theorem width_le (h : Bool) : 0 < width h ∧ width h ≤ 44 := by cases h <;> decide

namespace Side
variable (S : Side L h)
include S
theorem modulus_spec : I.MODULUS ⦃ r => r.val = MoulinHelped.modulus h ⦄ := S.modulus ▸ L.modulus
theorem of_spec (k : Usize) : pack.Vector.of I k ⦃ v => FormIs v (h, k.val) ⦄ := by
  obtain ⟨b, hb, eb⟩ := S.bits
  simp only [pack.Vector.of, hb, bind_tc_ok]
  exact spec_bind S.modulus_spec fun _ hm => (spec_ok _).2 ⟨rfl, eb, hm⟩
omit S in
/-- A vector of this form appends the packed values. -/
theorem append_spec {v : pack.Vector} (e : FormIs v (h, n)) (out : alloc.vec.Vec U8) {s : Slice F} (hs : HoldsIn L h s.val n z)
    (fits : 44 * n ≤ Usize.max) (room : out.val.length + Form.size [(h, n)] ≤ Usize.max) :
    pack.Vector.write_values I v out s ⦃ r => Rust.bytes r.val = Rust.bytes out.val ++ MoulinHelped.pack [(h, n)] z ⦄ := by
  have w := width_le h
  have a : v.count.val = n := e.1
  have b : v.bits.val = width h := e.2.1
  rw [size_one] at room
  refine spec_mono (vector_write_values_spec L v out s hs.1 (by omega) (hs.length.trans a.symm) (fun y hy => ?_)
    (by rw [a, b]; nlinarith) (by rwa [a, b])) fun r hr => by rw [hr, b, hs.2, pack_one]
  rw [hs.2] at hy
  exact b ▸ (wordsOf_lt y hy).trans_le (modulus_le h)
/-- write_values gives the packed values. -/
theorem write_spec {s : Slice F} (hs : HoldsIn L h s.val n z) (fits : 44 * n ≤ Usize.max) :
    pack.write_values I s ⦃ r => Rust.bytes r.val = MoulinHelped.pack [(h, n)] z ⦄ := by
  obtain ⟨b, hb, eb⟩ := S.bits
  have w := width_le h
  refine spec_mono (write_values_spec L hb (by omega) s hs.1 (by rw [hs.length, eb]; nlinarith)) fun r hr => ?_
  rw [hr, eb, hs.2, pack_one]
/-- read_into appends the values that the bytes of one vector hold. -/
theorem into_spec (y : Slice U8) (hl : y.val.length = Form.size [(h, n)]) (out : alloc.vec.Vec F)
    (fits : 8 * y.val.length + 64 ≤ Usize.max) (room : out.val.length + n ≤ Usize.max) :
    pack.read_into I y out ⦃ r => ∃ l, r.val = out.val ++ l ∧ HoldsIn L h l n (MoulinHelped.unpack [(h, n)] (Rust.bytes y.val)) ⦄ := by
  obtain ⟨b, hb, eb⟩ := S.bits
  obtain rfl := S.modulus
  have w := width_le h
  have c : 8 * y.val.length / b.val = n := by rw [hl, eb]; exact count_of_size h n
  refine spec_mono (read_into_spec L hb (by omega) (by omega) y out fits (by omega)) fun r ⟨l, e, a, g⟩ => ⟨l, e, a, ?_⟩
  rw [c, eb] at g
  rw [residues, show (l.map fun a => (L.val a).val) = (l.map L.val).map ZMod.val by simp, g]
  refine List.ext_getElem (by simp) fun i h1 _ => ?_
  have hi : i < (taken (width h) n (Rust.bytes y.val)).length := by simpa using h1
  simp only [wordsOf, List.getElem_map, List.getElem_range, taken_unpack h (y := Rust.bytes y.val) (by simpa using hl) hi]
  cases h <;> rfl
/-- read_values gives the values that the bytes of one vector hold. -/
theorem read_spec (y : Slice U8) (hl : y.val.length = Form.size [(h, n)]) (fits : 8 * y.val.length + 64 ≤ Usize.max) :
    pack.read_values I y ⦃ r => HoldsIn L h r.val n (MoulinHelped.unpack [(h, n)] (Rust.bytes y.val)) ⦄ := by
  have w := width_le h
  have c : 8 * y.val.length / width h = n := by rw [hl]; exact count_of_size h n
  have := Nat.div_le_self (8 * y.val.length) (width h)
  exact spec_mono (S.into_spec y hl _ fits (by show 0 + n ≤ _; omega)) fun r ⟨l, e, g⟩ => (show r.val = l from e) ▸ g
end Side
end Refine.Helped
