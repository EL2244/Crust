import Sylvanite.Spec.Hash
/-! The first block of the SHAKE256 sponge over any function on states. -/
namespace Sylvanite
open Fips202 Hash

/-- 1600 bits, as 25 lanes. -/
abbrev KState := Fin 25 → Word

/-- The bytes `b` xored into the first lanes. Lanes past the end of `b` are unchanged. -/
def xorIn (s : KState) (b : List Byte) : KState := fun i => s i ^^^ wordAt b i

/-- Pads `m` as SHAKE does, absorbs it in blocks of 136 bytes, and returns the first 17 lanes. -/
def spongeBlock (f : KState → KState) (m : List Byte) : Block :=
  let p := pad 136 0x1f#8 m
  fun i => (blocks 136 (p.length / 136) p).foldl (fun s b => f (xorIn s b)) (fun _ => 0)
    (i.castLE (by decide))

open Standards Standards.Fips202 in
/-- KECCAK-f[1600] of note 000014. Bit `z` of lane `i` is bit `64 i + z` of the string. -/
@[irreducible] def keccakState (s : KState) : KState :=
  let S := KECCAK_f 1600 (.ofFn fun k => (s ⟨k / 64, by omega⟩).getLsbD (k % 64))
  fun i => .ofNat 64 (natOfBitsLsb (List.ofFn fun z : Fin 64 => S[64 * i.val + z.val]))

end Sylvanite
