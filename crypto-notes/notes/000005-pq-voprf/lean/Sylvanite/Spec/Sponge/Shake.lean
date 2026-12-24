import Sylvanite.Spec.SpongeOver
/-! The parts of SHAKE256 with 136 bytes of output as a sponge: 17 lanes of rate, 8 of capacity. -/
namespace Sylvanite.Shake
open Fips202 Hash

/-- 64 bytes, as 8 lanes. -/
abbrev Cap := Fin 8 → Word
abbrev State := Block × Cap

/-- The 25 lanes of a state, the rate part first. -/
def lanes : State ≃ KState := Fin.appendEquiv 17 8

/-- A function on states, as the code sees it. -/
def onLanes (g : State → State) (s : KState) : KState := lanes (g (lanes.symm s))

/-- Keccak-f[1600]. -/
def keccak (s : State) : State := lanes.symm (keccakState (lanes s))

/-- The padded message, cut into blocks. -/
def pad (m : List Byte) : List Block :=
  let p := Fips202.pad 136 0x1f m
  (blocks 136 (p.length / 136) p).map fun b i => wordAt b i

/-- Removes the padding bytes `9f` or `1f 00 … 00 80`. -/
def strip (b : List Byte) : List Byte :=
  if b.getLast? = some 0x9f then b.dropLast else (b.dropLast.rdropWhile (· = 0)).dropLast

def unpad (p : List Block) : Option (List Byte) :=
  let m := strip (p.flatMap fun b => bytes (List.ofFn b))
  if pad m = p then some m else none

end Sylvanite.Shake
