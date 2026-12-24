import Spec.Frodo

/-! # Tables and products that the statements of the x86-64 routines name -/

namespace FrodoAsm.X86

open Keccak Frodo

/-- The table of `sponge2`: ten vectors of rotation counts, and a vector for each round. -/
def sponge2_table : List (BitVec 64) :=
  (List.range 40).map (fun i =>
    BitVec.ofNat 64 (rho_offsets.getD (pi_source (i / 4 % 5 + 5 * (2 * (i / 20) + i % 2))) 0)) ++
  (List.range 96).map fun i => if i % 2 = 0 then nth (i / 4) round_constants else 0#64

/-- The table of the routine that permutes two states. For each lane of rows 1 and 3 after `π`, the
count of its rotation twice and that of the lane of the next row twice, then 64 less each. -/
def keccak_pair_counts : List (BitVec 64) :=
  (List.range 80).map fun i =>
    let k := rho_offsets.getD (pi_source (i / 8 % 5 + 5 * (1 + 2 * (i / 40) + i / 2 % 2))) 0
    BitVec.ofNat 64 (if i % 8 < 4 then k else 64 - k)

/-- `out = A S`, for the `A` of the key schedule `K`. -/
def aes_as_product (n : Nat) (K S out : List (BitVec 8)) : Prop := is_as n (aes_entry K) 0 n S out

/-- `out = S A`, for the `A` of the key schedule `K`. -/
def aes_sa_product (n : Nat) (K S out : List (BitVec 8)) : Prop := is_sa false n (aes_entry K) S out

end FrodoAsm.X86
