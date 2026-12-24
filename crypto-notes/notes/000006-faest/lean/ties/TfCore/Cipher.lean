import TfCore.Field
/-! # Models of the remaining functions on blocks and words -/
open Aeneas Aeneas.Std Result Faest

namespace tf_core

def ct.mask (bit : Bool) : Result U64 := ok ⟨if bit then .allOnes 64 else 0⟩

namespace gf128.Gf128
def times_bit (x : Gf128) (bit : Bool) : Result Gf128 := ok (if bit then x else 0)
def carryless_mul (x y : Gf128) : Result (Std.Array Gf128 2#usize) :=
  let product := clmul x.val.toNat y.val.toNat
  ok (.make 2#usize [⟨.ofNat 128 product⟩, ⟨.ofNat 128 (product >>> 128)⟩])
def add_words (x : Gf128) (words : Std.Array U32 4#usize) : Result Gf128 :=
  let word (i : Nat) : BitVec 32 := x.val.extractLsb' (32 * i) 32 + words.val[i]!.bv
  ok ⟨word 3 ++ word 2 ++ word 1 ++ word 0⟩
end gf128.Gf128

namespace aes
def RCON : Result (Std.Array U8 10#usize) := ok (.from (tab 10 fun i => ⟨(rcon i).val⟩) (by simp [tab]))
def encrypt_once {N : Usize} (key : gf128.Gf128) (blocks : Std.Array gf128.Gf128 N) :
    Result (Std.Array gf128.Gf128 N) := Aes128.encrypt ⟨key⟩ blocks
def Aes128.round_keys (cipher : Aes128) : Result (Std.Array gf128.Gf128 11#usize) :=
  let expanded := keyExpansion 4 4 10 (bytesOf cipher.key.val)
  ok (.from (tab 11 fun j => ⟨ofBytes 128 (roundKey 4 expanded j)⟩) (by simp [tab]))
def round (state key : gf128.Gf128) : Result gf128.Gf128 :=
  ok ⟨ofBytes 128 (mixColumns 4 (subShift 4 (bytesOf state.val))) ^^^ key.val⟩
def last_round (state key : gf128.Gf128) : Result gf128.Gf128 := ok ⟨ofBytes 128 (subShift 4 (bytesOf state.val)) ^^^ key.val⟩
end aes

def shake.Shake.Insts.CoreCloneClone.clone {RATE : Usize} (s : shake.Shake RATE) : Result (shake.Shake RATE) := ok s

end tf_core

def core.hint.black_box {T : Type} (x : T) : Result T := ok x
