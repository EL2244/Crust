import Spec.Frodo
import Gen.Arm.FrodoAsDot
import Gen.Arm.FrodoAsMla
import Gen.Arm.FrodoPrepDot
import Gen.Arm.FrodoPrepMla
import Gen.Arm.FrodoRowsAsDot
import Gen.Arm.FrodoRowsAsMla
import Gen.Arm.FrodoRowsSaDot
import Gen.Arm.FrodoRowsSaMla
import Gen.Arm.FrodoSaDot
import Gen.Arm.FrodoSaMla
import Gen.Arm.FrodoSample
import Gen.Arm.FrodoSqueeze2
import Gen.Arm.FrodoSqueeze3
import Gen.Arm.FrodoSqueeze4
import Gen.Arm.Sha3KeccakF1600X1Scalar
import Gen.Arm.Sha3KeccakF1600X1Sha3
import Proof.Model.Memory

/-!
# The regions of a call of each aarch64 routine

What the proofs ask of the arguments of a call: bounds on the counts, and
which regions of memory are apart.
-/

namespace FrodoAsm.Arm

open FrodoAsm.Frodo

/-- The regions of a call of `frodo_sa_mla` or of `frodo_as_mla`: `len` bytes of code at `pc`, the
frame at `S`, the output, the table, the keys, `p` states and the round constants. -/
structure frodo_mla_regions (out tab rk st rc S : BitVec 64) (n p pc len : Nat) : Prop where
  dim : FrodoAsm.Frodo.valid_n n
  count : p ≤ 2
  code_frame : no_overlap (BitVec.ofNat 64 pc, len) (S, 464)
  code_out : no_overlap (BitVec.ofNat 64 pc, len) (out, 128)
  code_states : no_overlap (BitVec.ofNat 64 pc, len) (st, 200 * p)
  frame_out : no_overlap (S, 464) (out, 128)
  frame_table : no_overlap (S, 464) (tab, 32 * n + 256)
  frame_keys : no_overlap (S, 464) (rk, 176)
  frame_states : no_overlap (S, 464) (st, 200 * p)
  frame_consts : no_overlap (S, 464) (rc, 192)
  out_table : no_overlap (out, 128) (tab, 32 * n + 256)
  out_keys : no_overlap (out, 128) (rk, 176)
  out_states : no_overlap (out, 128) (st, 200 * p)
  out_consts : no_overlap (out, 128) (rc, 192)
  table_states : no_overlap (tab, 32 * n + 256) (st, 200 * p)
  keys_states : no_overlap (rk, 176) (st, 200 * p)
  states_consts : no_overlap (st, 200 * p) (rc, 192)

/-- The regions of a call of `frodo_as_dot` or of `frodo_sa_dot`: `len` bytes of code at `pc`, the
frame at `S`, `olen` bytes of output, the table, the keys, `p` states and the round constants. -/
structure frodo_dot_regions (out tab rk st rc S : BitVec 64) (olen n p pc len : Nat) : Prop where
  dim : FrodoAsm.Frodo.valid_n n
  count : 64 * p ≤ olen
  code_frame : no_overlap (BitVec.ofNat 64 pc, len) (S, 464)
  code_out : no_overlap (BitVec.ofNat 64 pc, len) (out, olen)
  code_states : no_overlap (BitVec.ofNat 64 pc, len) (st, 200 * p)
  frame_out : no_overlap (S, 464) (out, olen)
  frame_table : no_overlap (S, 464) (tab, 32 * n + 256)
  frame_keys : no_overlap (S, 464) (rk, 176)
  frame_states : no_overlap (S, 464) (st, 200 * p)
  frame_consts : no_overlap (S, 464) (rc, 192)
  out_table : no_overlap (out, olen) (tab, 32 * n + 256)
  out_keys : no_overlap (out, olen) (rk, 176)
  out_states : no_overlap (out, olen) (st, 200 * p)
  out_consts : no_overlap (out, olen) (rc, 192)
  table_states : no_overlap (tab, 32 * n + 256) (st, 200 * p)
  keys_states : no_overlap (rk, 176) (st, 200 * p)
  states_consts : no_overlap (st, 200 * p) (rc, 192)

/-- The regions of a call of `frodo_sa_dot`, which writes the table. -/
structure frodo_sa_dot_regions (out tab rk st rc S : BitVec 64) (n p pc : Nat) : Prop
    extends frodo_dot_regions out tab rk st rc S 128 n p pc frodo_sa_dot_mc.length where
  code_table : no_overlap (BitVec.ofNat 64 pc, frodo_sa_dot_mc.length) (tab, 32 * n + 256)
  table_keys : no_overlap (tab, 32 * n + 256) (rk, 176)
  table_consts : no_overlap (tab, 32 * n + 256) (rc, 192)

/-- The regions of a call of `frodo_prep_dot` or of `frodo_prep_mla`: the table, the operand, the
round keys and `len` bytes of code. -/
structure frodo_prep_regions (table s rk : BitVec 64) (n pc len : Nat) : Prop where
  size : valid_n n
  code_table : no_overlap (BitVec.ofNat 64 pc, len) (table, 32 * n + 256)
  table_s : no_overlap (table, 32 * n + 256) (s, 16 * n)
  table_rk : no_overlap (table, 32 * n + 256) (rk, 176)

/-- The regions of a call of `frodo_rows_as_mla`. -/
structure frodo_rows_as_mla_regions (out rows table : BitVec 64) (stride n pc : Nat) : Prop where
  dim : valid_n n
  stride_ge : 2 * n ≤ stride
  stride_le : stride ≤ 4096
  code_out : no_overlap (BitVec.ofNat 64 pc, frodo_rows_as_mla_mc.length) (out, 64)
  rows_out : no_overlap (rows, 4 * stride) (out, 64)
  table_out : no_overlap (table, 32 * n + 256) (out, 64)

/-- The regions of a call of `frodo_rows_as_dot`, whose frame is at `S`. -/
structure frodo_rows_as_dot_regions (out rows table S : BitVec 64) (stride n pc : Nat) : Prop where
  dim : FrodoAsm.Frodo.valid_n n
  stride_low : 2 * n ≤ stride
  stride_high : stride ≤ 4096
  code_frame : no_overlap (BitVec.ofNat 64 pc, frodo_rows_as_dot_mc.length) (S, 64)
  code_out : no_overlap (BitVec.ofNat 64 pc, frodo_rows_as_dot_mc.length) (out, 64)
  frame_out : no_overlap (S, 64) (out, 64)
  frame_rows : no_overlap (S, 64) (rows, 4 * stride)
  frame_table : no_overlap (S, 64) (table, 32 * n + 256)
  out_rows : no_overlap (out, 64) (rows, 4 * stride)
  out_table : no_overlap (out, 64) (table, 32 * n + 256)

/-- The regions of a call of `frodo_rows_sa_mla`. -/
structure frodo_rows_sa_mla_regions (out rows table : BitVec 64) (stride first n count pc : Nat) :
    Prop where
  dim : valid_n n
  first_four : first % 4 = 0
  count_four : count % 4 = 0
  count_ge : 4 ≤ count
  count_le : count ≤ 24
  last_le : first + count ≤ n
  stride_ge : 2 * n ≤ stride
  stride_le : stride ≤ 4096
  code_out : no_overlap (BitVec.ofNat 64 pc, frodo_rows_sa_mla_mc.length) (out, 16 * n)
  rows_out : no_overlap (rows, count * stride) (out, 16 * n)
  table_out : no_overlap (table, 32 * n + 256) (out, 16 * n)

/-- The regions of a call of `frodo_rows_sa_dot`. -/
structure frodo_rows_sa_dot_regions (out rows table : BitVec 64) (stride first n count pc : Nat) :
    Prop where
  dim : FrodoAsm.Frodo.valid_n n
  first_mod : first % 4 = 0
  count_mod : count % 4 = 0
  count_low : 4 ≤ count
  count_high : count ≤ 24
  inside : first + count ≤ n
  stride_low : 2 * n ≤ stride
  stride_high : stride ≤ 4096
  code_out : no_overlap (BitVec.ofNat 64 pc, frodo_rows_sa_dot_mc.length) (out, 16 * n)
  out_rows : no_overlap (out, 16 * n) (rows, count * stride)
  out_table : no_overlap (out, 16 * n) (table, 32 * n + 256)

/-- The regions of a call of `frodo_sample`. -/
structure frodo_sample_regions (x table : BitVec 64) (len pc : Nat) : Prop where
  pos : 0 < len
  blocks : len % 128 = 0
  code_x : no_overlap (BitVec.ofNat 64 pc, frodo_sample_mc.length) (x, len)
  table_x : no_overlap (table, 24) (x, len)

/-- The regions of a call of `frodo_squeeze2`, whose frame is at `S`. -/
structure frodo_squeeze2_regions (out : BitVec 64) (stride : Nat) (states : BitVec 64)
    (blocks : Nat) (rc S : BitVec 64) (pc : Nat) : Prop where
  pos : 1 ≤ blocks
  row : 168 * blocks ≤ stride
  stride_le : stride ≤ 4096
  code_frame : no_overlap (BitVec.ofNat 64 pc, frodo_squeeze2_mc.length) (S, 224)
  code_out : no_overlap (BitVec.ofNat 64 pc, frodo_squeeze2_mc.length) (out, 2 * stride)
  frame_out : no_overlap (S, 224) (out, 2 * stride)
  states_frame : no_overlap (states, 400) (S, 224)
  states_out : no_overlap (states, 400) (out, 2 * stride)
  rc_frame : no_overlap (rc, 192) (S, 224)
  rc_out : no_overlap (rc, 192) (out, 2 * stride)

/-- The regions of a call of `frodo_squeeze3`, whose frame is at `S`. -/
structure frodo_squeeze3_regions (out : BitVec 64) (stride : Nat) (states : BitVec 64)
    (blocks : Nat) (rc S : BitVec 64) (pc : Nat) : Prop where
  pos : 1 ≤ blocks
  row : 168 * blocks ≤ stride
  stride_le : stride ≤ 4096
  code_frame : no_overlap (BitVec.ofNat 64 pc, frodo_squeeze3_mc.length) (S, 224)
  code_out : no_overlap (BitVec.ofNat 64 pc, frodo_squeeze3_mc.length) (out, 3 * stride)
  frame_out : no_overlap (S, 224) (out, 3 * stride)
  states_frame : no_overlap (states, 600) (S, 224)
  states_out : no_overlap (states, 600) (out, 3 * stride)
  rc_frame : no_overlap (rc, 192) (S, 224)
  rc_out : no_overlap (rc, 192) (out, 3 * stride)

/-- The regions of a call of `frodo_squeeze4`, whose frame is at `S`. -/
structure frodo_squeeze4_regions (out : BitVec 64) (stride : Nat) (states : BitVec 64)
    (blocks : Nat) (rc S : BitVec 64) (pc : Nat) : Prop where
  pos : 1 ≤ blocks
  row : 168 * blocks ≤ stride
  stride_le : stride ≤ 4096
  code_frame : no_overlap (BitVec.ofNat 64 pc, frodo_squeeze4_mc.length) (S, 624)
  code_out : no_overlap (BitVec.ofNat 64 pc, frodo_squeeze4_mc.length) (out, 4 * stride)
  frame_out : no_overlap (S, 624) (out, 4 * stride)
  states_frame : no_overlap (states, 800) (S, 624)
  states_out : no_overlap (states, 800) (out, 4 * stride)
  rc_frame : no_overlap (rc, 192) (S, 624)
  rc_out : no_overlap (rc, 192) (out, 4 * stride)

/-- The regions of a call of `sha3_keccak_f1600_x1_scalar`, whose frame is at `S`. -/
structure sha3_keccak_f1600_x1_scalar_regions (a rc S : BitVec 64) (pc : Nat) : Prop where
  code_frame : no_overlap (BitVec.ofNat 64 pc, sha3_keccak_f1600_x1_scalar_mc.length) (S, 128)
  code_state : no_overlap (BitVec.ofNat 64 pc, sha3_keccak_f1600_x1_scalar_mc.length) (a, 200)
  frame_state : no_overlap (S, 128) (a, 200)
  rc_frame : no_overlap (rc, 192) (S, 128)
  rc_state : no_overlap (rc, 192) (a, 200)

/-- The regions of a call of `sha3_keccak_f1600_x1_sha3`, whose frame is at `S`. -/
structure sha3_keccak_f1600_x1_sha3_regions (a rc S : BitVec 64) (pc : Nat) : Prop where
  code_frame : no_overlap (BitVec.ofNat 64 pc, sha3_keccak_f1600_x1_sha3_mc.length) (S, 64)
  code_state : no_overlap (BitVec.ofNat 64 pc, sha3_keccak_f1600_x1_sha3_mc.length) (a, 200)
  frame_state : no_overlap (S, 64) (a, 200)
  rc_frame : no_overlap (rc, 192) (S, 64)
  rc_state : no_overlap (rc, 192) (a, 200)

end FrodoAsm.Arm
