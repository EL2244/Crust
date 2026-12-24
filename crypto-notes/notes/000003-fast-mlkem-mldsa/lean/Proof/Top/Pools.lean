import Proof.Top.Families
/-! # The Keccak routines of each target (written by tools/pools.py) -/
namespace PQ.Top
open PQ.Keccak

def avx2Pool : List (String × Family) := [
  ("fastpq_keccak_seed4_avx2", .seeds 4 4),
  ("fastpq_keccak_seed8_avx2", .seeds 4 8),
  ("fastpq_keccak_run4_avx2", .skips (sideBySide 4) 8 4 1 [0, 1]),
  ("fastpq_keccak_run4_avx2", .runs (sideBySide 4) 8 4 []),
  ("fastpq_keccak_run1_avx2", .runs withSpare 56 1 (List.range' 100 25)),
  ("fastpq_keccak_chain1_avx2", .chains withSpare 56 1 (List.range' 100 25)),
  ("fastpq_keccak_one136_avx2", .absorbs false 56 17),
  ("fastpq_keccak_one168_avx2", .absorbs false 56 21)]

def avx512yPool : List (String × Family) := [
  ("fastpq_keccak_seed4_avx512y", .seeds 4 4),
  ("fastpq_keccak_seed8_avx512y", .seeds 4 8),
  ("fastpq_keccak_run4_avx512y", .skips (sideBySide 4) 8 4 1 [0]),
  ("fastpq_keccak_run4_avx512y", .skips (sideBySide 4) 8 4 2 [1]),
  ("fastpq_keccak_run4_avx512y", .skips (sideBySide 4) 8 4 3 [0, 1]),
  ("fastpq_keccak_run4_avx512y", .runs (sideBySide 4) 8 4 []),
  ("fastpq_keccak_run1_avx512y", .runs (sideBySide 4) 8 1 []),
  ("fastpq_keccak_chain1_avx512y", .chains (sideBySide 4) 8 1 []),
  ("fastpq_keccak_one136_avx512y", .absorbs false 8 17),
  ("fastpq_keccak_one168_avx512y", .absorbs false 8 21)]

def avx512Pool : List (String × Family) := [
  ("fastpq_keccak_seed4_avx512", .seeds 8 4),
  ("fastpq_keccak_seed8_avx512", .seeds 8 8),
  ("fastpq_keccak_run8_avx512", .skips (sideBySide 8) 8 8 1 [0]),
  ("fastpq_keccak_run8_avx512", .skips (sideBySide 8) 8 8 2 [1]),
  ("fastpq_keccak_run8_avx512", .skips (sideBySide 8) 8 8 3 [0, 1]),
  ("fastpq_keccak_run8_avx512", .runs (sideBySide 8) 8 8 []),
  ("fastpq_keccak_run4_avx512", .skips (sideBySide 8) 8 4 1 [0]),
  ("fastpq_keccak_run4_avx512", .skips (sideBySide 8) 8 4 2 [1]),
  ("fastpq_keccak_run4_avx512", .skips (sideBySide 8) 8 4 3 [0, 1]),
  ("fastpq_keccak_run4_avx512", .runs (sideBySide 8) 8 4 []),
  ("fastpq_keccak_run1_avx512", .runs (sideBySide 8) 8 1 []),
  ("fastpq_keccak_chain1_avx512", .chains (sideBySide 8) 8 1 []),
  ("fastpq_keccak_one136_avx512", .absorbs false 8 17),
  ("fastpq_keccak_one168_avx512", .absorbs false 8 21)]

def zenPool : List (String × Family) := [
  ("fastpq_keccak_seed4_avx512", .seeds 8 4),
  ("fastpq_keccak_seed8_avx512", .seeds 8 8),
  ("fastpq_keccak_run8_zen", .skips (sideBySide 8) 8 8 1 [0]),
  ("fastpq_keccak_run8_zen", .skips (sideBySide 8) 8 8 2 [1]),
  ("fastpq_keccak_run8_zen", .skips (sideBySide 8) 8 8 3 [0, 1]),
  ("fastpq_keccak_run8_zen", .runs (sideBySide 8) 8 8 []),
  ("fastpq_keccak_run4_zen", .skips (sideBySide 8) 8 4 1 [0]),
  ("fastpq_keccak_run4_zen", .skips (sideBySide 8) 8 4 2 [1]),
  ("fastpq_keccak_run4_zen", .skips (sideBySide 8) 8 4 3 [0, 1]),
  ("fastpq_keccak_run4_zen", .runs (sideBySide 8) 8 4 []),
  ("fastpq_keccak_run1_zen", .runs (sideBySide 8) 8 1 []),
  ("fastpq_keccak_chain1_zen", .chains (sideBySide 8) 8 1 []),
  ("fastpq_keccak_one136_zen", .absorbs false 8 17),
  ("fastpq_keccak_one168_zen", .absorbs false 8 21)]

def neonPool : List (String × Family) := [
  ("fastpq_keccak_one136_neon", .absorbs true 192 17),
  ("fastpq_keccak_one168_neon", .absorbs true 192 21),
  ("fastpq_keccak_run3_neon", .runs (neon) 256 3 []),
  ("fastpq_keccak_run4_neon", .runs (neon) 256 4 [])]

def sha3Pool : List (String × Family) := [
  ("fastpq_keccak_one136_sha3", .absorbs true 192 17),
  ("fastpq_keccak_one168_sha3", .absorbs true 192 21),
  ("fastpq_keccak_run3_sha3", .runs (sha3) 256 3 [])]

def v2Pool : List (String × Family) := [
  ("fastpq_keccak_one136_v2", .absorbs true 192 17),
  ("fastpq_keccak_one168_v2", .absorbs true 192 21),
  ("fastpq_keccak_run3_v2", .runs (sha3) 256 3 [])]

def applePool : List (String × Family) := [
  ("fastpq_keccak_one136_apple", .absorbs true 176 17),
  ("fastpq_keccak_one168_apple", .absorbs true 176 21),
  ("fastpq_keccak_chain1_apple", .chains (apple) 176 1 (apple.places 1)),
  ("fastpq_keccak_run2_apple", .runs (apple) 176 2 []),
  ("fastpq_keccak_run3_apple", .runs (apple) 256 3 [])]

end PQ.Top
