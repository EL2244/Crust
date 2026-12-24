import LedgerRules.QuadSlotBytes
/-! The shared ledger's hashes, against published vectors and against the records of the page's code. -/
namespace LedgerRules.ChainCircuits.HashVectors

def word (n : Nat) : W4 := ⟨.ofNat n, .ofNat (n >>> 64), .ofNat (n >>> 128), .ofNat (n >>> 192)⟩
/-- the word whose bytes are written in x from the left -/
def hex (x : Nat) : W4 := word ((List.range 32).foldl (fun r i => r * 256 + x >>> (8 * i) % 256) 0)
/-- TurboSHAKE128 of the empty message (RFC 9861, section 5), and BLAKE3 of the bytes 0 to 127 (its official vectors) -/
theorem hash_vectors :
    QuadByteHash.p12 (0x1F :: List.replicate 19 0 ++ [0x8000000000000000]) = hex 0x1E415F1C5983AFF2169217277D17BB538CD945A397DDEC541F1CE41AF2C1B74C ∧
    ByteBridge.hash ((List.range 4).map fun j => word ((List.range 32).foldr (fun i r => r * 256 + (32 * j + i)) 0)) =
      hex 0xf17e570564b26578c33bb7f44643f539624b05df1a76c81f30acd548c44b45ef := by rw [QuadByteHash.p12_eq_fast]; decide +kernel

/-- The record of n words equals the one in files/record_vectors.out, as in record_vectors of filing-rules. -/
theorem ledger_records : let o := opsQuad 1 .z (word 7)
    [5, 13].map (fun n => linkQuad (val o) (word 99) 7 6 (topQuad o (sortW o ((List.range n).map fun i => word ((i+1) * 0x9E3779B97F4A7C15^4))))) =
    [0x2ddeea2997700576c6b0b7cb377da17be3be87dbc8b66e2e3d20e6a734c527ea, 0x5c1a0fd87f0e1a78388b701c7e1a802f4b1b165952d65273fb2d0d908ec7529d].map word := by
  rw [opsQuad, QuadByteHash.p12_eq_fast]; decide +kernel
end LedgerRules.ChainCircuits.HashVectors
#print axioms LedgerRules.ChainCircuits.HashVectors.hash_vectors
#print axioms LedgerRules.ChainCircuits.HashVectors.ledger_records
