import Kem.Fips203
/-! ML-KEM of the games on the seed 0, 1, …, 63 and the coins 0, 1, …, 31: a hash of keys and ciphertext, the key, and the key after a changed byte.
A stock library gives the same public key and decapsulates both ciphertexts to these keys. The parameter sets are those that the label names. -/
namespace Threshold.Kem
#guard
  let num (b : List Nat) := b.foldr (fun x r => x + 256 * r) 0
  let (ek, dk) := keyGen (List.range 64)
  let (K, c) := encaps ek (List.range 32)
  checkKey ek ∧ !checkKey (255 :: 255 :: ek.drop 2) ∧ decaps dk c = K ∧
  [sha3.H (ek ++ dk ++ c), K, decaps dk (c.set 0 (255 - c.headD 0))].map num = if dsa.k = 8 then
    [0x419775b95a6d8f5a05af424009ffd334c38b10ffadae8e6edcb81d61b36f1c48, 0x579b6aa947ce0a4189de6e64d9ae69f0391bec675ac6379a1e86259acd888a73,
      0xd4fc9dd78f100ff24e8060bc18c3cf68db7e191b8f5a05e4dd9e4feb7d75a5d6] else
    [0x4c8ac41d9cc9aa8c6b1ba01cdd28e793f3507e6e368be6cd96308d2408b2f664, 0xdcfb593cdfdf8bf1039e96f16746ee7a6f37627fc60f1b910a705dbcb058f542,
      0x51a8ed3d453c0821ac0faa4ad8848a8edca639fa621e2517d6eb22a8b2f508ae]
#guard (Keccak.custom.drop 12).take 2 = [48 + dsa.k, 48 + dsa.ℓ]
end Threshold.Kem
