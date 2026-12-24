import NistP.Protocol.ApiExec
import NistP.Protocol.Rfc6979
/-!
# Hashing, and nonces with further data

The hash functions by the length of their values, and the generator of RFC 6979 with further data as in 3.6.
This file needs no library beyond Lean's core.
-/
namespace NistP.Exec.Rfc6979
variable (c : Params) (mac : Bytes → Bytes → Bytes) (hlen : Nat)

/-- Steps b to g, with `extra` after the digest in steps d and f. -/
def initWith (d : Nat) (h extra : Bytes) : State :=
  let data := beBytes c.bytes d ++ beBytes c.bytes (bits2int c h % c.n) ++ extra
  update mac (update mac ⟨zeros hlen, List.replicate hlen 1⟩ 0 data) 1 data

end NistP.Exec.Rfc6979

namespace NistP.Api
open NistP.Exec NistP.Hash

/-- SHA-384 for `hlen = 48`, else SHA-512. -/
def sha (hlen : Nat) (m : Bytes) : Bytes := if hlen = 48 then sha384 m else sha512 m
def hmacSha (hlen : Nat) (key m : Bytes) : Bytes := if hlen = 48 then hmacSha384 key m else hmacSha512 key m

end NistP.Api
