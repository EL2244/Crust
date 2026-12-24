import KnownAnswers
import Selection.Spec.Mqom.Seeded
/-! AES and SHAKE128 as the functions of MQOM, and the encoding of signatures with correlated trees. -/
open Faest (Bits Sig Prog toBits)
open Selection Selection.Mqom Test
variable {P : Params}

def blockAt (b : ByteArray) (start : Nat) : K := ⟨bitsAt 128 b start⟩

def xof (domain : UInt8) (x : Bits) (n : Nat) : BitVec n :=
  bitsAt n (shake128 (ByteArray.empty.push domain ++ packBits x) (n / 8))

def others (P : Params) : (scheme P).Others
  | .enc k p => ⟨aes128 k.val p.val⟩
  | .dec .. => (panic! "the scheme does not decrypt" : K)
  | .hash t x => xof (match t with | .xof0 => 0 | .hash3 => 3 | .xof5 => 5 | .xof6 => 6 | .hash7 => 7 | .xof8 => 8) x _

def functions (P : Params) : (scheme P).Functions
  | .other q => others P q
  | .g j x => xof (1 + j.val.toUInt8) x 256
  | .last ι μ _ => xof 4 (ι ++ μ) 256

def tailBytes (P : Params) (u : K) : ByteArray := bytes (u.val.setWidth P.tail)
def tailAt (P : Params) (b : ByteArray) (start : Nat) : K := ⟨(bitsAt P.tail b start).setWidth 128⟩

def serialize (σ : Signature P) : ByteArray :=
  (List.finRange P.tau).foldl (init := bytes σ.id ++ bytes σ.salt.val ++ bytes σ.nonce) fun acc e =>
    (σ.paths[e].toList ++ [σ.coms[e].1, σ.coms[e].2]).foldl (· ++ bytes ·.val) acc ++ tailBytes P σ.aux[e] ++
      bytes σ.α₁[e].val

def parse (P : Params) (b : ByteArray) : Option (Signature P) :=
  let size := 16 * (P.ell + 3) + P.tail / 8
  let entry (e j : Nat) := blockAt b (52 + size * e + 16 * j)
  if b.size ≠ 52 + size * P.tau then none else
  some ⟨bitsAt 256 b, blockAt b 32, bitsAt 32 b 48, .ofFn fun e => .ofFn fun h => entry e h,
    .ofFn fun e => (entry e P.ell, entry e (P.ell + 1)), .ofFn fun e => tailAt P b (52 + size * e + 16 * (P.ell + 2)),
    .ofFn fun e => blockAt b (52 + size * (e + 1) - 16)⟩
