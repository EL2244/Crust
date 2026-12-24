import Faest.Spec.AES
import Standards.Fips202
import Selection.Spec.Mqom.Seeded
/-! # MQOM with AES-128 and SHAKE128, and its encodings (Sections 2.5.6 and 2.6) -/
namespace Selection.Mqom
open Faest

def Tag.domain : Tag → Nat
  | xof0 => 0 | hash3 => 3 | xof5 => 5 | xof6 => 6 | hash7 => 7 | xof8 => 8

/-- SHAKE128 of a domain byte and the input. -/
def xof (domain : Nat) (x : Bits) (n : Nat) : BitVec n :=
  ofBits n (Standards.Fips202.SHAKE128 (toBits (BitVec.ofNat 8 domain) ++ x) n).toList

/-- The functions of the standard. The scheme does not call the inverse of the cipher, so it is any function `D`. -/
def standard (P : Params) (D : K → K → K) : (scheme P).Functions
  | .other (.enc k p) => ⟨aes 128 k.val p.val⟩
  | .other (.dec k c) => D k c
  | .other (.hash t x) => xof t.domain x _
  | .g j x => xof (1 + j) x 256
  | .last ι μ _ => xof 4 (ι ++ μ) 256

variable {P : Params}

/-- With the functions of the standard, the program draws no coins and outputs `a`. -/
def Gives {α : Type} (D : K → K → K) (p : Prog (scheme P).All α) (a : α) : Prop :=
  p.lift (S' := Sig.empty) (fun q => .pure (standard P D q)) = .pure a

/-- Block number `i` of a string. -/
def blockAt (x : Bits) (i : Nat) : K := ⟨ofBits 128 (x.drop (128 * i))⟩

def PK.parse (P : Params) (seed y : Bits) : PK P := ⟨ofBits 256 seed, .ofFn fun j => elem (ofBits 256 y) j⟩

/-- The encoding of a signature, for the sets over `F₁₆`. -/
def Signature.bits (σ : Signature P) : Bits :=
  toBits σ.id ++ toBits σ.salt.val ++ toBits σ.nonce ++ (List.finRange P.tau).flatMap fun e =>
    (σ.paths[e].toList ++ [σ.coms[e].1, σ.coms[e].2, σ.aux[e], σ.α₁[e]]).flatMap fun u => toBits u.val

/-- Its inverse. A string of another length is no signature. -/
def Signature.parse (P : Params) (x : Bits) : Option (Signature P) :=
  let entry (e j : Nat) := blockAt (x.drop 416) ((P.ell + 4) * e + j)
  if x.length ≠ 416 + 128 * (P.ell + 4) * P.tau then none else
  some ⟨ofBits 256 x, blockAt x 2, ofBits 32 (x.drop 384), .ofFn fun e => .ofFn fun h => entry e h,
    .ofFn fun e => (entry e P.ell, entry e (P.ell + 1)), .ofFn fun e => entry e (P.ell + 2),
    .ofFn fun e => entry e (P.ell + 3)⟩

/-- `μ = Hash₃(msg)` -/
def digest (P : Params) (msg : Bits) : Prog (scheme P).All Bits := do
  pure (toBits (← (scheme P).others (hash .hash3 msg)))

/-- `preSeeded` on given coins, then `Fin`. -/
def signWith (pk : PK P) (w : Vector K 2) (seed salt : K) (msg : Bits) : Prog (scheme P).All (Option (Signature P)) := do
  let p ← (scheme P).others do preFrom pk w salt (← tabulate P.tau fun e => dm (nodeKey P salt e P.ell) seed)
  (scheme P).fin p (← digest P msg)

end Selection.Mqom
