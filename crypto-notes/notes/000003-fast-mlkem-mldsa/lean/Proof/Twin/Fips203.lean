import Proof.Twin.Fips202
/-!
# ML-KEM on lists

The forms with which the proofs compute; `Kem.lean` proves them equal to those of note 000014. Algorithms 3 to 18 and the checks of section 7. An array is a list, and `x[i]!` its entry `i`. The loop of SampleNTT has
no bound, so it is a relation; the algorithms that call it take the matrix as an argument, and `KeyGen`, `Encaps` and
`Decaps` require that it is the one sampled from the seed.
-/
namespace PQ.Spec.Kem

abbrev q : Nat := 3329
abbrev Zq := Fin q
abbrev Poly := List Zq
abbrev Bytes := List Byte

structure Params where
  (k η₁ η₂ du dv : Nat)
  deriving DecidableEq

def p512 : Params := ⟨2, 3, 2, 10, 4⟩
def p768 : Params := ⟨3, 2, 2, 10, 4⟩
def p1024 : Params := ⟨4, 2, 2, 11, 5⟩

/-- `B[a : b]`. -/
def slice (B : Bytes) (a b : Nat) : Bytes := (B.take b).drop a

variable [Perm]

/-! ## 4.1 -/

def PRF (η : Nat) (s : Bytes) (b : Nat) : Bytes := shake256Take (s ++ [BitVec.ofNat 8 b]) (64 * η)
def H (s : Bytes) : Bytes := sha3 32 s
def J (s : Bytes) : Bytes := shake256Take s 32
def G (c : Bytes) : Bytes × Bytes := ((sha3 64 c).take 32, (sha3 64 c).drop 32)

/-! ## 4.2.1 -/

/-- The number with the bits `b 0, …, b (n - 1)`. -/
def ofBits (b : Nat → Nat) (n : Nat) : Nat := ((List.range n).map fun j => b j * 2 ^ j).sum

/-- Algorithm 3. -/
def bitsToBytes (b : List Nat) : Bytes :=
  (List.range (b.length / 8)).map fun i => BitVec.ofNat 8 (ofBits (fun j => b[8 * i + j]!) 8)

/-- Algorithm 4. -/
def bytesToBits (B : Bytes) : List Nat := B.flatMap fun c => (List.range 8).map fun j => c.toNat / 2 ^ j % 2

/-- The integer nearest to `a / b`, with ties rounded up (2.3). -/
def roundDiv (a b : Nat) : Nat := (2 * a + b) / (2 * b)

def compress (d : Nat) (x : Zq) : Nat := roundDiv (2 ^ d * x.val) q % 2 ^ d
def decompress (d : Nat) (y : Nat) : Zq := Fin.ofNat q (roundDiv (q * y) (2 ^ d))

/-- Algorithm 5, on integer representatives of the entries. -/
def byteEncode (d : Nat) (F : List Nat) : Bytes :=
  bitsToBytes (F.flatMap fun a => (List.range d).map fun j => a / 2 ^ j % 2)

/-- Algorithm 6, before the reduction modulo `m`, which changes nothing for `d < 12`. -/
def byteDecode (d : Nat) (B : Bytes) : List Nat :=
  let b := (bytesToBits B).toArray
  (List.range 256).map fun i => ofBits (fun j => b[i * d + j]!) d

def byteEncode12 (f : Poly) : Bytes := byteEncode 12 (f.map (·.val))
def byteDecode12 (B : Bytes) : Poly := (byteDecode 12 B).map (Fin.ofNat q)

/-! ## 4.2.2 -/

/-- Steps 5 to 15 of Algorithm 7, on bytes `3 t` to `3 t + 2` of the stream `s`. -/
def sampleStep (s : Nat → Byte) (t : Nat) (a : Poly) : Poly :=
  let C := fun i => (s (3 * t + i)).toNat
  let d₁ := C 0 + 256 * (C 1 % 16)
  let d₂ := C 1 / 16 + 16 * C 2
  let a := if d₁ < q then a ++ [Fin.ofNat q d₁] else a
  if d₂ < q ∧ a.length < 256 then a ++ [Fin.ofNat q d₂] else a

/-- The loop of Algorithm 7, entered at iteration `t` with the entries `a`, ends with `out`. -/
inductive SampleLoop (s : Nat → Byte) : (t : Nat) → (a out : Poly) → Prop
  | done {t a} : ¬ a.length < 256 → SampleLoop s t a a
  | turn {t a out} : a.length < 256 → SampleLoop s (t + 1) (sampleStep s t a) out → SampleLoop s t a out

/-- Algorithm 7: `SampleNTT(B)` returns `a`. -/
def SampleNTT (B : Bytes) (a : Poly) : Prop := SampleLoop (shake128 B) 0 [] a

/-- Algorithm 8. -/
def samplePolyCBD (η : Nat) (B : Bytes) : Poly :=
  let b := (bytesToBits B).toArray
  (List.range 256).map fun i =>
    let x := ((List.range η).map fun j => b[2 * i * η + j]!).sum
    let y := ((List.range η).map fun j => b[2 * i * η + η + j]!).sum
    Fin.ofNat q x - Fin.ofNat q y

/-! ## 4.3 -/

def bitRev7 (i : Nat) : Nat := ofBits (fun j => i / 2 ^ (6 - j) % 2) 7

def ζpow (e : Nat) : Zq := Fin.ofNat q (17 ^ e)

/-- The values of `start` for a given `len`, and of `j`. -/
def starts (len : Nat) : List Nat := (List.range (128 / len)).map (2 * len * ·)
def within (start len : Nat) : List Nat := (List.range len).map (start + ·)

section
/- The transforms add, subtract and multiply by constants only. They are written for any type with these operations,
so that they can also be run on linear forms. -/
variable {α : Type} [Add α] [Sub α] [SMul Zq α] [Inhabited α]

instance : SMul Zq Zq := ⟨(· * ·)⟩

/-- Algorithm 9. -/
def ntt (f : List α) : List α :=
  ([128, 64, 32, 16, 8, 4, 2].foldl (init := (f, 1)) fun s len =>
    (starts len).foldl (init := s) fun (f, i) start =>
      let zeta := ζpow (bitRev7 i)
      ((within start len).foldl (init := f) fun f j =>
        let t := zeta • f[j + len]!
        let f := f.set (j + len) (f[j]! - t)
        f.set j (f[j]! + t), i + 1)).1

/-- Algorithm 10. -/
def nttInv (f : List α) : List α :=
  (([2, 4, 8, 16, 32, 64, 128].foldl (init := (f, 127)) fun s len =>
    (starts len).foldl (init := s) fun (f, i) start =>
      let zeta := ζpow (bitRev7 i)
      ((within start len).foldl (init := f) fun f j =>
        let t := f[j]!
        let f := f.set j (t + f[j + len]!)
        f.set (j + len) (zeta • (f[j + len]! - t)), i - 1)).1).map ((3303 : Zq) • ·)
end

/-- Algorithm 12. -/
def baseCaseMultiply (a₀ a₁ b₀ b₁ γ : Zq) : Zq × Zq := (a₀ * b₀ + a₁ * b₁ * γ, a₀ * b₁ + a₁ * b₀)

def γ (i : Nat) : Zq := ζpow (2 * bitRev7 i + 1)

/-- Algorithm 11. -/
def multiplyNTTs (f g : Poly) : Poly :=
  (List.range 128).flatMap fun i =>
    let c := baseCaseMultiply f[2 * i]! f[2 * i + 1]! g[2 * i]! g[2 * i + 1]! (γ i)
    [c.1, c.2]

def add (f g : Poly) : Poly := List.zipWith (· + ·) f g
def sub (f g : Poly) : Poly := List.zipWith (· - ·) f g

/-- The sum of the products `f i ∘ g i`, `i < k` (2.4.7). -/
def dot (k : Nat) (f g : Nat → Poly) : Poly :=
  (List.range k).foldl (fun s i => add s (multiplyNTTs (f i) (g i))) (List.replicate 256 0)

/-! ## 5 -/

abbrev Matrix := Nat → Nat → Poly

/-- Steps 3 to 7 of Algorithm 13, 4 to 8 of Algorithm 14. -/
def Expands (k : Nat) (ρ : Bytes) (A : Matrix) : Prop :=
  ∀ i < k, ∀ j < k, SampleNTT (ρ ++ [BitVec.ofNat 8 j, BitVec.ofNat 8 i]) (A i j)

def noise (η : Nat) (σ : Bytes) (N : Nat) : Poly := samplePolyCBD η (PRF η σ N)

/-- Step 1 of Algorithm 13. -/
def seeds (P : Params) (d : Bytes) : Bytes × Bytes := G (d ++ [BitVec.ofNat 8 P.k])

/-- Algorithm 13. -/
def pkeKeyGen (P : Params) (A : Matrix) (d : Bytes) : Bytes × Bytes :=
  let (ρ, σ) := seeds P d
  let ŝ := (List.range P.k).map fun i => ntt (noise P.η₁ σ i)
  let ê := (List.range P.k).map fun i => ntt (noise P.η₁ σ (P.k + i))
  let t := (List.range P.k).map fun i => add (dot P.k (A i) (ŝ[·]!)) ê[i]!
  (t.flatMap byteEncode12 ++ ρ, ŝ.flatMap byteEncode12)

/-- Piece `i` of `n` bytes. -/
def piece (B : Bytes) (n i : Nat) : Bytes := slice B (n * i) (n * i + n)

/-- Step 3 of Algorithm 14. -/
def seedOf (P : Params) (ek : Bytes) : Bytes := slice ek (384 * P.k) (384 * P.k + 32)

/-- Algorithm 14. -/
def pkeEncrypt (P : Params) (A : Matrix) (ek m r : Bytes) : Bytes :=
  let t := fun i => byteDecode12 (piece ek 384 i)
  let ŷ := (List.range P.k).map fun i => ntt (noise P.η₁ r i)
  let e₁ := fun i => noise P.η₂ r (P.k + i)
  let e₂ := noise P.η₂ r (2 * P.k)
  let u := (List.range P.k).map fun i => add (nttInv (dot P.k (A · i) (ŷ[·]!))) (e₁ i)
  let μ := (byteDecode 1 m).map (decompress 1)
  let v := add (add (nttInv (dot P.k t (ŷ[·]!))) e₂) μ
  (u.flatMap fun f => byteEncode P.du (f.map (compress P.du))) ++ byteEncode P.dv (v.map (compress P.dv))

/-- Algorithm 15. -/
def pkeDecrypt (P : Params) (dk c : Bytes) : Bytes :=
  let u := fun i => (byteDecode P.du (piece c (32 * P.du) i)).map (decompress P.du)
  let v := (byteDecode P.dv (slice c (32 * P.du * P.k) (32 * (P.du * P.k + P.dv)))).map (decompress P.dv)
  let ŝ := fun i => byteDecode12 (piece dk 384 i)
  let w := sub v (nttInv (dot P.k ŝ fun i => ntt (u i)))
  byteEncode 1 (w.map (compress 1))

/-! ## 6 -/

/-- Algorithm 16: `(ek, dk)`. -/
def keyGenWith (P : Params) (A : Matrix) (d z : Bytes) : Bytes × Bytes :=
  let (ek, dk) := pkeKeyGen P A d
  (ek, dk ++ ek ++ H ek ++ z)

/-- Algorithm 17: `(K, c)`. -/
def encapsWith (P : Params) (A : Matrix) (ek m : Bytes) : Bytes × Bytes :=
  let (K, r) := G (m ++ H ek)
  (K, pkeEncrypt P A ek m r)

def ekOf (P : Params) (dk : Bytes) : Bytes := slice dk (384 * P.k) (768 * P.k + 32)
def hashOf (P : Params) (dk : Bytes) : Bytes := slice dk (768 * P.k + 32) (768 * P.k + 64)

/-- Algorithm 18. -/
def decapsWith (P : Params) (A : Matrix) (dk c : Bytes) : Bytes :=
  let z := slice dk (768 * P.k + 64) (768 * P.k + 96)
  let m := pkeDecrypt P (slice dk 0 (384 * P.k)) c
  let (K, r) := G (m ++ hashOf P dk)
  if c ≠ pkeEncrypt P A (ekOf P dk) m r then J (z ++ c) else K

def KeyGen (P : Params) (d z ek dk : Bytes) : Prop :=
  ∃ A, Expands P.k (seeds P d).1 A ∧ (ek, dk) = keyGenWith P A d z

def Encaps (P : Params) (ek m K c : Bytes) : Prop :=
  ∃ A, Expands P.k (seedOf P ek) A ∧ (K, c) = encapsWith P A ek m

def Decaps (P : Params) (dk c K : Bytes) : Prop :=
  ∃ A, Expands P.k (seedOf P (ekOf P dk)) A ∧ K = decapsWith P A dk c

/-! ## 7.2, 7.3 -/

def ekValid (P : Params) (ek : Bytes) : Bool :=
  ek.length = 384 * P.k + 32 &&
    ((List.range P.k).flatMap fun i => byteEncode12 (byteDecode12 (piece ek 384 i))) = slice ek 0 (384 * P.k)

def dkValid (P : Params) (dk : Bytes) : Bool := dk.length = 768 * P.k + 96 && H (ekOf P dk) = hashOf P dk

def cValid (P : Params) (c : Bytes) : Bool := c.length = 32 * (P.du * P.k + P.dv)

end PQ.Spec.Kem
