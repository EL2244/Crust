import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Probability.Distributions.Uniform
import Fips204.Statement.Algorithms
import Digest.Ring

/-!
# The extractable digest: definitions and claims

Each key j has a public matrix with an upper block G_j (16 × 2) and a lower block G'_j (2 × 2) over
R_P = ℤ_P[X]/(X^256 + 1). A signature is written as a 2 × 6 matrix X_j of polynomials with small
coefficients, its digits. The digest of a set of signatures is ∑ G_j X_j over ∑ G'_j X_j, rounded.
In a security proof the lower blocks are G'_j = K G_j + E_j, with Λ added on the diagonal at one key.
Module-LWE hides this, and K then decodes the digits of that key from the digest alone.

The Module-LWE instance is not ML-DSA's own. It has rank 16 over R_P, a secret from CBD_1, errors from CBD_6
and two samples for each address, which makes 2 * 2^64 samples for addresses of 8 bytes. Games here hand over
whole tables. Each entry of a table that a reduction builds reads the samples and coins of its own address,
and in mix₁ one secret that all addresses share. So a reduction that forms entries on demand spends two
samples and at most 32 ring products on each address that a classical adversary reads; this count is not
part of the claims. Three duties fall on the scheme that uses the digest: it refuses a key
whose address gives no matrix, it covers each address at most once in a digest, and it keeps a digest to at most 4,096 signers.
-/

namespace Digest

open Finset Matrix

/-! ## Parameters and types -/

/-- The modulus: ML-DSA's prime times a second prime. -/
def P : ℕ := 8380417 * 8257537
/-- The decoding step. Digits take at most 1,655 values. -/
def Λ : ℕ := P / 1655
/-- The remainder that the relation allows in a coefficient of the digest. Honest rounding drops
l + 64 m with l < 64 and m < 2^16. The inner proof's circuit holds l in a low or a high digit, and a low one may reach 1,654, so
the allowance is 1,654 + 64 * 65,535. -/
def ρ : ℕ := 4195894
instance : NeZero P := ⟨by decide⟩

abbrev RZ := Poly 256 ℤ
abbrev RP := Poly 256 (ZMod P)
/-- Reduction modulo P, of a matrix of integer polynomials. -/
def red {m n : Type} (A : Matrix m n RZ) : Matrix m n RP := A.map (Poly.map (Int.castRingHom _))
/-- Each coefficient of f lies from a to b. -/
def Within (a b : ℤ) (f : RZ) : Prop := ∀ u, a ≤ f u ∧ f u ≤ b

/-- The 16 upper rows and the 2 lower rows. -/
abbrev Row := Fin 16 ⊕ Fin 2
/-- A key's matrix: toRows₁ is G and toRows₂ is G'. -/
abbrev KeyMatrix := Matrix Row (Fin 2) RP
abbrev Digits := Matrix (Fin 2) (Fin 6) RZ
/-- A digest, or an exact sum: toRows₁ is D and toRows₂ is D'. -/
abbrev Value := Matrix Row (Fin 6) RP
abbrev Trapdoor := Matrix (Fin 2) (Fin 16) RZ

/-- The greatest value of each digit. The last place holds no digit. -/
def bound : Matrix (Fin 2) (Fin 6) ℕ := !![1654, 1654, 1654, 1654, 1654, 1022; 1022, 1022, 1022, 1022, 255, 0]
def InRange (X : Digits) : Prop := ∀ c g, Within 0 (bound c g) (X c g)
/-- The digest has 107 entries: all but the lower one at the place that holds no digit. -/
def Used (t : Row) (g : Fin 6) : Prop := ¬ (t = .inr 1 ∧ g = 5)
instance (t : Row) (g : Fin 6) : Decidable (Used t g) := by unfold Used; infer_instance

/-! ## The relation, the trapdoor and the decoder -/

variable {ι : Type}

/-- The digits X j of the indices j in s open the digest D: they are in range, and their exact sum
is D plus a remainder from 0 to ρ in each coefficient. -/
def Opens (M : ι → KeyMatrix) (s : Finset ι) (D : Value) (X : ι → Digits) : Prop :=
  (∀ j ∈ s, InRange (X j)) ∧ ∃ τ : Matrix Row (Fin 6) RZ, ∀ t g, Used t g →
    Within 0 ρ (τ t g) ∧ D t g + red τ t g = (∑ j ∈ s, M j * red (X j)) t g

/-- K is a trapdoor for index j in a set s of at most 4,096 indices: K is ternary, and each lower
block is K G plus an error of size at most 6, plus Λ on the diagonal at j. -/
def IsTrapdoor [DecidableEq ι] (M : ι → KeyMatrix) (s : Finset ι) (j : ι) (K : Trapdoor) : Prop :=
  j ∈ s ∧ #s ≤ 4096 ∧ (∀ r t, Within (-1) 1 (K r t)) ∧
    ∀ i ∈ s, ∃ E : Matrix (Fin 2) (Fin 2) RZ, (∀ r c, Within (-6) 6 (E r c)) ∧
      (M i).toRows₂ = red K * (M i).toRows₁ + red E + if i = j then Λ • 1 else 0

/-- The middle of the range from 0 to b, as a polynomial with all coefficients equal. -/
def middle (b : ℕ) : RZ := .of fun _ => ((b + 1) / 2 : ℕ)

/-- The decoder reads the digest D and the sum G of the set's matrices. It moves digits and
remainders to the middle of their ranges, decrypts with K, and rounds to a multiple of Λ. -/
def decode (K : Trapdoor) (G : KeyMatrix) (D : Value) : Digits :=
  let C : Value := D + red (.of fun _ _ => middle ρ) - G * red (.of fun c g => middle (bound c g))
  let phase : Matrix (Fin 2) (Fin 6) RP := C.toRows₂ - (red K * C.toRows₁ :)
  .of fun c g => .of fun u => if bound c g = 0 then 0 else
    (ZMod.val (phase c g u + ((Λ * ((bound c g + 1) / 2) + Λ / 2 : ℕ) : ZMod P)) / Λ : ℕ)

/-- **Decoding.** Under a trapdoor for j, every opening of the digest has the decoded digits at j.
No chance of failure enters. -/
def Decoding : Prop :=
  ∀ {ι : Type} [DecidableEq ι] (M : ι → KeyMatrix) (s : Finset ι) (j : ι) (K : Trapdoor) (D : Value)
    (X : ι → Digits), IsTrapdoor M s j K → Opens M s D X → decode K (∑ i ∈ s, M i) D = X j

/-! ## The matrix of an address, and planting -/

/-- The hash output at an address, cut into 9,656 draws of 6 bytes. -/
abbrev Stream := Fin 9656 → Fin (2 ^ 48)
/-- The draws modulo 2^46 that lie below P, in order. -/
def kept (x : Stream) : List ℕ := (List.ofFn fun i => (x i).val % 2 ^ 46).filter (· < P)
/-- The rows in order, from 0 to 17. -/
def Row.number : Row → ℕ := Sum.elim (·.val) (16 + ·.val)
/-- Coefficient u of the entry (t, c) is kept draw 256 (2 t + c) + u. A stream that keeps fewer than
9,216 draws gives no matrix. -/
def matrixOf (x : Stream) : Option KeyMatrix :=
  if (kept x).length < 9216 then none else
    some (.of fun t c => .of fun u => ((kept x).getD (256 * (2 * t.number + c) + u) 0 : ℕ))
/-- The coefficients of a matrix, in the order of the draws. -/
def coefficients (G : KeyMatrix) : List ℕ :=
  (List.ofFn fun t : Fin 16 => Sum.inl t) ++ (List.ofFn fun r : Fin 2 => Sum.inr r) |>.flatMap fun t =>
    [0, 1].flatMap fun c => List.ofFn fun u => (G t c u).val
/-- Writes the values over the low 46 bits of the first kept draws. -/
def overwrite : List ℕ → List ℕ → List ℕ
  | d :: ds, v :: vs => if d % 2 ^ 46 < P then (d / 2 ^ 46 * 2 ^ 46 + v) :: overwrite ds vs
      else d :: overwrite ds (v :: vs)
  | ds, _ => ds
/-- The stream with G written into it. A stream with no matrix stays. -/
def plant (x : Stream) (G : KeyMatrix) : Stream :=
  if (kept x).length < 9216 then x else fun i =>
    .ofNat _ ((overwrite (List.ofFn fun i => (x i).val) (coefficients G)).getD i 0)

/-- **Planting.** The planted stream gives G, or nothing if the stream gave nothing, and a uniform
matrix written into a uniform stream leaves it uniform. -/
def Planting : Prop :=
  (∀ x G, matrixOf (plant x G) = (matrixOf x).map fun _ => G) ∧
    (PMF.uniformOfFintype (Stream × KeyMatrix)).map (fun z => plant z.1 z.2) = PMF.uniformOfFintype Stream

/-- The chance of the answer true. -/
noncomputable def chance (μ : PMF Bool) : ℝ := (μ true).toReal

/-- **Short streams are rare.** A uniform stream gives no matrix with a chance of at most 2^-240. -/
def RarelyShort : Prop :=
  chance ((PMF.uniformOfFintype Stream).map fun x => (matrixOf x).isNone) ≤ 2⁻¹ ^ 240

/-! ## Module-LWE and the planted table -/

/-- The coins of a polynomial with coefficients from the centred binomial distribution CBD_η. -/
abbrev Coins (η : ℕ) := Fin 256 → Fin η → Bool × Bool
instance (η : ℕ) : Fintype (Coins η) := inferInstance
instance : Fintype RP := inferInstance
def small {η : ℕ} (b : Coins η) : RZ := .of fun u => ∑ i, (((b u i).1.toNat : ℤ) - (b u i).2.toNat)
/-- ⟨k, a⟩ + e, for a secret k of rank 16 from CBD_1 and an error e from CBD_6. -/
def lwe (k : Fin 16 → Coins 1) (a : Fin 16 → RP) (e : Coins 6) : RP :=
  ∑ t, Poly.map (Int.castRingHom _) (small (k t)) * a t + Poly.map (Int.castRingHom _) (small e)
/-- One sample (a, b) for each index. -/
abbrev Samples (I : Type) := I → (Fin 16 → RP) × RP

variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]

/-- Samples under one secret, with uniform a and fresh errors. -/
noncomputable def realSamples (I : Type) [Fintype I] [DecidableEq I] : PMF (Samples I) :=
  (PMF.uniformOfFintype ((Fin 16 → Coins 1) × (I → (Fin 16 → RP) × Coins 6))).map fun z i =>
    ((z.2 i).1, lwe z.1 (z.2 i).1 (z.2 i).2)
/-- The advantage of a distinguisher against decisional Module-LWE. -/
noncomputable def mlweAdv (D : Samples I → PMF Bool) : ℝ :=
  |chance ((realSamples I).bind D) - chance ((PMF.uniformOfFintype (Samples I)).bind D)|

/-- The matrix whose column c is a c over the two values b 0 c and b 1 c. -/
def stack (a : Fin 2 → Fin 16 → RP) (b : Fin 2 → Fin 2 → RP) : KeyMatrix :=
  fromRows (.of fun t c => a c t) (.of b)
/-- A trapdoor K with a table of matrices, one for each address, with G' = K G + E. -/
noncomputable def world (A : Type) [Fintype A] [DecidableEq A] : PMF (Trapdoor × (A → KeyMatrix)) :=
  (PMF.uniformOfFintype ((Fin 2 → Fin 16 → Coins 1) × (A → Fin 2 → (Fin 16 → RP) × (Fin 2 → Coins 6)))).map
    fun z => (.of fun r t => small (z.1 r t), fun α =>
      stack (fun c => (z.2 α c).1) fun r c => lwe (z.1 r) (z.2 α c).1 ((z.2 α c).2 r))
/-- Adds Λ on the diagonal of the lower block at the address α. -/
def shift (α : A) : Equiv.Perm (A → KeyMatrix) := Equiv.addRight (Pi.single α (fromRows 0 (Λ • 1)))
/-- The first reduction puts the samples in the first lower row, and draws the second uniformly. -/
noncomputable def mix₀ (D : (A → KeyMatrix) → PMF Bool) (z : Samples (A × Fin 2)) : PMF Bool :=
  (PMF.uniformOfFintype (A → Fin 2 → RP)).bind fun y =>
    D fun α => stack (fun c => (z (α, c)).1) ![fun c => (z (α, c)).2, y α]
/-- The second reduction makes the first lower row under a secret of its own, and puts the samples
in the second. -/
noncomputable def mix₁ (D : (A → KeyMatrix) → PMF Bool) (z : Samples (A × Fin 2)) : PMF Bool :=
  (PMF.uniformOfFintype ((Fin 16 → Coins 1) × (A → Fin 2 → Coins 6))).bind fun y =>
    D fun α => stack (fun c => (z (α, c)).1)
      ![fun c => lwe y.1 (z (α, c)).1 (y.2 α c), fun c => (z (α, c)).2]

/-- **Hiding.** A test that tells the planted table from a uniform one breaks Module-LWE, with two
samples for each address, in one of two steps. -/
def Hiding : Prop :=
  ∀ {A : Type} [Fintype A] [DecidableEq A] (D : (A → KeyMatrix) → PMF Bool),
    |chance ((world A).bind fun w => D w.2) - chance ((PMF.uniformOfFintype (A → KeyMatrix)).bind D)| ≤
      mlweAdv (mix₀ D) + mlweAdv (mix₁ D)

/-- **Worlds give trapdoors.** For at most 4,096 indices at distinct addresses (a check of the scheme), K is a trapdoor for
j in the table shifted at the address of j. -/
def WorldTrapdoor : Prop :=
  ∀ {A ι : Type} [Fintype A] [DecidableEq A] [DecidableEq ι] (K : Trapdoor) (T : A → KeyMatrix)
    (addr : ι → A) (s : Finset ι) (j : ι), (K, T) ∈ (world A).support → Set.InjOn addr s → j ∈ s →
    #s ≤ 4096 → IsTrapdoor (fun i => shift (addr j) T (addr i)) s j K

/-! ## The digest as words -/

/-- 107 entries of 96 words each. -/
abbrev Words := Fin 10272 → BitVec 64
/-- The number of an entry: 16 g + t for the upper rows, and 96 + 6 c + g for the lower ones. -/
def entry (t : Row) (g : Fin 6) : ℕ := t.elim (16 * g + ·.val) (96 + 6 * ·.val + g)
/-- The row and the column of entry e. -/
def place (e : ℕ) : Row × Fin 6 :=
  if e < 96 then (.inl (.ofNat _ e), .ofNat _ (e / 16)) else (.inr (.ofNat _ ((e - 96) / 6)), .ofNat _ (e - 96))
/-- A 20-bit code for a value from 0 to 1,048,182: the top bit weighs 523,895. -/
def code (z : ℕ) : ℕ := if z < 2 ^ 19 then z else z - 523895 + 2 ^ 19
def uncode (y : ℕ) : ℕ := y % 2 ^ 19 + 523895 * (y / 2 ^ 19)
/-- A residue is l + 64 m + Ω t with l < 64. Rounding keeps 24 bits: the top 4 bits of the code of
m, and the code of t. -/
def Ω : ℕ := 64 * 1048183
def roundDown (x : ℕ) : ℕ := code (x % Ω / 64) / 2 ^ 16 + 16 * code (x / Ω)
def roundUp (y : ℕ) : ℕ := 64 * uncode (y % 16 * 2 ^ 16) + Ω * uncode (y / 16)
/-- Word 16 b + w of an entry holds nibble b of its coefficients 16 w to 16 w + 15. -/
def toWords (S : Value) : Words := fun ⟨i, _⟩ =>
  let f := S (place (i / 96)).1 (place (i / 96)).2
  .ofNat 64 (∑ k ∈ range 16, roundDown (f (.ofNat _ (16 * (i % 16) + k))).val / 16 ^ (i % 96 / 16) % 16 * 16 ^ k)
def ofWords (w : Words) : Value := .of fun t g => .of fun ⟨u, _⟩ =>
  let word (b : ℕ) := (w (.ofNat _ (96 * entry t g + 16 * b + u / 16))).toNat
  if Used t g then (roundUp (∑ b ∈ range 6, word b / 16 ^ (u % 16) % 16 * 16 ^ b) : ℕ) else 0

/-- **Rounding.** Digits in range open the digest that an honest party computes from them. -/
def Rounding : Prop :=
  ∀ {ι : Type} (M : ι → KeyMatrix) (s : Finset ι) (X : ι → Digits), (∀ j ∈ s, InRange (X j)) →
    Opens M s (ofWords (toWords (∑ j ∈ s, M j * red (X j)))) X

/-! ## Signatures as digits -/

open Fips204

/-- Digit i, from 0 to 10, stands in row i / 6 and column i % 6. -/
def digit (X : Digits) (i : ℕ) : RZ := X (.ofNat _ (i / 6)) (.ofNat _ i)
/-- The digits of a response z, a hint h and a challenge c. The code of z + 524,091 splits into a low
digit (0 to 4) and a high digit (5 to 9), and digit 10 holds six bits of h and two of c. -/
def digitsOf (z : Vector R 5) (h : Vector R2 6) (c : R) : Digits := .of fun r g => .of fun u =>
  let i := 6 * r.val + g.val
  let y := code ((z[i % 5]'(Nat.mod_lt _ (by decide)))[u] + 524091).toNat
  if i < 5 then (y % 1024 + 631 * (y / 2 ^ 19) : ℕ) else
  if i < 10 then (y / 1024 % 512 + 511 * (y / 2 ^ 19) : ℕ) else
  if i = 10 then (∑ k : Fin 6, (h[k][u]).toNat * 2 ^ k.val : ℕ) +
    (if c[u] = 1 then 64 else 0) + (if c[u] = -1 then 128 else 0) else 0
/-- The digits of a signature. It fails on another length, a malformed hint or a z out of range, and
where SampleInBall passes its bound. -/
def pack (H : Xof) (b : Bound) (sig : Bytes) : Option Digits := do
  let (ct, z, h) := sigDecode ml65 sig
  if sig.length ≠ ml65.sigLen ∨ ¬ norm z < ml65.gamma1 - ml65.beta then none
  return digitsOf z (← h) (← sampleInBall ml65 H b ct)
/-- The signature that digits give under a key and a formatted message: z, h and c are read back,
and the commitment hash is computed as the verifier computes it. Unlike the specification's Unpack, it does not test the bounds on the digits. A failure gives the empty string,
which the verifier rejects. -/
def unpack (H : Xof) (b : Bound) (pk M' : Bytes) (X : Digits) : Bytes :=
  let z : Vector R 5 := .ofFn fun m => .ofFn fun u => digit X m u + 1024 * digit X (5 + m) u - 524091
  let h : Vector R2 6 := .ofFn fun k => .ofFn fun u => (digit X 10 u).toNat.testBit k
  let c : R := .ofFn fun u => digit X 10 u / 64 % 2 - digit X 10 u / 128 % 2
  let (rho, t1) := pkDecode ml65 pk
  match expandA ml65 H b rho with
  | none => []
  | some A =>
    let w := (sub (matrixVectorNTT A ((modq z).map ntt))
      (scalarVectorNTT (ntt (toRq c)) ((modq (t1.map (·.map (· * 2 ^ d)))).map ntt))).map intt
    let w1 := Vector.zipWith (Vector.zipWith (useHint ml65)) h w
    let ct := H.h (H.h (H.h pk 64 ++ M') 64 ++ w1Encode ml65 w1) 48
    if (h.toList.map (·.count true)).sum > 55 then [] else sigEncode ml65 ct z h

/-- **Packing.** For each bound b on the loops, a signature that the verifier accepts under b packs under b into digits in range, which unpack under b to
the same signature. -/
def Packing : Prop :=
  ∀ (H : Xof) (b : Bound) (pk M' sig : Bytes), verifyInternal ml65 H b pk M' sig = some true →
    ∃ X, pack H b sig = some X ∧ InRange X ∧ unpack H b pk M' X = sig

end Digest
