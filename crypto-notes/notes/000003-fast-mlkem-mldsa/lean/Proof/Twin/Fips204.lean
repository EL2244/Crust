import Proof.Twin.Fips202
/-!
# ML-DSA on lists and integers

The form of FIPS 204 with which the proofs compute; `Proof.Twin.Dsa` proves it equal to that of note 000014. An element of ℤ_q is an integer representative, reduced where the
standard reduces. Messages are byte strings. A loop that need not terminate is a `partial_fixpoint` in `Option`: `none` means
that it does not terminate, and there is no bound on the number of iterations.
-/
namespace PQ.Spec.Dsa

/-- Table 1. -/
structure Params where
  (τ lam γ1 γ2 k l η ω : Nat)

def q : Nat := 8380417
def ζ : Nat := 1753
def d : Nat := 13
def Params.β (P : Params) : Nat := P.τ * P.η
def mldsa44 : Params := ⟨39, 128, 2 ^ 17, (q - 1) / 88, 4, 4, 2, 80⟩
def mldsa65 : Params := ⟨49, 192, 2 ^ 19, (q - 1) / 32, 6, 5, 4, 55⟩
def mldsa87 : Params := ⟨60, 256, 2 ^ 19, (q - 1) / 32, 8, 7, 2, 75⟩

/-! ## Notation (section 2.3) -/

/-- An element of R, R_q or T_q. -/
abbrev Poly := Vector Int 256

def Poly.at (w : Poly) (j : Nat) : Int := w.toArray.getD j 0
def Poly.put (w : Poly) (j : Nat) (v : Int) : Poly := w.setIfInBounds j v
def poly (f : Nat → Int) : Poly := Vector.ofFn fun j => f j
def Poly.map2 (f : Int → Int → Int) (a b : Poly) : Poly := poly fun j => f (a.at j) (b.at j)

def bitlen (a : Nat) : Nat := a.log2 + 1

/-- The element of (−α/2, α/2] that is congruent to m. -/
def modPM (m : Int) (α : Nat) : Int := if 2 * (m % α) ≤ α then m % α else m % α - α

/-- ‖v‖∞ ≥ b for a vector over R_q. -/
def normGe (v : List Poly) (b : Nat) : Bool := v.any fun w => w.toList.any fun x => b ≤ (modPM x q).natAbs

section
variable [Perm]

/-- H(m, n) of section 3.7. -/
def H (m : List Byte) (n : Nat) : List Byte := shake256Take m n

/-- A context of G or H that has absorbed its input, as the stream of its output bytes. -/
structure Xof where
  byte : Nat → Byte

def Xof.G (m : List Byte) : Xof := ⟨shake128 m⟩
def Xof.H (m : List Byte) : Xof := ⟨shake256 m⟩
def Xof.nat (x : Xof) (i : Nat) : Nat := (x.byte i).toNat

/-! Compiled code caches the first bytes. -/
def Xof.cached (f : Nat → Byte) (a : Array Byte) : Xof := ⟨fun i => if h : i < a.size then a[i] else f i⟩
omit [Perm] in
theorem Xof.cached_eq (f : Nat → Byte) (n : Nat) : Xof.cached f (take f n).toArray = ⟨f⟩ := by
  simp only [Xof.cached, Xof.mk.injEq]; funext i; simp [take]
def Xof.fastG (m : List Byte) : Xof := .cached (shake128 m) (shake128Take m 1007).toArray
def Xof.fastH (m : List Byte) : Xof := .cached (shake256 m) (shake256Take m 407).toArray
end
@[csimp] theorem Xof.G_eq : @Xof.G = @Xof.fastG := funext fun _ => funext fun _ => (Xof.cached_eq ..).symm
@[csimp] theorem Xof.H_eq : @Xof.H = @Xof.fastH := funext fun _ => funext fun _ => (Xof.cached_eq ..).symm

/-- `count` pieces of n elements. -/
def pieces {α : Type} (n : Nat) : (count : Nat) → List α → List (List α)
  | 0, _ => []
  | c + 1, l => l.take n :: pieces n c (l.drop n)

/-! ## Conversions (7.1) -/

/-- Algorithm 9 -/
def integerToBits : Nat → Nat → List Nat
  | _, 0 => []
  | x, α + 1 => x % 2 :: integerToBits (x / 2) α

/-- Algorithm 10 -/
def bitsToInteger (y : List Nat) : Nat := y.foldr (fun b x => 2 * x + b) 0

/-- Algorithm 11 -/
def integerToBytes : Nat → Nat → List Byte
  | _, 0 => []
  | x, α + 1 => .ofNat 8 (x % 256) :: integerToBytes (x / 256) α

/-- Algorithm 12 -/
def bitsToBytes (y : List Nat) : List Byte := (pieces 8 ((y.length + 7) / 8) y).map fun b => .ofNat 8 (bitsToInteger b)

/-- Algorithm 13 -/
def bytesToBits (z : List Byte) : List Nat := z.flatMap fun b => integerToBits b.toNat 8

/-- Algorithm 14 -/
def coeffFromThreeBytes (b0 b1 b2 : Nat) : Option Int :=
  let b2' := if b2 > 127 then b2 - 128 else b2
  let z := 2 ^ 16 * b2' + 2 ^ 8 * b1 + b0
  if z < q then some z else none

/-- Algorithm 15 -/
def coeffFromHalfByte (η b : Nat) : Option Int :=
  if η = 2 ∧ b < 15 then some (2 - (b % 5 : Nat)) else if η = 4 ∧ b < 9 then some (4 - b) else none

/-- Algorithm 16 -/
def simpleBitPack (w : Poly) (b : Nat) : List Byte :=
  bitsToBytes (w.toList.flatMap fun x => integerToBits x.toNat (bitlen b))

/-- Algorithm 17 -/
def bitPack (w : Poly) (a b : Nat) : List Byte :=
  bitsToBytes (w.toList.flatMap fun x => integerToBits ((b : Int) - x).toNat (bitlen (a + b)))

/-- Algorithm 18 -/
def simpleBitUnpack (v : List Byte) (b : Nat) : Poly :=
  let z := (pieces (bitlen b) 256 (bytesToBits v)).toArray
  poly fun i => bitsToInteger (z.getD i [])

/-- Algorithm 19 -/
def bitUnpack (v : List Byte) (a b : Nat) : Poly :=
  let z := (pieces (bitlen (a + b)) 256 (bytesToBits v)).toArray
  poly fun i => b - (bitsToInteger (z.getD i []) : Nat)

/-- Algorithm 20 -/
def hintBitPack (P : Params) (h : List Poly) : List Byte :=
  let y0 : List Byte := List.replicate (P.ω + P.k) 0
  let r := (List.range P.k).foldl (init := (y0, 0)) fun (y, index) i =>
    let (y, index) := (List.range 256).foldl (init := (y, index)) fun (y, index) j =>
      if (h.getD i 0).at j ≠ 0 then (y.set index (.ofNat 8 j), index + 1) else (y, index)
    (y.set (P.ω + i) (.ofNat 8 index), index)
  r.1

/-- Algorithm 21; `none` is ⊥. Lines 7 to 14 run for Index from First to y[ω + i] − 1. -/
def hintBitUnpack (P : Params) (y : List Byte) : Option (List Poly) := do
  let y (i : Nat) : Nat := (y.getD i 0).toNat
  let (h, index) ← (List.range P.k).foldlM (init := (([] : List Poly), 0)) fun (h, first) i => do
    if y (P.ω + i) < first ∨ y (P.ω + i) > P.ω then none
    let hi ← (List.range' first (y (P.ω + i) - first)).foldlM (init := (0 : Poly)) fun hi index =>
      if index > first ∧ y (index - 1) ≥ y index then none else some (hi.put (y index) 1)
    pure (h ++ [hi], y (P.ω + i))
  if (List.range' index (P.ω - index)).any fun i => y i ≠ 0 then none else pure h

/-! ## Encodings (7.2) -/

def t1Max : Nat := 2 ^ (bitlen (q - 1) - d) - 1

/-- Algorithm 22 -/
def pkEncode (ρ : List Byte) (t1 : List Poly) : List Byte := ρ ++ t1.flatMap (simpleBitPack · t1Max)

/-- Algorithm 23 -/
def pkDecode (P : Params) (pk : List Byte) : List Byte × List Poly :=
  (pk.take 32, (pieces (32 * (bitlen (q - 1) - d)) P.k (pk.drop 32)).map (simpleBitUnpack · t1Max))

structure SecretKey where
  (ρ K tr : List Byte)
  (s1 s2 t0 : List Poly)

/-- Algorithm 24 -/
def skEncode (P : Params) (s : SecretKey) : List Byte :=
  s.ρ ++ s.K ++ s.tr ++ s.s1.flatMap (bitPack · P.η P.η) ++ s.s2.flatMap (bitPack · P.η P.η) ++
    s.t0.flatMap (bitPack · (2 ^ (d - 1) - 1) (2 ^ (d - 1)))

/-- Algorithm 25 -/
def skDecode (P : Params) (sk : List Byte) : SecretKey :=
  let n := 32 * bitlen (2 * P.η)
  { ρ := sk.take 32, K := (sk.drop 32).take 32, tr := (sk.drop 64).take 64
    s1 := (pieces n P.l (sk.drop 128)).map (bitUnpack · P.η P.η)
    s2 := (pieces n P.k (sk.drop (128 + P.l * n))).map (bitUnpack · P.η P.η)
    t0 := (pieces (32 * d) P.k (sk.drop (128 + (P.l + P.k) * n))).map (bitUnpack · (2 ^ (d - 1) - 1) (2 ^ (d - 1))) }

/-- Algorithm 26 -/
def sigEncode (P : Params) (c : List Byte) (z h : List Poly) : List Byte :=
  c ++ z.flatMap (bitPack · (P.γ1 - 1) P.γ1) ++ hintBitPack P h

/-- Algorithm 27 -/
def sigDecode (P : Params) (σ : List Byte) : List Byte × List Poly × Option (List Poly) :=
  let n := 32 * (1 + bitlen (P.γ1 - 1))
  (σ.take (P.lam / 4), (pieces n P.l (σ.drop (P.lam / 4))).map (bitUnpack · (P.γ1 - 1) P.γ1),
    hintBitUnpack P (σ.drop (P.lam / 4 + P.l * n)))

/-- Algorithm 28 -/
def w1Encode (P : Params) (w1 : List Poly) : List Byte := w1.flatMap (simpleBitPack · ((q - 1) / (2 * P.γ2) - 1))

/-! ## Sampling (7.3); `pos` is the number of bytes squeezed so far -/

variable [Perm]

/-- Algorithm 29, lines 7 to 10: the position of the next byte that is at most i. -/
def nextAtMost (x : Xof) (i pos : Nat) : Option Nat :=
  if x.nat pos > i then nextAtMost x i (pos + 1) else some pos
partial_fixpoint

/-- Algorithm 29 -/
def sampleInBall (P : Params) (ρ : List Byte) : Option Poly := do
  let x := Xof.H ρ
  let h := bytesToBits (take x.byte 8)
  let r ← (List.range' (256 - P.τ) P.τ).foldlM (init := ((0 : Poly), 8)) fun (c, pos) i => do
    let pos ← nextAtMost x i pos
    let j := x.nat pos
    pure ((c.put i (c.at j)).put j ((-1) ^ h.getD (i + P.τ - 256) 0), pos + 1)
  pure r.1

def Poly.ofList (a : List Int) : Poly := let a := a.toArray; poly (a.getD · 0)

/-- Algorithm 30, lines 4 to 11; a has the j coefficients found so far. -/
def rejNTTLoop (x : Xof) (pos : Nat) (a : List Int) : Option Poly :=
  if a.length < 256 then
    rejNTTLoop x (pos + 3) (a ++ (coeffFromThreeBytes (x.nat pos) (x.nat (pos + 1)) (x.nat (pos + 2))).toList)
  else some (.ofList a)
partial_fixpoint

/-- Algorithm 30 -/
def rejNTTPoly (ρ : List Byte) : Option Poly := rejNTTLoop (.G ρ) 0 []

/-- Algorithm 31, lines 4 to 17 -/
def rejBoundedLoop (η : Nat) (x : Xof) (pos : Nat) (a : List Int) : Option Poly :=
  if a.length < 256 then
    let a := a ++ (coeffFromHalfByte η (x.nat pos % 16)).toList
    let a := if a.length < 256 then a ++ (coeffFromHalfByte η (x.nat pos / 16)).toList else a
    rejBoundedLoop η x (pos + 1) a
  else some (.ofList a)
partial_fixpoint

/-- Algorithm 31 -/
def rejBoundedPoly (P : Params) (ρ : List Byte) : Option Poly := rejBoundedLoop P.η (.H ρ) 0 []

/-- Algorithm 32 -/
def expandA (P : Params) (ρ : List Byte) : Option (List (List Poly)) :=
  (List.range P.k).mapM fun r => (List.range P.l).mapM fun s =>
    rejNTTPoly (ρ ++ integerToBytes s 1 ++ integerToBytes r 1)

/-- Algorithm 33 -/
def expandS (P : Params) (ρ : List Byte) : Option (List Poly × List Poly) := do
  let s1 ← (List.range P.l).mapM fun r => rejBoundedPoly P (ρ ++ integerToBytes r 2)
  let s2 ← (List.range P.k).mapM fun r => rejBoundedPoly P (ρ ++ integerToBytes (r + P.l) 2)
  pure (s1, s2)

/-- Algorithm 34 -/
def expandMask (P : Params) (ρ : List Byte) (μ : Nat) : List Poly :=
  let c := 1 + bitlen (P.γ1 - 1)
  (List.range P.l).map fun r => bitUnpack (H (ρ ++ integerToBytes (μ + r) 2) (32 * c)) (P.γ1 - 1) P.γ1

/-! ## High and low bits, hints (7.4) -/

/-- Algorithm 35 -/
def power2Round (r : Int) : Int × Int :=
  let rp := r % q
  let r0 := modPM rp (2 ^ d)
  ((rp - r0) / 2 ^ d, r0)

/-- Algorithm 36 -/
def decompose (γ2 : Nat) (r : Int) : Int × Int :=
  let rp := r % q
  let r0 := modPM rp (2 * γ2)
  if rp - r0 = q - 1 then (0, r0 - 1) else ((rp - r0) / (2 * γ2 : Nat), r0)

/-- Algorithms 37 and 38 -/
def highBits (γ2 : Nat) (r : Int) : Int := (decompose γ2 r).1
def lowBits (γ2 : Nat) (r : Int) : Int := (decompose γ2 r).2

/-- Algorithm 39 -/
def makeHint (γ2 : Nat) (z r : Int) : Int := if highBits γ2 r ≠ highBits γ2 (r + z) then 1 else 0

/-- Algorithm 40 -/
def useHint (γ2 : Nat) (h r : Int) : Int :=
  let m := (q - 1) / (2 * γ2)
  let (r1, r0) := decompose γ2 r
  if h = 1 ∧ r0 > 0 then (r1 + 1) % m else if h = 1 ∧ r0 ≤ 0 then (r1 - 1) % m else r1

/-! ## The NTT and arithmetic in the NTT domain (7.5, 7.6) -/

/-- Algorithm 43 -/
def bitRev8 (m : Nat) : Nat := bitsToInteger (integerToBits m 8).reverse

def zetas : Array Int := Array.ofFn fun m : Fin 256 => (ζ ^ bitRev8 m % q : Nat)

/-- The values of start for one len. -/
def starts (len : Nat) : List Nat := (List.range (256 / (2 * len))).map (2 * len * ·)

/-- Algorithm 41 -/
def ntt (w : Poly) : Poly :=
  let r := [128, 64, 32, 16, 8, 4, 2, 1].foldl (init := (w, 0)) fun s len =>
    (starts len).foldl (init := s) fun (w, m) start =>
      let m := m + 1
      let z := zetas.getD m 0
      ((List.range' start len).foldl (init := w) fun w j =>
        let t := z * w.at (j + len) % q
        let w := w.put (j + len) ((w.at j - t) % q)
        w.put j ((w.at j + t) % q), m)
  r.1

/-- Algorithm 42 -/
def nttInv (w : Poly) : Poly :=
  let r := [1, 2, 4, 8, 16, 32, 64, 128].foldl (init := (w, 256)) fun s len =>
    (starts len).foldl (init := s) fun (w, m) start =>
      let m := m - 1
      let z := -zetas.getD m 0
      ((List.range' start len).foldl (init := w) fun w j =>
        let t := w.at j
        let w := w.put j ((t + w.at (j + len)) % q)
        let w := w.put (j + len) ((t - w.at (j + len)) % q)
        w.put (j + len) (z * w.at (j + len) % q), m)
  r.1.map fun x => 8347681 * x % q

/-- Algorithms 44 and 45 -/
def addNTT : Poly → Poly → Poly := Poly.map2 fun a b => (a + b) % q
def multiplyNTT : Poly → Poly → Poly := Poly.map2 fun a b => a * b % q

/-- Algorithm 47 -/
def scalarVectorNTT (c : Poly) (v : List Poly) : List Poly := v.map (multiplyNTT c)

/-- Algorithm 48 -/
def matrixVectorNTT (M : List (List Poly)) (v : List Poly) : List Poly :=
  M.map fun row => (row.zip v).foldl (fun w (a, b) => addNTT w (multiplyNTT a b)) 0

/-- Coefficient by coefficient, on vectors. -/
def each (f : Int → Int) (v : List Poly) : List Poly := v.map (·.map f)
def each2 (f : Int → Int → Int) (u v : List Poly) : List Poly := List.zipWith (Poly.map2 f) u v

/-! ## The internal functions (6) -/

/-- Algorithm 6 -/
def keyGenInternal (P : Params) (ξ : List Byte) : Option (List Byte × List Byte) := do
  let x := H (ξ ++ integerToBytes P.k 1 ++ integerToBytes P.l 1) 128
  let (ρ, ρ', K) := (x.take 32, (x.drop 32).take 64, x.drop 96)
  let A ← expandA P ρ
  let (s1, s2) ← expandS P ρ'
  let t := each2 (· + ·) ((matrixVectorNTT A (s1.map ntt)).map nttInv) s2
  let (t1, t0) := (each (power2Round · |>.1) t, each (power2Round · |>.2) t)
  let pk := pkEncode ρ t1
  let tr := H pk 64
  pure (pk, skEncode P ⟨ρ, K, tr, s1, s2, t0⟩)

def ones (h : List Poly) : Nat := (h.map (·.toList.count 1)).sum

/-- Algorithm 7, lines 11 to 30 and 33: one attempt; the inner `none` is ⊥. -/
def attempt (P : Params) (s : SecretKey) (A : List (List Poly)) (μ ρ'' : List Byte) (κ : Nat) :
    Option (Option (List Byte)) := do
  let y := expandMask P ρ'' κ
  let w := (matrixVectorNTT A (y.map ntt)).map nttInv
  let w1 := each (highBits P.γ2) w
  let ct := H (μ ++ w1Encode P w1) (P.lam / 4)
  let c ← sampleInBall P ct
  let times (v : List Poly) := (scalarVectorNTT (ntt c) (v.map ntt)).map nttInv
  let z := each2 (· + ·) y (times s.s1)
  let r := each2 (· - ·) w (times s.s2)
  if normGe z (P.γ1 - P.β) || normGe (each (lowBits P.γ2) r) (P.γ2 - P.β) then return none
  let ct0 := times s.t0
  let h := each2 (makeHint P.γ2) (each (- ·) ct0) (each2 (· + ·) r ct0)
  if normGe ct0 P.γ2 || ones h > P.ω then return none
  return some (sigEncode P ct (each (modPM · q) z) h)

/-- Algorithm 7, lines 8 to 34 -/
def signLoop (P : Params) (s : SecretKey) (A : List (List Poly)) (μ ρ'' : List Byte) (κ : Nat) : Option (List Byte) := do
  match ← attempt P s A μ ρ'' κ with
  | some σ => pure σ
  | none => signLoop P s A μ ρ'' (κ + P.l)
partial_fixpoint

/-- Algorithm 7 with μ given (the note to line 6). -/
def signMu (P : Params) (sk μ rnd : List Byte) : Option (List Byte) := do
  let s := skDecode P sk
  let A ← expandA P s.ρ
  signLoop P s A μ (H (s.K ++ rnd ++ μ) 64) 0

/-- Algorithm 7 -/
def signInternal (P : Params) (sk M' rnd : List Byte) : Option (List Byte) :=
  signMu P sk (H ((skDecode P sk).tr ++ M') 64) rnd

/-- Algorithm 8 with μ given (the note to line 7). -/
def verifyMu (P : Params) (pk μ σ : List Byte) : Option Bool := do
  let (ρ, t1) := pkDecode P pk
  let (ct, z, h) := sigDecode P σ
  let some h := h | return false
  let A ← expandA P ρ
  let c ← sampleInBall P ct
  let w := (each2 (· - ·) (matrixVectorNTT A (z.map ntt))
    (scalarVectorNTT (ntt c) ((each (· * 2 ^ d) t1).map ntt))).map nttInv
  let w1 := each2 (useHint P.γ2) h w
  return !normGe z (P.γ1 - P.β) && ct == H (μ ++ w1Encode P w1) (P.lam / 4)

/-- Algorithm 8 -/
def verifyInternal (P : Params) (pk M' σ : List Byte) : Option Bool :=
  verifyMu P pk (H (H pk 64 ++ M') 64) σ

/-! ## The external functions (5), with their random bytes as arguments and contexts of at most 255 bytes -/

/-- M′ of Algorithms 2 and 3 -/
def formatted (ctx M : List Byte) : List Byte := integerToBytes 0 1 ++ integerToBytes ctx.length 1 ++ ctx ++ M

/-- Algorithms 2 and 3 -/
def sign (P : Params) (sk M ctx rnd : List Byte) : Option (List Byte) := signInternal P sk (formatted ctx M) rnd
def verify (P : Params) (pk M σ ctx : List Byte) : Option Bool := verifyInternal P pk (formatted ctx M) σ

end PQ.Spec.Dsa
