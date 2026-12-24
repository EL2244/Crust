import OnLists.Base
/-! ML-DSA (FIPS 204) on lists of numbers and on functions, by the definitions of note 000014. What that note does not have is
written here: samplers that read a bounded part of their streams, and a verifier that asks H and G as oracles. -/
namespace OnLists
open Standards Standards.Fips204

/-! ## Rounding, on any integer and for either value of γ₂ -/

@[irreducible] def norm (r : Int) : Nat := ‖r mod q‖∞
@[irreducible] def power2Round (r : Int) : Int × Int := Power2Round (r mod q)
/-- A parameter set with this γ₂. -/
abbrev withGamma (γ : Int) : ParameterSet := if γ = (q - 1) / 88 then ML_DSA_44 else ML_DSA_65
@[irreducible] def highBits (γ r : Int) : Int := @HighBits (withGamma γ) (r mod q)
@[irreducible] def lowBits (γ r : Int) : Int := @LowBits (withGamma γ) (r mod q)
@[irreducible] def makeHint (γ z r : Int) : Bool := @MakeHint (withGamma γ) (z mod q) (r mod q)
@[irreducible] def useHint (γ : Int) (h : Bool) (r : Int) : Int := @UseHint (withGamma γ) h (r mod q)

/-! ## Encodings. Values outside the range of an algorithm are first reduced into it. -/

variable [P : ParameterSet]

@[irreducible] def pkEncode (ρ : List Nat) (t₁ : Nat → Nat → Nat) : List Nat :=
  nats (Fips204.pkEncode (fit 32 ρ) (rows k fun i j => (t₁ i j % 1024 : Nat)) fun i j => by
    simp only [rows, Fin.getElem_fin, Vector.getElem_ofFn, show 2 ^ (bitlen (q - 1) - d) - 1 = 1023 by decide +kernel]; omega)
@[irreducible] def w1Encode (w₁ : Nat → Nat → Int) : List Nat :=
  nats (Fips204.w1Encode (rows k fun i j => ((w₁ i j).toNat mod ((q - 1) / (2 * γ₂))).val) fun i j => by
    have := ((w₁ i j).toNat mod ((q - 1) / (2 * γ₂))).isLt
    simp only [rows, Fin.getElem_fin, Vector.getElem_ofFn]; omega)
/-- The empty string if h has more than ω ones. -/
@[irreducible] def sigEncode (ct : List Nat) (z : Nat → Nat → Int) (h : Nat → Nat → Bool) : List Nat :=
  if hω : ones (rows k h) ≤ ω then
    nats (Fips204.sigEncode (fit _ ct) (rows ℓ fun i j => γ₁ - ((γ₁ - z i j).toNat % (2 * γ₁) : Nat)) (rows k h) ⟨fun i j => by
      have : 0 < γ₁ := by have := P.range; omega
      have := Nat.mod_lt (γ₁ - z i j).toNat (show 0 < 2 * γ₁ by omega)
      simp only [rows, Fin.getElem_fin, Vector.getElem_ofFn]; omega, hω⟩)
  else []
@[irreducible] def sigC (σ : List Nat) : List Nat := nats (sigDecode (fit _ σ)).1
@[irreducible] def sigZ (σ : List Nat) : Nat → Nat → Int := cell 0 (sigDecode (fit _ σ)).2.1
@[irreducible] def sigH (σ : List Nat) : Option (Nat → Nat → Bool) := (sigDecode (fit _ σ)).2.2.map (cell false)

/-! ## Samplers on bounded streams (Appendix C asks for at least 894 and 221 bytes) -/

omit P in
/-- CoeffFromThreeBytes along a string: the values below q, in order. -/
def coeffs : List Nat → List Nat
  | b₀ :: b₁ :: b₂ :: s => ((CoeffFromThreeBytes (.ofNat 8 b₀) (.ofNat 8 b₁) (.ofNat 8 b₂)).map (·.val)).toList ++ coeffs s
  | _ => []
omit P in
/-- One step of Algorithm 29: c_i ← c_j, then c_j ← (-1)^h. -/
def sibStep (c : Nat → Int) (i j : Nat) (h : Bool) : Nat → Int :=
  fun n => if n = j then (if h then -1 else 1) else if n = i then c j else c n
/-- The loop of Algorithm 29 on a finite list of bytes. It returns the coefficients and the next position to fill. A byte above i
is skipped. When the bytes run out the loop stops, and positions that it has not filled stay 0. sign t is bit t of the first 8 bytes. -/
def sibLoop (sign : Nat → Bool) : List Nat → Nat → (Nat → Int) → (Nat → Int) × Nat
  | [], i, c => (c, i)
  | j :: rest, i, c =>
    if 256 ≤ i then (c, i)
    else if i < j then sibLoop sign rest i c
    else sibLoop sign rest (i + 1) (sibStep c i j (sign (i + τ - 256)))

/- H x n and G x n ask for the first n bytes of SHAKE256 and SHAKE128 on x. -/
universe u
variable {m : Type → Type u} [Monad m] (H G : List Nat → Nat → m (List Nat))

omit P in
/-- Algorithm 30 on 1,008 bytes. The stream ran out if there are fewer than 256 values. -/
def rejNTTPoly (seed : List Nat) : m (List Nat) := do
  let s ← G seed 1008
  pure ((coeffs s).take 256)
/-- Algorithm 32. Entry (r, s) of the matrix stands at place ℓ r + s. -/
def expandA (ρ : List Nat) : m (List (List Nat)) := (List.range (k * ℓ)).mapM fun n => rejNTTPoly G (ρ ++ [n % ℓ, n / ℓ])
/-- Algorithm 29 on n bytes: the coefficients, and the next place to fill, which is below 256 if the stream ran out. -/
def sampleInBall (n : Nat) (ct : List Nat) : m ((Nat → Int) × Nat) := do
  let s ← H ct n
  pure (sibLoop (fun t => (s.getD (t / 8) 0).testBit (t % 8)) (s.drop 8) (256 - τ) fun _ => 0)

/-- Steps 9 and 10 of Algorithm 8. -/
def w1Approx (Â : Vector (Vector Tq ℓ) k) (t₁ : Vector R k) (c : R) (z : Vector R ℓ) (h : Vector R₂ k) : Vector R k :=
  UseHint.vec h ((MatrixVectorNTT Â ((cast z).map NTT) -
    ScalarVectorNTT (NTT c.cast) ((cast (t₁.map (·.map (· * 2 ^ d)))).map NTT)).map NTTinv)

/-- Algorithm 8, after the tests of length of section 3.6.2, with n bytes for SampleInBall. The result is none if a stream ran out. -/
def verify (n : Nat) (pk M σ : List Nat) : m (Option Bool) := do
  if pk.length ≠ 32 + 32 * k * (bitlen (q - 1) - d) ∨ σ.length ≠ lam / 4 + ℓ * 32 * (1 + bitlen (γ₁ - 1)) + ω + k then
    return some false
  let (ρ, t₁) := pkDecode (fit _ pk)
  let (ct, z, h) := sigDecode (fit _ σ)
  let some h := h | return some false
  let A ← expandA G (nats ρ)
  let tr ← H pk 64
  let μ ← H (tr ++ M) 64
  let c ← sampleInBall H n (nats ct)
  if (∃ a ∈ A, a.length < 256) ∨ c.2 < 256 then return none
  let Â := .ofFn fun r => .ofFn fun s => .ofFn fun j => A[ℓ * r + s]![j.val]! mod q
  let w₁ := w1Approx Â t₁ (.ofFn (c.1 ·)) z h
  let ct' ← H (μ ++ nats (Fips204.w1Encode w₁ fun i j => by simpa [w₁, w1Approx, UseHint.vec] using UseHint_range ..)) (lam / 4)
  return some (‖z‖∞ < γ₁ - β ∧ nats ct = ct')
end OnLists
