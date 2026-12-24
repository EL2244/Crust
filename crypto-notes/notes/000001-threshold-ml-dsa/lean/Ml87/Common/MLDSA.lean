import Common.Oracle
import Common.Standard.Forms
-- A copy of `Common.MLDSA` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # ML-DSA-87 in algebraic form

This is FIPS 204 at the level at which security proofs read it: ring elements in place of byte strings, products in
`R_q` in place of the number-theoretic transform, and decoded signatures. Inputs of the hash `H` are the standard's own
byte strings. Algorithm numbers are those of FIPS 204. Rounding, hints and the two encodings are the functions of note
000014, on the types of this file. The library `Fips204` holds the standard on bytes, and
`Ml87.agrees` ties its verifier to `accepts 75`.

Parameters: `q = 8380417`, an 8 by 7 matrix, `η = 2`, `τ = 60`, `β = 120`, `γ₁ = 2^19 = 524288`,
`γ₂ = (q - 1)/32 = 261888`, `d = 13`, `ω = 75`. SampleInBall reads at most the 256 bytes of one answer of `H`. If they
run out, it keeps a lighter challenge, where the standard reads on. For a uniform answer this has a probability under
`2^-331` (`Fips204.Main.ballExact` with `Fips204.Main.rare`). -/
noncomputable section
namespace Common
open Classical Finset Function
open Standards.Fips204 (ML_DSA_87 Power2Round Decompose UseHint HighBits LowBits MakeHint)
/-- 64 bytes, the length of `tr` and `μ`. -/
abbrev Dig := Fin 64 → Fin 256
/-- 48 bytes, the length of an opening. The hash `c~` has 64 bytes. -/
abbrev Seed := Fin 48 → Fin 256
/-- The seed `ρ` of the public matrix. -/
abbrev Rho := Fin 32 → Fin 256
/-- A vector of `n` ring elements, held flat: coefficient `k` of element `i` stands at place `256 i + k`. -/
abbrev Vec (n : ℕ) (S : Type) := Fin (n * 256) → S
/-- The public matrix `A`: row, column, coefficient. -/
abbrev Mat := Fin 8 → Fin 7 → Fin 256 → Fq
/-- A key `(s₁, s₂)` or a nonce `(y, y')`, over the integers. -/
abbrev Pair := Vec 7 ℤ × Vec 8 ℤ
/-- A vector of `m`-bit values, one for each coefficient of `w`. -/
abbrev Pad (m : ℕ) := Vec 8 (ZMod (2 ^ m))
variable {Q Q' α β σ S : Type} {R : Q → Type} {R' : Q' → Type} {n m : ℕ} [CommRing S]

/-! ## Arithmetic -/
/-- Coefficient `k` of the product of `a` with element `j` of `v`, in `S[X]/(X^256 + 1)`. -/
def ringMul (a : Fin 256 → S) (v : Vec n S) (j : Fin n) (k : Fin 256) : S :=
  ∑ e, (if e ≤ k then a (k - e) else -a (k - e)) * v (finProdFinEquiv (j, e))
/-- The product `A v`. -/
def Mat.app (A : Mat) (v : Vec 7 Fq) : Vec 8 Fq := fun c => ∑ j, ringMul (A c.divNat j) v j c.modNat
/-- The product `c v` of one ring element with each element of `v`. -/
def scale (c : Fin 256 → ℤ) (v : Vec n S) : Vec n S := fun i => ringMul (fun k => (c k : S)) v i.divNat i.modNat
/-- The product of `X^g` with each element of `v`, for `g` in `[0, 512)`. -/
def rot (g : ZMod 512) (v : Vec n S) : Vec n S :=
  scale (fun k => if g.val = k then 1 else if g.val = k + 256 then -1 else 0) v
def modq (v : Vec n ℤ) : Vec n Fq := fun i => v i
/-- The representatives in `[-(q - 1)/2, (q - 1)/2]`. -/
def centred (v : Vec n Fq) : Vec n ℤ := fun i => (v i).valMinAbs
/-- `A s₁ + s₂`. -/
def image (A : Mat) (s : Pair) : Vec 8 Fq := A.app (modq s.1) + modq s.2
/-- The infinity norm. -/
def size (v : Fin n → ℤ) : ℕ := univ.sup fun i => (v i).natAbs
/-- The first `m` bytes of an answer of the hash. -/
def take (m : ℕ) (o : Out) : Bytes := (List.ofFn o).take m

/-! ## Rounding and hints -/
/-- The high part `t₁` of Power2Round (Algorithm 35). -/
def high (t : Vec 8 Fq) : Vec 8 (Fin 1024) := fun i => .ofNat _ (Power2Round (t i)).1.toNat
/-- The low part `t₀` of Power2Round. -/
def low (t : Vec 8 Fq) : Vec 8 ℤ := fun i => (Power2Round (t i)).2
/-- `2^d t₁`. -/
def scaleUp (t1 : Vec 8 (Fin 1024)) : Vec 8 Fq := fun i => ((t1 i).val * 2 ^ 13 : Fq)
/-- Decompose (Algorithm 36), with `2 γ₂ = 523776`. -/
def decompose (r : Fq) : ℤ × ℤ := Decompose (P := ML_DSA_87) r
/-- UseHint (Algorithm 40). With `h` false it is HighBits. -/
def useHint (h : Bool) (r : Fq) : ZMod 16 := UseHint (P := ML_DSA_87) h r
/-- HighBits (Algorithm 37). -/
def highBits (w : Vec 8 Fq) : Vec 8 (ZMod 16) := fun i => HighBits (P := ML_DSA_87) (w i)
/-- LowBits (Algorithm 38). -/
def lowBits (w : Vec 8 Fq) : Vec 8 ℤ := fun i => LowBits (P := ML_DSA_87) (w i)
/-- MakeHint (Algorithm 39): the places where adding `z` to `r` changes the high bits. -/
def makeHint (z r : Vec 8 Fq) : Vec 8 Bool := fun i => MakeHint (P := ML_DSA_87) (z i) (r i)
/-- The number of hint bits that are set. -/
def weight (h : Vec 8 Bool) : ℕ := #{i | h i}

/-! ## Encodings that reach the hash, and the challenge -/
/-- Values of `b` bits each as the bytes of one number, low end first. The formats of the designs use it. -/
def bitPack (b : ℕ) (v : Fin n → ℕ) : Bytes :=
  List.ofFn fun j : Fin (n * b / 8) => Fin.ofNat 256 ((∑ i, v i * 2 ^ (b * i)) / 256 ^ (j : ℕ))
/-- w1Encode (Algorithm 28). -/
def w1Encode (w1 : Vec 8 (ZMod 16)) : Bytes := Standard.w1Encode ML_DSA_87 w1
/-- SampleInBall (Algorithm 29) on the hash's answer. The state holds `c` and `i`. -/
def sampleInBall (o : Out) : Fin 256 → ℤ := fun k => ((List.ofFn o).drop 8 |>.foldl (fun (c, i) j =>
  if i < 256 ∧ j.val ≤ i then (update (update c i (c j)) j
    (if (o (.ofNat _ ((i - 196) / 8))).val.testBit ((i - 196) % 8) then -1 else 1), i + 1) else (c, i))
  (fun _ : ℕ => (0 : ℤ), 196)).1 k

/-! ## The verifier -/
/-- A public key with its matrix, which FIPS 204 expands from `ρ`. The encoding ignores `A`. So a game in which the adversary
names a key must derive `A` from `ρ`. -/
structure PK where (rho : Fin 32 → Fin 256) (A : Mat) (t1 : Vec 8 (Fin 1024))
/-- pkEncode (Algorithm 22). -/
def PK.encode (k : PK) : Bytes := Standard.pkEncode ML_DSA_87 k.rho k.t1

/-! The same functions in closed form. Proofs unfold the names to these. -/
theorem high_fun : high = fun t i => .ofNat _ (((t i).val - modpm (t i).val 8192) / 8192).toNat := by
  funext t i; rw [high, Standard.power2Round_eq]
theorem low_fun : low = fun t i => modpm (t i).val 8192 := by funext t i; rw [low, Standard.power2Round_eq]
theorem decompose_fun : decompose = fun r => let r0 := modpm r.val 523776
    if r.val - r0 = q - 1 then (0, r0 - 1) else ((r.val - r0) / 523776, r0) := funext (Standard.decompose_eq ML_DSA_87 rfl)
theorem useHint_fun : useHint = fun (h : Bool) r => let d := decompose r
    if h then (if 0 < d.2 then (d.1 : ZMod 16) + 1 else d.1 - 1) else d.1 := funext₂ (Standard.useHint_eq ML_DSA_87 rfl)
theorem highBits_fun : highBits = fun w i => useHint false (w i) :=
  funext₂ fun _ _ => congrArg Int.cast (Standard.highBits_eq ML_DSA_87 _)
theorem lowBits_fun : lowBits = fun w i => (decompose (w i)).2 := rfl
theorem makeHint_fun : makeHint = fun z r i => decide (highBits r i ≠ highBits (r + z) i) :=
  funext₃ fun _ _ _ => Standard.makeHint_eq ML_DSA_87 rfl _ _
theorem w1Encode_fun : w1Encode = fun w1 => bitPack 4 fun i => (w1 i).val :=
  funext fun w1 => by unfold bitPack; exact Standard.w1Encode_eq ML_DSA_87 w1 rfl
theorem PK.encode_fun : PK.encode = fun k => List.ofFn k.rho ++ bitPack 10 fun i => k.t1 i :=
  funext fun k => by unfold bitPack; exact Standard.pkEncode_eq ML_DSA_87 k.rho k.t1
theorem high_form (t : Vec 8 Fq) (i) : high t i = .ofNat _ (((t i).val - modpm (t i).val 8192) / 8192).toNat :=
  high_fun ▸ rfl
theorem low_form (t : Vec 8 Fq) (i) : low t i = modpm (t i).val 8192 := low_fun ▸ rfl
theorem decompose_form (r : Fq) : decompose r = let r0 := modpm r.val 523776
    if r.val - r0 = q - 1 then (0, r0 - 1) else ((r.val - r0) / 523776, r0) := congrFun decompose_fun r
theorem useHint_form (h : Bool) (r : Fq) : useHint h r = let d := decompose r
    if h then (if 0 < d.2 then (d.1 : ZMod 16) + 1 else d.1 - 1) else d.1 := congrFun₂ useHint_fun h r
theorem highBits_form (w : Vec 8 Fq) (i) : highBits w i = useHint false (w i) := congrFun₂ highBits_fun w i
theorem lowBits_form (w : Vec 8 Fq) (i) : lowBits w i = (decompose (w i)).2 := rfl
theorem makeHint_form (z r : Vec 8 Fq) (i) : makeHint z r i = decide (highBits r i ≠ highBits (r + z) i) :=
  congrFun₃ makeHint_fun z r i
theorem w1Encode_form (w1 : Vec 8 (ZMod 16)) : w1Encode w1 = bitPack 4 fun i => (w1 i).val := congrFun w1Encode_fun w1
theorem PK.encode_form (k : PK) : k.encode = List.ofFn k.rho ++ bitPack 10 fun i => k.t1 i := congrFun PK.encode_fun k

/-- A decoded signature `(c~, z, h)`. -/
structure Sig where (ct : Bytes) (z : Vec 7 Fq) (h : Vec 8 Bool)
section Verify
variable {M : Type → Type 1} [Monad M] (hash : Bytes → M Out)
/-- `μ = H(H(pk) ‖ M')`. -/
def digest (k : PK) (msg : Bytes) : M Bytes := do pure (take 64 (← hash (take 64 (← hash k.encode) ++ msg)))
/-- Lines 6 to 10 of Verify_internal (Algorithm 8), which give `μ`, `w₁'` and `c` for a formatted message `M'`. -/
def recompute (k : PK) (msg : Bytes) (s : Sig) : M (Bytes × Vec 8 (ZMod 16) × (Fin 256 → ℤ)) := do
  let mu ← digest hash k msg
  let c := sampleInBall (← hash s.ct)
  pure (mu, fun i => useHint (s.h i) ((k.A.app s.z - scale c fun i => ((k.t1 i).val * 2 ^ 13 : Fq)) i), c)
/-- Verify_internal without sigDecode's limit on the hints. Leaving the limit out only helps a forger. -/
def verify (k : PK) (msg : Bytes) (s : Sig) : M Prop := do
  let (mu, w1, _) ← recompute hash k msg s
  pure (size (centred s.z) < 524288 - 120 ∧ s.ct = take 64 (← hash (mu ++ w1Encode w1)))
/-- Verify_internal with a limit of `ω` hints. The stock verifier has `ω = 75`, and `ω = 2048` sets no limit. -/
def accepts (ω : ℕ) (k : PK) (msg : Bytes) (s : Sig) : M Prop := do
  pure ((← verify hash k msg s) ∧ weight s.h ≤ ω)
/-- The commitment hash `c~` and the challenge `c`, from `μ` and `w₁`. -/
def challengeOf (mu : Bytes) (w1 : Vec 8 (ZMod 16)) : M (Bytes × (Fin 256 → ℤ)) := do
  let ct := take 64 (← hash (mu ++ w1Encode w1))
  pure (ct, sampleInBall (← hash ct))
end Verify

/-! ## The stock signer on ideal draws

Three values that the standard derives from seeds are drawn here: the nonce `y` is fresh and uniform (no ExpandMask), the
key is drawn from its distribution (no ExpandS), and a `World` says how `A` is drawn, uniform and apart from `H` in the
random oracle model. At this set no claim has a step from these draws to the standard's.
Deterministic signing is not modelled. -/
/-- A vector with coefficients uniform on the integers `lo, .., lo + w`. -/
def boxInt (n : ℕ) (lo : ℤ) (w : ℕ) : PMF (Vec n ℤ) := (fun v i => lo + (v i).val) <$> unif (Vec n (Fin (w + 1)))
/-- The public key of the vector `t` under the seed and matrix `a`. -/
def PK.of (a : Rho × Mat) (t : Vec 8 Fq) : PK := ⟨a.1, a.2, high t⟩
namespace Stock
/-- The key distribution of ML-DSA-87: each coefficient of `s₁` and `s₂` is uniform on `[-2, 2]`. -/
def key : PMF Pair := do pure (← boxInt 7 (-2) 4, ← boxInt 8 (-2) 4)
variable (hash : Bytes → Prog Q R Out) (ω : ℕ)
/-- One pass of the loop of Sign_internal (Algorithm 7, lines 11 to 31), with `y` uniform on `[-γ₁ + 1, γ₁]` in place of
ExpandMask. It gives `none` if the attempt is rejected. -/
def attempt (A : Mat) (s : Pair) (mu : Bytes) : Prog Q R (Option Sig) := do
  let y := modq (← sample (boxInt 7 (-524287) 1048575))
  let w := A.app y
  let (ct, c) ← challengeOf hash mu (highBits w)
  let z := y + scale c (modq s.1)
  let r := w - scale c (modq s.2)
  let ct0 := scale c (modq (low (image A s)))
  let h := makeHint (-ct0) (r + ct0)
  pure (if size (centred z) < 524288 - 120 ∧ size (lowBits r) < 261888 - 120 ∧ size (centred ct0) < 261888 ∧
    weight h ≤ ω then some ⟨ct, z, h⟩ else none)
/-- Sign_internal on a formatted message, which gives up after `L` passes. Appendix C of FIPS 204 (August 2024)
allows any `L ≥ 814`. -/
def sign (L : ℕ) (a : Rho × Mat) (s : Pair) (msg : Bytes) : Prog Q R (Option Sig) := do
  firstSome (attempt hash ω a.2 s (← digest hash (.of a (image a.2 s)) msg)) L
end Stock
end Common
