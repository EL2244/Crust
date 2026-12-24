import Common.Hardness
/-! # One commitment under two challenges

Two signatures that the verifier accepts with one `w₁` and different challenges give the key part `s₁` to anyone
who sees them, unless whoever made the key solves MSIS. This is a limit on designs and no bound on their security: a
signer whose state fixes `w₁` before the message loses its key once that state answers twice. -/
noncomputable section
namespace Resets
open Classical Finset Function Common

/-! ## Two signatures on one commitment -/

/-- The value `w₁'` that Verify computes from the response `z`, the hint `h` and the challenge `c`, under the key `s`. -/
def recomputed (A : Mat) (s : Pair) (c : Fin 256 → ℤ) (z : Vec 5 Fq) (h : Vec 6 Bool) : Vec 6 (ZMod 16) :=
  fun i => useHint (h i) ((A.app z - scale c (scaleUp (high (image A s)))) i)

/-- Let two responses pass Verify's norm test and lead to one `w₁` under different challenges. Let the key have
coefficients of size at most `η`. Then `s₁` is the one integer solution `x` of `(c - c') x = z - z'`, or else
`z - z' - (c - c') s₁` is a short nonzero vector with a short image. The second case says something only at an instance of MSIS that is
named and assumed hard: from `η = 27972` on each vector has an image within the second bound, and long before that short
vectors are easy to find. -/
def Reuse : Prop := ∀ (A : Mat) (s : Pair) (η : ℕ) (c c' : Fin 256 → ℤ) (z z' : Vec 5 Fq) (h h' : Vec 6 Bool),
  η < 27972 → size s.1 ≤ η → size s.2 ≤ η → ∑ k, |c k| ≤ 49 → ∑ k, |c' k| ≤ 49 → c ≠ c' →
  size (centred z) < 524288 - 196 → size (centred z') < 524288 - 196 →
  recomputed A s c z h = recomputed A s c' z' h' →
  (∀ x, scale (c - c') x = centred z - centred z' ↔ x = s.1) ∨
  let x := z - z' - scale (c - c') (modq s.1)
  x ≠ 0 ∧ size (centred x) ≤ 1048182 + 98 * η ∧ size (centred (-A.app x)) ≤ 1047554 + 98 * (η + 4096)

/-- The division of `z - z'` by `c - c'` in `ℤ[X]/(X²⁵⁶ + 1)`, which needs public values alone. -/
def quotient (c c' : Fin 256 → ℤ) (z z' : Vec 5 Fq) : Vec 5 ℤ :=
  epsilon fun x => scale (c - c') x = centred z - centred z'
variable (W : World)
/-- A whole system: all parties of a signer and whoever drives them, with any faults. Given the matrix, it ends with the
key that its parties hold together and two signed messages. -/
abbrev System := Rho × Mat → W.Prog (Pair × (Bytes × Sig) × (Bytes × Sig))
/-- A run of the system and of the verifier's first steps, which give `w₁` and the challenge of each signature. -/
def System.run (X : System W) (a : Rho × Mat) :
    W.Prog (Pair × (Sig × Vec 6 (ZMod 16) × (Fin 256 → ℤ)) × (Sig × Vec 6 (ZMod 16) × (Fin 256 → ℤ))) := do
  let (s, (m, σ), (m', σ')) ← X a
  let r ← recompute W.hash (.of a (image a.2 s)) m σ
  let r' ← recompute W.hash (.of a (image a.2 s)) m' σ'
  pure (s, (σ, r.2), (σ', r'.2))
/-- The solver runs the system once, and so knows the key. -/
def System.solver (X : System W) (a : Rho × Mat) : W.Prog (Vec 5 Fq × Vec 6 Fq) := do
  let (s, (σ, _, c), (σ', _, c')) ← X.run W a
  let x := σ.z - σ'.z - scale (c - c') (modq s.1)
  pure (x, -a.2.app x)
/-- If a system gives two responses within the verifier's bound on one `w₁` under different challenges, then their
quotient is `s₁`, or the solver wins MSIS. At `η = 4` the bounds are 1048574 and 1449354, which is wider than the
instance in ML-DSA's own proof of strong unforgeability, so it is an assumption beside it. A copy of all honest signers,
taken once `w₁` is fixed and before the message is, is such a system. The claim does not bound how often both responses
pass, and does not cover a `w₁` that the adversary shifts. `Signs` shows what `s₁` is worth. The solver's calls are those of
the system and of two verifications. -/
def Twice : Prop := ∀ (W : World) (X : System W) (η : ℕ), η < 27972 →
  W.Pr (do
    let a ← W.matrix; let (s, (σ, w, c), (σ', w', c')) ← X.run W a
    pure (size s.1 ≤ η ∧ size s.2 ≤ η ∧ size (centred σ.z) < 524288 - 196 ∧ size (centred σ'.z) < 524288 - 196 ∧
      w = w' ∧ c ≠ c')) ≤
  W.Pr (do
    let a ← W.matrix; let (s, (σ, _, c), (σ', _, c')) ← X.run W a
    pure (quotient c c' σ.z σ'.z = s.1)) +
  W.msis (1048182 + 98 * η) (1047554 + 98 * (η + 4096)) (X.solver W)

/-! ## The key part `s₁` signs -/
/-- One attempt of a signer that knows the public key and `s₁` alone, on the nonce `y`, under the hash function `H`.
It takes its hint from the point that the verifier will compute. -/
def signWith (H : Bytes → Out) (k : PK) (s₁ : Vec 5 ℤ) (msg : Bytes) (y : Vec 5 Fq) : Sig :=
  let w := k.A.app y
  let ct := take 48 (H (take 64 (H (take 64 (H k.encode) ++ msg)) ++ w1Encode (highBits w)))
  let c := sampleInBall (H ct)
  let z := y + scale c (modq s₁)
  let r := k.A.app z - scale c (scaleUp k.t1)
  ⟨ct, z, makeHint (w - r) r⟩
/-- Let `s₂` have coefficients of size at most 1248. Then each such attempt whose response is within the verifier's bound
and whose hint has at most `ω` ones is accepted, on any message. How often the hint is that light is not stated. -/
def Signs : Prop := ∀ (H : Bytes → Out) (a : Rho × Mat) (s : Pair) (msg : Bytes) (y : Vec 5 Fq) (ω : ℕ), size s.2 ≤ 1248 →
  let k := PK.of a (image a.2 s); let σ := signWith H k s.1 msg y
  size (centred σ.z) < 524288 - 196 → weight σ.h ≤ ω → accepts (fun x => (pure (H x) : P Out)) ω k msg σ = pure True
end Resets
