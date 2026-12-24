import LowerBounds.Leak.Statement.Affine
/-! # The averaging bound beside the standard

The bound holds for the challenges that SampleInBall gives, and so for the hints of Hint-MLWE. It also holds when only
the high bits of the commitment open, since each response shows a second equation, in `s₂ - t₀`. Last, `s₁` and one
seen response answer a fresh challenge as well as the signer could. The count for a hidden commitment takes fair challenges
of weight 49, and is not carried over to SampleInBall here. -/
noncomputable section
namespace LowerBounds.Leak
open Classical Common
open scoped ENNReal NNReal

/-! ## Challenges from SampleInBall -/

/-- **The standard's challenges.** The averaging bound for `c = SampleInBall(o)` with `o` uniform. The last term covers
the difference from the uniform distribution on the challenge set. -/
def StandardChallenges : Prop :=
  ∀ (ℓ Q S B : ℕ) (v : ℝ≥0) (St α : Type) (P : Signer St α Poly) (st : St) (y : α → Vec ℓ ℤ) (s : Vec ℓ ℤ),
    0 < Q → 0 < v → size s ≤ S → P.MeanSq y v →
    (P.run ballLaw Q st).toOuterMeasure {L | average 49 (shown y s L) ≠ s ∧ ∀ p ∈ L, size (y p.1) ≤ B}
      ≤ ENNReal.ofReal (bound ℓ 49 Q v S B) + Q / 2 ^ 400

/-- The challenges of a list of hints, each with its part `c s₂ + r₂`. -/
def secondParts {N : ℕ} (h : Fin N → Hint) : List (Poly × Vec 6 ℤ) :=
  List.ofFn fun i => (sampleInBall (h i).1, (h i).2.2)

/-- **Many hints give the secret.** From `N` hints of Hint-MLWE, whose noise on the second part has mean square at most
`v`, the rounded mean is `s₂`, but for the chance on the right. -/
def Hints : Prop :=
  ∀ (N S B : ℕ) (v : ℝ≥0) (ν : PMF Pair) (s : Pair), 0 < N → 0 < v → size s.2 ≤ S →
    (∀ i, mean ν (fun r => ENNReal.ofReal ((r.2 i : ℝ) ^ 2)) ≤ v) →
    (hintsOf N ν s).toOuterMeasure {h | average 49 (secondParts h) ≠ s.2}
      ≤ ENNReal.ofReal (bound 6 49 N v S B) + N * (1 / 2 ^ 400 + ν.toOuterMeasure {r | B < size r.2})

/-- With discrete Gaussian noise of width at most 24,500 on the second part, from `2^30` to `2^40` hints give `s₂` with chance at least
14/15. No event is left out. For a key wider than a stock key, `Hints` gives the bound. -/
def Hints65 : Prop :=
  ∀ (N : ℕ) (σ1 σ2 : ℝ) (s : Pair), 2 ^ 30 ≤ N → N ≤ 2 ^ 40 → 0 < σ2 → σ2 ≤ 24500 → size s.2 ≤ 4 →
    (hintsOf N (gauss₂ σ1 σ2) s).toOuterMeasure {h | average 49 (secondParts h) ≠ s.2} ≤ 1 / 15

/-! ## A hidden commitment -/

/-- The key as a verifier sees it, `(s₁, s₂ - t₀)`. -/
def seenKey (A : Mat) (s : Pair) : Pair := (s.1, s.2 - low (image A s))

/-- Its image is `2^d t₁`, its second part has size at most 4100 for a stock key, and that part gives `s₁`. -/
def SeenKey : Prop :=
  ∀ (A : Mat) (s : Pair), image A (seenKey A s) = scaleUp (high (image A s)) ∧
    (size s.2 ≤ 4 → size (seenKey A s).2 ≤ 4100) ∧
    (Function.Injective A.app → size s.1 ≤ 4 → solve A (scaleUp (high (image A s))) (seenKey A s).2 = s.1)

/-- What `w₁`, `c` and `z` show for the nonce `(y, y')`, with `w = A y + y'` and `z = y + c s₁`: minus the slack. -/
def secondLook (A : Mat) (s y : Pair) (c : Poly) : Vec 6 ℤ :=
  -centred (slack A (high (image A s)) (highBits (image A y)) c (modq (y.1 + scale c s.1)))

/-- **The second equation.** It is `(y' - LowBits(w)) + c (s₂ - t₀)` over the integers, and its first term is fixed before
the challenge. The key is a stock key, `y'` has size at most `2^21`, and nothing is asked of the first nonce. -/
def SecondEquation : Prop :=
  ∀ (A : Mat) (s y : Pair) (c : Poly), c ∈ Ball 49 → size s.2 ≤ 4 → size y.2 ≤ 2 ^ 21 →
    secondLook A s y c = (y.2 - lowBits (image A y)) + scale c (seenKey A s).2

/-- For a stock key, let `w = A y` stay hidden but for its high bits, with nonces `y` of any size and distribution, and let each attempt
show `(w₁, c, z)` with no test at all: a signer that keeps the test on `z` is outside the claim. After `2^37` attempts the rounded mean is `s₂ - t₀`, which gives `s₁`. -/
def Hidden65 : Prop :=
  ∀ (Q : ℕ) (St α : Type) (P : Signer St α Poly) (st : St) (ν : PMF Poly) (y : α → Vec 5 ℤ) (A : Mat) (s : Pair),
    2 ^ 37 ≤ Q → Fair ν → size s.2 ≤ 4 →
    (P.run ν Q st).toOuterMeasure {L | average 49 (L.map fun p => (p.2, secondLook A s (y p.1, 0) p.2)) ≠ (seenKey A s).2 ∧
      ∀ p ∈ L, p.2 ∈ Ball 49} ≤ 1 / 32

/-! ## From `s₁` to a forgery -/

/-- The hint that marks where the verifier's own high bits differ from `w₁`. It needs public values alone. -/
def markHint (A : Mat) (t1 : Vec 6 (Fin 1024)) (w1 : Vec 6 (ZMod 16)) (c : Poly) (z : Vec 5 Fq) : Vec 6 Bool :=
  fun i => highBits (A.app z - scale c (scaleUp t1)) i ≠ w1 i

/-- **The hint is public.** If any hint of at most `ω` ones makes `z` valid for the challenge that a message hashes to, then
the verifier accepts `z` with the marked hint. Here `H` is any fixed hash function. -/
def PublicHint : Prop :=
  ∀ (H : Bytes → Out) (ω : ℕ) (k : PK) (msg : Bytes) (w1 : Vec 6 (ZMod 16)) (z : Vec 5 Fq),
    let ct := take 48 (H (take 64 (H (take 64 (H k.encode) ++ msg)) ++ w1Encode w1))
    let c := sampleInBall (H ct)
    (∃ h, Valid k.A k.t1 w1 c (z, h) ∧ weight h ≤ ω) →
    accepts (fun x => (pure (H x) : Prog Empty (fun _ => Unit) Out)) ω k msg ⟨ct, z, markHint k.A k.t1 w1 c z⟩ = pure True

/-- **A nonce used again.** An attacker holds `s₁` and has seen `w₁`, `c` and `z = y + c s₁`. For a fresh challenge `c'` it forms
`z - c s₁ + c' s₁` and marks the hint. This passes the verifier's tests exactly as often as the signer's own response
`y + c' s₁` could pass them, with any hint. That a new message hashes to a fresh challenge is not modelled. -/
def ReusedNonce : Prop :=
  ∀ (ν : PMF Poly) (ω : ℕ) (A : Mat) (t1 : Vec 6 (Fin 1024)) (w1 : Vec 6 (ZMod 16)) (y s1 : Vec 5 ℤ) (c : Poly),
    let z := y + scale c s1
    ν.toOuterMeasure {c' | let z' := modq (z - scale c s1 + scale c' s1)
        Valid A t1 w1 c' (z', markHint A t1 w1 c' z') ∧ weight (markHint A t1 w1 c' z') ≤ ω} =
      ν.toOuterMeasure {c' | ∃ h, Valid A t1 w1 c' (modq (y + scale c' s1), h) ∧ weight h ≤ ω}

end LowerBounds.Leak
