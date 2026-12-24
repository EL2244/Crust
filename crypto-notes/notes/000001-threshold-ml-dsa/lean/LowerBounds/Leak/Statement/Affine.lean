import LowerBounds.Leak.Statement
/-! # After the challenge: answer or abort

Pool all parties of a threshold protocol into one machine, and stop it where the challenge is drawn. Under MSIS it has
almost no freedom left. For one challenge it has one response, so later coins can only decide to abort. If the key can be
computed from the pooled state, the response is `y + c s₁` for one nonce `y` that was fixed before the challenge. And two
short keys for one public key are equal. So each valid response has the shape that the leakage bounds read, up to one
chance of straying for each attempt. Nothing is said of what an attempt with no valid response shows. The reductions run the machine to the challenge once, and finish it twice. -/
noncomputable section
namespace LowerBounds.Leak
open Classical Common

/-- The part `(z, h)` of a signature. -/
abbrev Response := Vec 5 Fq × Vec 6 Bool

/-- The tests of Verify_internal on `(z, h)`, given the high bits `w₁` that were hashed and the challenge `c`. The limit on
the number of hints is left out, which makes the claims stronger. -/
def Valid (A : Mat) (t1 : Vec 6 (Fin 1024)) (w1 : Vec 6 (ZMod 16)) (c : Poly) (r : Response) : Prop :=
  size (centred r.1) < 524288 - 196 ∧ ∀ i, useHint (r.2 i) ((A.app r.1 - scale c (scaleUp t1)) i) = w1 i

/-- What anyone computes from a signature: `A z - c 2^d t₁ - 2 γ₂ w₁`. -/
def slack (A : Mat) (t1 : Vec 6 (Fin 1024)) (w1 : Vec 6 (ZMod 16)) (c : Poly) (z : Vec 5 Fq) : Vec 6 Fq :=
  A.app z - scale c (scaleUp t1) - fun i => (523776 * (w1 i).val : Fq)

/-- **A valid response is a short vector.** Its slack has size at most `2 γ₂ + 1`, and `z` fixes the hint. -/
def ShortWitness : Prop :=
  ∀ A t1 w1 c r, Valid A t1 w1 c r →
    size (centred (slack A t1 w1 c r.1)) ≤ 523777 ∧ ∀ h, Valid A t1 w1 c (r.1, h) → h = r.2

/-- All parties of one signing attempt as one machine. `start` runs up to the challenge, key generation included, and may
call the world's oracles. Its result `g` fixes the public key's `t₁` and the high bits `w₁`. `finish` runs from the
challenge on, with any coins, and gives a response or aborts. It calls no oracle: later answers count as its coins, or
the machine plays the oracles itself. -/
structure Session (W : World) (G : Type) where
  start : Rho × Mat → W.Prog G
  t1 : G → Vec 6 (Fin 1024)
  w1 : G → Vec 6 (ZMod 16)
  finish : G → Poly → PMF (Option Response)

variable {W : World} {G : Type}

/-- The chance that the machine gives a valid response whose `z` is not `f a g c`. -/
def Session.strays (P : Session W G) (ν : PMF Poly) (f : Rho × Mat → G → Poly → Vec 5 Fq) : ℝ := W.Pr do
  let a ← W.matrix
  let g ← P.start a
  let c ← sample ν
  let o ← sample (P.finish g c)
  pure (∃ r, o = some r ∧ Valid a.2 (P.t1 g) (P.w1 g) c r ∧ r.1 ≠ f a g c)

/-- The candidate `(x, -A x)` for MSIS, with `x = z - z'`. -/
def candidate (A : Mat) (z z' : Vec 5 Fq) : Vec 5 Fq × Vec 6 Fq := (z - z', -A.app (z - z'))
/-- The `z` of a response, or 0 after an abort. -/
def zOf (o : Option Response) : Vec 5 Fq := (o.map Prod.fst).getD 0

/-- The first reduction finishes twice on one challenge. -/
def Session.twice (P : Session W G) (ν : PMF Poly) (a : Rho × Mat) : W.Prog (Vec 5 Fq × Vec 6 Fq) := do
  let g ← P.start a
  let c ← sample ν
  let o ← sample (P.finish g c)
  let o' ← sample (P.finish g c)
  pure (candidate a.2 (zOf o) (zOf o'))

/-- **Answer or abort.** The state before the challenge and the challenge fix `z`, but for a chance whose square is at
most the reduction's success at the MSIS instance of ML-DSA-65's own proof of strong unforgeability. -/
def OneResponse : Prop :=
  ∀ (W : World) (G : Type) (P : Session W G) (ν : PMF Poly),
    ∃ f : Rho × Mat → G → Poly → Vec 5 Fq, P.strays ν f ^ 2 ≤ W.msis65 (P.twice ν)

/-- The second reduction finishes on two independent challenges, and takes `c s₁` from each response. -/
def Session.twoChallenges (P : Session W G) (ν : PMF Poly) (key : G → Pair) (a : Rho × Mat) :
    W.Prog (Vec 5 Fq × Vec 6 Fq) := do
  let g ← P.start a
  let c ← sample ν
  let o ← sample (P.finish g c)
  let c' ← sample ν
  let o' ← sample (P.finish g c')
  pure (candidate a.2 (zOf o - scale c (modq (key g).1)) (zOf o' - scale c' (modq (key g).1)))

/-- **One nonce.** Let `key g` be a pair with `A s₁ + s₂ = 2^d t₁` and sizes `S₁`, `S₂`, computed from the pooled state. (For a
stock key it is `(s₁, s₂ - t₀)`, with sizes 4 and 4100.) Then `z = y + c s₁` for a `y` that does not depend on `c`, but
for a chance whose square is at most the reduction's success at MSIS with bounds larger by `2 τ S₁` and `2 τ S₂`. A state
whose `key g` is not such a pair counts as no stray. -/
def OneNonce : Prop :=
  ∀ (W : World) (G : Type) (P : Session W G) (ν : PMF Poly) (τ S1 S2 : ℕ) (key : G → Pair),
    (∀ c ∈ ν.support, c ∈ Ball τ) → (∀ g, size (key g).1 ≤ S1 ∧ size (key g).2 ≤ S2) →
    ∃ y : Rho × Mat → G → Vec 5 Fq,
      W.Pr (do
        let a ← W.matrix
        let g ← P.start a
        let c ← sample ν
        let o ← sample (P.finish g c)
        pure (image a.2 (key g) = scaleUp (P.t1 g) ∧ ∃ r, o = some r ∧ Valid a.2 (P.t1 g) (P.w1 g) c r ∧
          r.1 ≠ y a g + scale c (modq (key g).1))) ^ 2 ≤
      W.msis (1048182 + 2 * τ * S1) (1047554 + 2 * τ * S2) (P.twoChallenges ν key)

/-- **One secret.** Two keys with one image, as before and after a refresh, are equal modulo `q`, or their difference
solves MSIS at twice their sizes. -/
def OneSecret : Prop :=
  ∀ (A : Mat) (s s' : Pair) (S1 S2 : ℕ), image A s = image A s' → size s.1 ≤ S1 → size s'.1 ≤ S1 → size s.2 ≤ S2 →
    size s'.2 ≤ S2 → (modq s.1 = modq s'.1 ∧ modq s.2 = modq s'.2) ∨
      let x := candidate A (modq s.1) (modq s'.1)
      x ≠ 0 ∧ A.app x.1 + x.2 = 0 ∧ size (centred x.1) ≤ 2 * S1 ∧ size (centred x.2) ≤ 2 * S2

end LowerBounds.Leak
