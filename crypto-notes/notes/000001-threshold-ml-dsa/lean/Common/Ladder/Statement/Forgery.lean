import Common.Hardness
/-! # From a key-only forgery to the lattice problems

Once a proof has simulated signing without the key, a forger is left with the public key alone. These claims end such a
proof. Each reduction runs the forger once, passes its oracle calls on unchanged and programs nothing, so the claims
hold in every world whose hash is a function: with a random oracle and with SHAKE256 itself. They put no bound on the
forger's calls, which is what the library `Quantum` needs to carry them over. Terms of MLWE carry a sign, and a term
`- Adv` may be weakened to `+ |Adv|`. -/
noncomputable section
namespace Common
open Classical Finset Function
/-- Two calls of the hash at one input give one answer, whatever runs between them. -/
def World.Consistent (W : World) : Prop := ∀ x (between : Out → W.Prog Unit) s,
  ∀ r ∈ (lawWith W.env.answer (do let o ← W.hash x; between o; pure (o = (← W.hash x))) s).support, r.1
namespace Ladder
/-- The named worlds have a consistent hash, and draw the matrix with no call. -/
def Worlds : Prop := (World.rom.Consistent ∧ World.rom.matrix.Calls (fun _ => true) 0) ∧
  (∀ (Z : Type) (V : Z → Type) (ν : (z : Z) → PMF (V z)),
    (World.romWith ν).Consistent ∧ (World.romWith ν).matrix.Calls (fun _ => true) 0) ∧
  ∀ H expandA, (World.plain H expandA).Consistent ∧ (World.plain H expandA).matrix.Calls (fun _ => true) 0
variable (W : World)
/-- A key-only forger gets the seed, the matrix and `t` (or `2^d t₁`), and outputs a message with a signature. -/
abbrev KeyOnly := (Rho × Mat) × Vec 6 Fq → W.Prog (Bytes × Sig)
/-- Runs the forger on the challenge vector as a key, and accepts if it forges. -/
def toMlwe (full : Bool) (ω : ℕ) (B : KeyOnly W) : W.Distinguisher (Vec 6 Fq) := fun a t => do
  let (m, s) ← B (a, shown full t)
  accepts W.hash ω (.of a t) m s
/-- Runs the forger on the target as a key, and reads `μ`, `w₁` and `z` off its forgery. -/
def toStmsis (full : Bool) (B : KeyOnly W) (a : Rho × Mat) (t : Vec 6 Fq) : W.Prog World.Target := do
  let (m, s) ← B (a, shown full t)
  let (mu, w1, _) ← recompute W.hash (.of a t) m s
  pure (mu, w1, s.z)
/-- **Key-only forgery.** Under a secret of any distribution `χ`, drawn apart from the matrix, it is at most MLWE at `χ` plus ML-DSA-65's own instance of
SelfTargetMSIS. It also equals key-only forgery under a stock key, up to two terms of MLWE whose runs on a uniform key cancel. The reductions make at most
four calls of the hash beyond the forger's calls. -/
def KeyOnlyForgery : Prop := ∀ (W : World) full (χ : PMF Pair) ω (B : KeyOnly W),
  (W.Consistent → W.nma full χ ω B ≤ W.mlwe χ (toMlwe W full ω B) + W.stmsis65 (toStmsis W full B)) ∧
  W.nma full χ ω B = W.nma full Stock.key ω B + W.mlwe χ (toMlwe W full ω B) - W.mlwe65 (toMlwe W full ω B) ∧
  ∀ o n k, (∀ x, (B x).Calls o n) → (∀ y, (W.hash y).Calls o k) →
    ∀ a t, (toMlwe W full ω B a t).Calls o (n + 4 * k) ∧ (toStmsis W full B a t).Calls o (n + 3 * k)

/-! ## One honest piece in a sum -/
/-- A forger in two stages. It fixes the other parties' part `u` of the key, then sees the image of the honest piece.
Where parties commit to their parts, a proof must extract `u` from the commitments before it shows that image. -/
structure Staged (W : World) where
  (σ : Type) (commit : Rho × Mat → W.Prog (Vec 6 Fq × σ)) (forge : σ → Vec 6 Fq → W.Prog (Bytes × Sig))
variable {W}
/-- The run in which the honest piece has the image `x`, so that the key is `x + u`. -/
def Staged.run (B : Staged W) (ω : ℕ) : W.Distinguisher (Vec 6 Fq) := fun a x => do
  let (u, st) ← B.commit a; let (m, s) ← B.forge st x
  accepts W.hash ω (.of a (x + u)) m s
/-- The probability of a forgery when the honest piece is drawn from `χ` after the others are fixed. -/
def Staged.chance (B : Staged W) (χ : PMF Pair) (ω : ℕ) : ℝ := W.Pr do
  let a ← W.matrix; let (u, st) ← B.commit a; let x := image a.2 (← sample χ); let (m, s) ← B.forge st x
  accepts W.hash ω (.of a (x + u)) m s
/-- The key-only forger that plants its key `t` as the sum, by showing `t - u` as the honest piece's image. -/
def Staged.plant (B : Staged W) : KeyOnly W := fun k => do let (u, st) ← B.commit k.1; B.forge st (k.2 - u)
/-- **Planting.** One honest piece hides the key: MLWE at the piece's distribution, and then either SelfTargetMSIS, or
key-only forgery under a stock key with ML-DSA-65's own MLWE. This is one key generation that runs to its end. Aborts and
new starts are outside it. `ManyKeys` prices new starts only for keys of which the forger fixes no part, and `Conditioned` with `Swap` prices a test on the
honest piece whose rejected draws stay hidden. -/
def Planting : Prop := ∀ (W : World) (B : Staged W) (χ : PMF Pair) ω,
  (W.Consistent → B.chance χ ω ≤ W.mlwe χ (B.run ω) + W.stmsis65 (toStmsis W true B.plant)) ∧
  B.chance χ ω = W.nma true Stock.key ω B.plant + W.mlwe χ (B.run ω) - W.mlwe65 (toMlwe W true ω B.plant)

/-! ## The low part of the key -/
/-- A uniform vector among those with the high part `t₁`. -/
def refill (t1 : Vec 6 (Fin 1024)) : PMF (Vec 6 Fq) := each _ fun i =>
  let lo : ℤ := max 0 (8192 * (t1 i).val - 4095); let hi : ℤ := min (q - 1) (8192 * (t1 i).val + 4096)
  Int.cast <$> interval lo (hi - lo).toNat
/-- The forger that sees `t₁` alone and hands `B` a made-up low part. -/
def withRefill (B : KeyOnly W) : KeyOnly W := fun k => do B (k.1, ← sample (refill (high k.2)))
/-- **Hiding `t₀`.** In the key-only game, showing `t₀` helps by at most two terms of MLWE. -/
def LowPart : Prop := ∀ (W : World) (χ : PMF Pair) ω (B : KeyOnly W),
  W.nma true χ ω B = W.nma false χ ω (withRefill B) + W.mlwe χ (toMlwe W true ω B) -
    W.mlwe χ (toMlwe W false ω (withRefill B)) ∧
  W.nma false χ ω B = W.nma true χ ω fun k => B (k.1, shown false k.2)

/-! ## Two signatures with one commitment hash -/
/-- A program that names a key on the world's matrix, a message and two signatures. -/
abbrev Twice (W : World) := Rho × Mat → W.Prog (Vec 6 (Fin 1024) × Bytes × Sig × Sig)
/-- The probability of two different valid signatures that share `c~`. -/
def twice (B : Twice W) : ℝ := W.Pr do
  let a ← W.matrix; let (t1, m, s, s') ← B a
  pure ((← verify W.hash ⟨a.1, a.2, t1⟩ m s) ∧ (← verify W.hash ⟨a.1, a.2, t1⟩ m s') ∧ s ≠ s' ∧ s.ct = s'.ct)
def toMsis (B : Twice W) (a : Rho × Mat) : W.Prog (Vec 5 Fq × Vec 6 Fq) := do
  let (_, _, s, s') ← B a
  pure (s.z - s'.z, -a.2.app (s.z - s'.z))
/-- Makes the verifier's calls, and returns the input `μ ‖ w₁` of its last one. -/
def lastInput (k : PK) (m : Bytes) (s : Sig) : W.Prog Bytes := do
  let (mu, w1, _) ← recompute W.hash k m s; let _ ← W.hash (mu ++ w1Encode w1)
  pure (mu ++ w1Encode w1)
def toCollision (B : Twice W) : W.Prog (Bytes × Bytes) := do
  let a ← W.matrix; let (t1, m, s, s') ← B a
  pure (← lastInput ⟨a.1, a.2, t1⟩ m s, ← lastInput ⟨a.1, a.2, t1⟩ m s')
/-- **Strong unforgeability's extra term.** A second signature on the commitment hash of a first one solves ML-DSA-65's
own instance of MSIS, or collides the first 48 bytes of the hash. -/
def SecondSignature : Prop := ∀ (W : World) (B : Twice W), W.Consistent →
  twice B ≤ W.msis65 (toMsis B) + collision W.env (fun x => take 48 <$> W.hash x) (toCollision B)

/-! ## One target for many keys -/
variable {N : ℕ}
/-- A forger against `N` keys on one matrix. -/
abbrev ManyOnly (W : World) (N : ℕ) := Rho × Mat → (Fin N → Vec 6 Fq) → W.Prog (Fin N × Bytes × Sig)
/-- Runs the forger on the keys `t`, and accepts if it forges under the key that it names and that key passes `ok`. -/
def forgesAny (ok : Vec 6 Fq → Prop) (ω : ℕ) (B : ManyOnly W N) (a : Rho × Mat) (t : Fin N → Vec 6 Fq) : W.Prog Prop := do
  let (i, m, s) ← B a t
  pure ((← accepts W.hash ω (.of a (t i)) m s) ∧ ok (t i))
/-- The probability of a forgery under one of `N` independent uniform keys. -/
def uniformKeys (ω : ℕ) (B : ManyOnly W N) : ℝ := W.Pr do
  forgesAny (fun _ => True) ω B (← W.matrix) (← sample (each N fun _ => unif (Vec 6 Fq)))
/-- Keys before place `τ` are `t + A δ₁ + δ₂` for one uniform `t`, key `τ` is `t` plus the challenge, and later keys are uniform. -/
def toShift (δ : PMF Pair) (ok : Vec 6 Fq → Prop) (ω : ℕ) (B : ManyOnly W N) (τ : Fin N) :
    W.Distinguisher (Vec 6 Fq) := fun a b => do
  let t ← sample (unif (Vec 6 Fq))
  forgesAny ok ω B a (← sample (each N fun i =>
    if i < τ then (t + image a.2 ·) <$> δ else if i = τ then pure (t + b) else unif _))
/-- Every key is a shift of the target, and the output takes the shift `δ₁` out of `z`. -/
def toStmsisShift (δ : PMF Pair) (B : ManyOnly W N) (a : Rho × Mat) (t : Vec 6 Fq) : W.Prog World.Target := do
  let d ← sample (each N fun _ => δ)
  let (i, m, s) ← B a fun j => t + image a.2 (d j)
  let (mu, w1, c) ← recompute W.hash (.of a (t + image a.2 (d i))) m s
  pure (mu, w1, s.z - scale c (modq (d i).1))
/-- In each ring element of `t₀`, any 49 coefficients have sizes that sum to at most `49 · 4092`. So `c t₀` stays `β = 196`
under its worst case. To test it, add the 49 largest sizes. -/
def Room (t : Vec 6 Fq) : Prop :=
  ∀ i : Fin 6, ∀ I ∈ univ.powersetCard 49, ∑ k ∈ I, (low t (finProdFinEquiv (i, k))).natAbs ≤ 49 * 4092
/-- **Shifts.** SelfTargetMSIS is paid once for all keys, at norms that grow with the shift. With shifts drawn as stock
keys, all terms are ML-DSA-65's own instances, since the low part of a uniform key leaves room for `c δ₂`. The claim is
on key-only forgery under uniform keys on one matrix, and it pays `N` terms of MLWE, beside the `N` terms of `Samples` that
lead from real keys to uniform ones. -/
def Shifts : Prop := ∀ (W : World) (N ω : ℕ) (B : ManyOnly W N), W.Consistent →
  (∀ (δ : PMF Pair) (b₁ b₂ : ℕ), (∀ d ∈ δ.support, size d.1 ≤ b₁ ∧ size d.2 ≤ b₂) →
    uniformKeys ω B ≤ W.stmsis (524091 + 49 * b₁) (724481 + 49 * b₂) (toStmsisShift δ B) -
      ∑ τ, W.mlwe δ (toShift δ (fun _ => True) ω B τ)) ∧
  uniformKeys ω B ≤ W.stmsis65 (toStmsisShift Stock.key B) - ∑ τ, W.mlwe65 (toShift Stock.key Room ω B τ) + N / 2 ^ 230
end Ladder
end Common
