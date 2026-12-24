import Common.Ladder.Statement.Forgery
import Common.Regularity.Statement
/-! # The second rung carries the first: ML-DSA-65 on ideal draws from MLWE, SelfTargetMSIS and MSIS

This is the proof recipe in its smallest case, one honest signer. A simulator signs from `A` and `t` alone: it draws the
hash value and the response first, computes `A z - c t`, runs the signer's four tests, and writes the hash value at the
point `μ ‖ w₁` if they pass. The signer also calls the hash in rejected attempts, and the simulator does not. Both
differences show only if some other call meets such a point, and no value of `w₁` is likely. Barbosa and others, and
Devevey and others (Crypto 2023), repaired this step of the first proofs. The claims here include the tests on `c t₀` and
on the number of hints, and the strong form. They are about the signer of `Common.Stock`, with drawn keys and nonces and
with `t₀` shown, and about classical forgers, since the simulator programs the hash. `StockRules` has the form that
holds for quantum forgers too. -/
noncomputable section
namespace Common.Ladder
open Classical Finset Function
variable {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z))

/-- The nonce: coefficients uniform on `[-γ₁ + 1, γ₁]`. -/
def nonce : PMF (Vec 5 Fq) := modq <$> boxInt 5 (-524287) 1048575
/-- The four tests of the signer, on `z`, on `r = w - c s₂` and on `c t₀`. -/
def Accepted (z : Vec 5 Fq) (r ct0 : Vec 6 Fq) : Prop := size (centred z) < 524288 - 196 ∧
  size (lowBits r) < 261888 - 196 ∧ size (centred ct0) < 261888 ∧ weight (makeHint (-ct0) (r + ct0)) ≤ 55
/-- The points that the simulator has written, newest first, each with its value and its signature. -/
abbrev Written := List (Bytes × Out × Sig)
/-- The hash as the forger sees it: a written value, or else the oracle's. -/
def overlay (T : Written) (x : Bytes) : (World.romWith ν).Prog Out :=
  (T.lookup x).elim ((World.romWith ν).hash x) fun e => pure e.1
/-- At most `L` simulated attempts. -/
def simAttempts (A : Mat) (t : Vec 6 Fq) (mu : Bytes) (T : Written) : ℕ → (World.romWith ν).Prog (Option Sig × Written)
  | 0 => pure (none, T)
  | L + 1 => do
    let o ← sample (unif Out); let c := sampleInBall (← overlay ν T (take 48 o))
    let z ← sample nonce; let r := A.app z - scale c t; let ct0 := scale c (modq (low t))
    if Accepted z r ct0 then
      let s : Sig := ⟨take 48 o, z, makeHint (-ct0) (r + ct0)⟩
      pure (some s, (mu ++ w1Encode (highBits r), o, s) :: T)
    else simAttempts A t mu T L
/-- The simulator's answers to calls of the hash, of other oracles and of the signer. -/
def simHost (L : ℕ) (k : (Rho × Mat) × Vec 6 Fq) : (x : (Bytes ⊕ Z) ⊕ Bytes) → Written →
    (World.romWith ν).Prog (Two (Two (fun _ => Out) V) (fun _ => Option Sig) x × Written)
  | .inl (.inl y), T => (·, T) <$> overlay ν T y
  | .inl (.inr z), T => (·, T) <$> call (R := Two (fun _ => Out) V) (.inr z)
  | .inr m, T => do simAttempts ν k.1.2 k.2 (← digest (overlay ν T) (.of k.1 k.2) m) T L
/-- A forger that is given all of `t` and may ask for signatures. -/
abbrev Chosen := (Rho × Mat) × Vec 6 Fq →
  Prog ((Bytes ⊕ Z) ⊕ Bytes) (Two (Two (fun _ => Out) V) fun _ => Option Sig) (Bytes × Sig)
/-- The key-only forger: it runs `B` under the simulator and forwards the forgery. -/
def toKeyOnly (L : ℕ) (B : Chosen (V := V)) : KeyOnly (.romWith ν) := fun k => Prod.fst <$> (B k).serve (simHost ν L k) []
/-- The solver for MSIS: it makes a key, runs `B` under the simulator, and subtracts the signature that was written at
the forgery's point. -/
def toMsisStrong (χ : PMF Pair) (L : ℕ) (B : Chosen (V := V)) (a : Rho × Mat) :
    (World.romWith ν).Prog (Vec 5 Fq × Vec 6 Fq) := do
  let t := image a.2 (← sample χ); let ((m, s), T) ← (B (a, t)).serve (simHost ν L (a, t)) []
  let (mu, w1, _) ← recompute (overlay ν T) (.of a t) m s
  let x := s.z - ((T.lookup (mu ++ w1Encode w1)).elim s.z fun e => e.2.z)
  pure (x, -a.2.app x)
/-- The forger makes at most `qh` calls of the hash and `qs` requests for signatures. -/
def Chosen.Counts (B : Chosen (V := V)) (qh qs : ℕ) : Prop :=
  ∀ k, (B k).Calls (· matches .inl (.inl _)) qh ∧ (B k).Calls Sum.isRight qs
/-- The statistical loss, for `N = L qs` attempts and `n` calls of the hash in all: a call that meets an attempt's point,
an irregular matrix, and a collision of `μ`. A matrix is regular if `fine A ≤ 1` (`Common.Regularity`). Then `A y` falls into
each of the `16^1536` products of cells with at most twice its share, so no `w₁` has a mass above `2^-6142`. The mean of `fine` over
uniform matrices is under `2^-395`. -/
def stockLoss (L qh qs : ℕ) : ℝ :=
  let n : ℝ := qh + (2 * L + 2) * qs + 4
  2 * (L * qs) * n / 2 ^ 6142 + 1 / 2 ^ 395 + n ^ 2 / 2 ^ 512
/-- **Chosen messages add nothing.** For keys with coefficients in `[-4, 4]`, EUF-CMA is at most key-only forgery, and
SUF-CMA adds ML-DSA-65's instance of MSIS. -/
def ChosenMessage : Prop := ∀ (Z : Type) (V : Z → Type) (ν : (z : Z) → PMF (V z)) (χ : PMF Pair) (L qh qs : ℕ)
  (B : Chosen (V := V)), (∀ s ∈ χ.support, size s.1 ≤ 4 ∧ size s.2 ≤ 4) → B.Counts qh qs → let W := World.romWith ν
  (W.mldsa true χ L 55).euf W.env B ≤ W.nma true χ 55 (toKeyOnly ν L B) + stockLoss L qh qs ∧
  (W.mldsa true χ L 55).suf W.env B ≤
    W.nma true χ 55 (toKeyOnly ν L B) + W.msis65 (toMsisStrong ν χ L B) + stockLoss L qh qs ∧
  ∀ k, (toKeyOnly ν L B k).Calls Sum.isLeft (qh + (L + 2) * qs)
/-- **ML-DSA-65 on ideal draws from the lattice problems,** in the random oracle model. -/
def StockFromLattices : Prop := ∀ (Z : Type) (V : Z → Type) (ν : (z : Z) → PMF (V z)) (L qh qs : ℕ) (B : Chosen (V := V)),
  B.Counts qh qs → let W := World.romWith ν; let F := toKeyOnly ν L B
  W.euf65 true L B ≤ W.mlwe65 (toMlwe W true 55 F) + W.stmsis65 (toStmsis W true F) + stockLoss L qh qs ∧
  W.suf65 true L B ≤ W.mlwe65 (toMlwe W true 55 F) + W.stmsis65 (toStmsis W true F) +
    W.msis65 (toMsisStrong ν Stock.key L B) + stockLoss L qh qs
/-- **Any distribution of the matrix.** The same bounds hold when the seed and the matrix have any distribution `μ`, such as
that of a fixed ExpandA, with the probability of an irregular matrix under `μ` in place of `2^-395`. -/
def AnyMatrix : Prop := ∀ (Z : Type) (V : Z → Type) (ν : (z : Z) → PMF (V z)) (μ : PMF (Rho × Mat)) (χ : PMF Pair)
  (L qh qs : ℕ) (B : Chosen (V := V)), (∀ s ∈ χ.support, size s.1 ≤ 4 ∧ size s.2 ≤ 4) → B.Counts qh qs →
  let W : World := { World.romWith ν with matrix := sample μ }; let F : KeyOnly W := toKeyOnly ν L B
  let e := stockLoss L qh qs - 1 / 2 ^ 395 + (μ.toOuterMeasure {a | 1 < Regularity.fine a.2}).toReal
  (W.mldsa true χ L 55).euf W.env B ≤ W.nma true χ 55 F + e ∧
  (W.mldsa true χ L 55).suf W.env B ≤ W.nma true χ 55 F + W.msis65 (toMsisStrong ν χ L B) + e ∧
  W.nma true χ 55 F ≤ W.mlwe χ (toMlwe W true 55 F) + W.stmsis65 (toStmsis W true F)
/-- The loss at `2^64` signatures, `2^128` calls of the hash and 1,000 passes. -/
def StockSize : Prop := stockLoss 1000 (2 ^ 128) (2 ^ 64) ≤ 1 / 2 ^ 255
end Common.Ladder
