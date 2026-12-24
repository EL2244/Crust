import Common.Ladder.Statement.StockRules
import Common.Ladder.Statement.Published
import Quantum.Lift.Statement.Lift
import Quantum.Lift.Statement.Circuits
/-! # Relaxed forgery, from MLWE and SelfTargetMSIS

The half aggregate shows for each signer a pair `(w₁, z)` with a short remainder, and no hint. The proof for ML-DSA-65 in
the random oracle model reads a forgery in its last step alone, so it bounds such relaxed forgeries too. The claims here
are for one key of the signer on ideal draws, with `t₀` shown and SHAKE as a random oracle. The simulator and the losses
are those of `Common.Ladder`. `Aggregate.Half.fromLattices` and `fromLatticesQuantum` carry them to the
relaxed game on bytes, still on an oracle. `Aggregate.Half.joined` carries that game to the forgers of the
aggregate's classical bounds, with addresses and names of lists on the fixed SHAKE256, and `Aggregate.Half.quantumJoined` does so for quantum
adversaries. SHAKE as an oracle does not cover a key that also serves a form which runs SHAKE in a circuit. -/
noncomputable section
namespace Aggregate.Relaxed
open Common Common.Ladder

/-- A relaxed forgery: `w₁` and `z`. -/
abbrev Forgery := Vec 6 (ZMod 16) × Vec 5 Fq
/-- The relaxed verifier: `z` is short, and `A z - c t₁ 2^d` lies within `2 γ₂ + 1` of `2 γ₂ w₁`. -/
def accepts {M : Type → Type 1} [Monad M] (hash : Bytes → M Out) (k : PK) (msg : Bytes) (s : Forgery) : M Prop := do
  let (_, c) ← challengeOf hash (← digest hash k msg) s.1
  pure (size (centred s.2) < 524288 - 196 ∧
    size (centred ((fun i => (523776 * (s.1 i).val : Fq)) - (k.A.app s.2 - scale c (scaleUp k.t1)))) ≤ 523777)
variable (W : World)
/-- The chance of a relaxed forgery on a message that was not sent to the stock signer. -/
def chance (L : ℕ) (B : (W.mldsa true Stock.key L 55).Forger (Bytes × Forgery)) : ℝ := W.Pr do
  let Γ := W.mldsa true Stock.key L 55
  let k ← Γ.keygen; let ((m, s), log) ← (B k.1).serve (Γ.oracle k.2) []
  pure ((← accepts W.hash (.of k.2.1 k.1.2) m s) ∧ m ∉ log.map Prod.fst)
variable (F : (Rho × Mat) × Vec 6 Fq → W.Prog (Bytes × Forgery))
/-- Runs a forger that gets the key alone on the challenge vector, and accepts if it forges. -/
def toMlwe : W.Distinguisher (Vec 6 Fq) := fun a t => do let (m, s) ← F (a, t); accepts W.hash (.of a t) m s
/-- Runs it on the target, and hands in `μ` with its forgery. -/
def toStmsis (a : Rho × Mat) (t : Vec 6 Fq) : W.Prog World.Target := do
  let (m, s) ← F (a, t); pure (← digest W.hash (.of a t) m, s)

/-- **Relaxed forgery on ideal draws,** for any distribution `μ` of the seed and the matrix, `qh` calls of the hash, `qs`
requests and `L` passes. Both reductions run the forger once under the simulator. For `μ` other than uniform, the two
terms are not ML-DSA-65's published instances, and the last term, the mass of irregular matrices, is an assumption on
`μ`: it is 1 at the zero matrix. `AtUniform` states the uniform case. -/
def OnIdealDraws : Prop := ∀ (Z : Type) (V : Z → Type) (ν : (z : Z) → PMF (V z)) (μ : PMF (Rho × Mat)) (L qh qs : ℕ)
  (B : (Rho × Mat) × Vec 6 Fq → Prog ((Bytes ⊕ Z) ⊕ Bytes) (Two (Two (fun _ => Out) V) fun _ => Option Sig) (Bytes × Forgery)),
  (∀ k, (B k).Calls (· matches .inl (.inl _)) qh ∧ (B k).Calls Sum.isRight qs) →
  let W : World := { World.romWith ν with matrix := sample μ }
  let F k : W.Prog _ := Prod.fst <$> (B k).serve (simHost ν L k) []
  chance W L B ≤ W.mlwe65 (toMlwe W F) + W.stmsis65 (toStmsis W F) +
    (stockLoss L qh qs - 1 / 2 ^ 395 + (μ.toOuterMeasure {a | 1 < Regularity.fine a.2}).toReal)
/-- **The same by rules on oracles,** as in `Common.Ladder.ChosenMessageRules`. The premise on the forger's calls is met by
counted programs and by shadows of quantum forgers. The two terms are advantages of classical programs that run the
forger's shadow; `Lifting` makes them quantum circuits with the forger's queries and layers. -/
def ByRules : Prop := ∀ (Z : Type) (V : Z → Type) [∀ z, Countable (V z)] (ν : (z : Z) → PMF (V z)) (μ : PMF (Rho × Mat))
  (L qs : ℕ) (B : (Rho × Mat) × Vec 6 Fq → Prog ((Bytes ⊕ Z) ⊕ Bytes) (Two (Two (fun _ => Out) V) fun _ => Option Sig)
    (Bytes × Forgery)) (v : Gains), v.Bounds Sum.isLeft B → Sends Sum.isLeft B qs →
  let W : World := { World.romWith ν with matrix := sample μ }
  let F k : W.Prog _ := Prod.fst <$> (B k).serve (simHost ν L k) []
  chance W L B ≤ stockBound v L qs (W.mlwe65 (toMlwe W F) + W.stmsis65 (toStmsis W F)) +
    (μ.toOuterMeasure {a | 1 < Regularity.fine a.2}).toReal
/-- **The uniform matrix.** With the seed and the matrix uniform, the bound of `OnIdealDraws` has the loss `stockLoss`,
which is under 2^-255 at 2^128 calls of the hash, 2^64 requests and 1,000 passes (`Common.Ladder.stockSize`). The
reductions' calls of the hash are counted. SelfTargetMSIS stands here in its form with two calls, as in all claims of
this file but `Published`. -/
def AtUniform : Prop := ∀ (Z : Type) (V : Z → Type) (ν : (z : Z) → PMF (V z)) (L qh qs : ℕ)
  (B : (Rho × Mat) × Vec 6 Fq → Prog ((Bytes ⊕ Z) ⊕ Bytes) (Two (Two (fun _ => Out) V) fun _ => Option Sig) (Bytes × Forgery)),
  (∀ k, (B k).Calls (· matches .inl (.inl _)) qh ∧ (B k).Calls Sum.isRight qs) →
  let W := World.romWith ν
  let F k : W.Prog _ := Prod.fst <$> (B k).serve (simHost ν L k) []
  chance W L B ≤ W.mlwe65 (toMlwe W F) + W.stmsis65 (toStmsis W F) + stockLoss L qh qs ∧
    ∀ a t, (toMlwe W F a t).Calls Sum.isLeft (qh + (L + 2) * qs + 4) ∧
      (toStmsis W F a t).Calls Sum.isLeft (qh + (L + 2) * qs + 2)
/-- **The published problems,** for classical forgers at a uniform matrix. The step costs about `(n + 2)^2/2^384` in `n`
calls, which is 2^-128 at 2^128. For quantum forgers it takes a strong quantum pseudorandom permutation, and is void from
2^127 queries. -/
def Published : Prop := ∀ (Z : Type) (V : Z → Type) (ν : (z : Z) → PMF (V z)) (L qh qs : ℕ)
  (B : (Rho × Mat) × Vec 6 Fq → Prog ((Bytes ⊕ Z) ⊕ Bytes) (Two (Two (fun _ => Out) V) fun _ => Option Sig) (Bytes × Forgery)),
  (∀ k, (B k).Calls (· matches .inl (.inl _)) qh ∧ (B k).Calls Sum.isRight qs) →
  let W := World.romWith ν
  let F k : W.Prog _ := Prod.fst <$> (B k).serve (simHost ν L k) []
  chance W L B ≤ World.rom.mlwe65 (fun a t => aside ν (toMlwe W F a t)) +
    stmsisPublished (toOne fun a t => aside ν (toStmsis W F a t)) + stockLoss L qh qs + oracleLoss (qh + (L + 2) * qs + 2)
/-- **The reductions lift to quantum circuits.** For a quantum forger with `q` queries in `d` layers, `h` classical
calls of the hash and the side oracles, and `qs` requests, each reduction of `ByRules`, which does not read the law of the
matrix, is a circuit that runs the forger once, with the same queries and layers, and `(L + 2) qs + h` classical calls
plus 4 or 2. Each query is compared with up to `L qs` written points, and gates are not counted. -/
def Lifting : Prop := ∀ (Z : Type) (V : Z → Type) (ν : (z : Z) → PMF (V z)) (L q d h qs : ℕ)
  (A : Quantum.Attacker ((Rho × Mat) × Vec 6 Fq) ((Bytes ⊕ Z) ⊕ Bytes) (Two (Two (fun _ => Out) V) fun _ => Option Sig)
    (Bytes × Forgery)) (enc : (x : (Bytes ⊕ Z) ⊕ Bytes) → Two (Two (fun _ => Out) V) (fun _ => Option Sig) x → A.S.V),
  A.Usual Sum.isLeft enc q d h → Sends Sum.isLeft A.shadow qs → let W := World.romWith ν
  Quantum.Lifts (fun B => Function.uncurry (toMlwe W fun k => Prod.fst <$> (B k).serve (simHost ν L k) [])) A
      (fun _ => true) (Quantum.Known (fun _ => true) fun y => enc (.inl y)) q d ((L + 2) * qs + h + 4) ∧
    Quantum.Lifts (fun B => Function.uncurry (toStmsis W fun k => Prod.fst <$> (B k).serve (simHost ν L k) [])) A
      (fun _ => true) (Quantum.Known (fun _ => true) fun y => enc (.inl y)) q d ((L + 2) * qs + h + 2)
end Aggregate.Relaxed
