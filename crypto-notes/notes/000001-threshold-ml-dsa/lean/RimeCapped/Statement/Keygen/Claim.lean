import RimeCapped.Statement.Continuous
import RimeCapped.Statement.Keygen.Layer
import RimeCapped.Keygen.Proof.Spec
/-! # Theorem 1 with key generation on messages

The claims put Rime's key generation, with the changes of specs/rime-capped.md, in place of the ideal key of Statement/Game. The order of reading is
Setting, Protocol, Game, Signer, Problems, this file and Figures. The limits that Statement.lean lists for the bound with an ideal key hold here too.

*The reductions.* Each is a chain of layers that runs the adversary once. Their definitions are a part of the statement. Dealer and Layer lie in this folder,
and seven files lie in Keygen/Proof (Shapes also reads ShellEufShape there), in this order: Box (the secrets of one key generation, in 14 levels), Up (upper plays the protocol around run r of the
party h), Plan (the types of the layers), EndSpec (bottom plants ρ and A and leaves out the hidden piece), ShellSpec (toEuf), KemSpec (toKem) and PrfSpec
(toPrf). The problems euf and cca and the layers toSigner and toPair are Rime's. The layers keep private random functions, draw from exact laws and run the
key checks of all honest runs, twice in each run. Calls are counted (ToIdealKey, Shapes), and work is not. One use of F for a key check counts as one call.

*Beside proofs/rime-capped.md.* With all advantages at 0 the bound is 2^-98 at the eight rows, for nearly 2^128 calls, 2^63 moves, 2^24 runs and a pass rate of the
key check of at least 0.36, which no claim shows, with tests and draws as in Figures. In the unit of the bound a move weighs as
much as about 2^43 calls of a hash at 2^24 runs. IND-CCA stands inside the sum over runs and counts Q_g T² Q_run times (2^56 at T = 17 and 2^24 runs),
against Q_run (T - 1) in Game 2 of proofs/rime.md at N = T, since the proof here guesses the run first and then the key under which a ciphertext lies. So at 2^-128 for each term IND-CCA
adds up to 2^-72, against 2^-100 at the count of that game. Shapes counts calls by move and above Rime's last layers, and allows far more decapsulations than
the T - 1 of Table 2 of proofs/rime.md. F counts up to T (T + 1) / 2 + 1
times in each run. Q_g caps the runs of one fixed honest party, and a cap on some honest party would cost a sum over them. The identity keys are in the game
where the forger names rnd and a message counts as signed only if the signer returned a signature, and the step to the hedged signer is not carried over.

*What is ideal.* All hashes are random oracles with typed inputs, no claim joins them to SHAKE256 or cSHAKE256 on bytes, and the hashes inside the three
primitives stay apart from them. The game has four checks on zero outputs that the specification lacks (Protocol). Recover reads the description that was named, where the specification
reads it from the data. The row and the way of keeping counts are fixed at set-up. No witness signs under a generated key. Each honest party keeps the true
books of Statement/Row, where proofs/rime-capped.md asks this of the party i alone, and no claim joins this game to
the machine of Statement/Counts. The writing of counts at the end of key generation, its rule (S1) and the dates of (V1) are not modelled. The samplers are
free functions, and no claim puts those of the specification under Premises. On grid pieces the allowance for the sampler of pieces must be positive
(Witness/Claims in Keygen). Witness/FinishClaim there shows an honest key generation that ends, with no rate of success. Adaptive corruption, quantum calls and the case M = 1 are not covered. -/
noncomputable section
namespace RimeCapped.Keygen
open Classical Finset Function Common Hops
variable {ρ : Row} (κ : Choice) (S : Samplers ρ) (W : World ρ.T) (D : Draws ρ)

/-! ## Premises -/
structure Premises : Prop where
  /-- The laws of a piece and of a sample are those of the samplers on uniform strings. -/
  piece : S.piece <$> unif Strings = D.piece
  pair : S.pair <$> unif (Fin 3 → Block) = D.pair
  /-- The strings of a key check suffice, the coins of an attempt are countable, and the party whose runs are counted is honest. -/
  samples : ρ.nc ≤ 2 ^ 30
  coins : Countable D.Coins
  honest : W.h ∉ W.C
  /-- A signature that the identity scheme returns verifies. -/
  sound : ∀ x c m rnd s, W.identity.sign (W.identity.gen x).2 c m rnd = some s → W.identity.verify (W.identity.gen x).1 c m s
  /-- There are at most 2^256 runs. -/
  runs : W.qRun ≤ 2 ^ 256
variable {S W D}
/-- The adversary makes at most q calls of the four oracles and at most N moves. -/
def Bounded (A : Attacker (signer S W D)) (q N : ℕ) : Prop := (∀ vk, Law.Calls Call.isOra (A vk) q) ∧ Sends Call.isOra A N

/-! ## The reductions, for the hidden piece of the party i and run r of the party h -/
section
variable (w : RimeCapped.Win) (i : Fin ρ.T) (r : ℕ) (A : Attacker (signer S W D))
/-- The caller of the box of secrets. -/
def runStage := (upper (rest S W i) i (signer S W D) r).run A
/-- The adversary of Statement/Game. -/
def stage : Adversary D := (toIdeal S W D i).run ((bottom (signer S W D) (rest S W i) i).run (runStage i r A))
/-- One term for each honest identity key. -/
def identityTerms : ℝ := ∑ l, euf W.identity ((toSigner W.identity l).run ((Shell.toEuf (signer S W D)).run A))
/-- T² Q_run terms of IND-CCA. -/
def kemTerms : ℝ := ∑ j ∈ range (ρ.T ^ 2), ∑ l, cca W.kem ((toPair W.kem (ρ.T ^ 2) j l).run
  ((toKem (signer S W D) (winAt S W D w i) (rest S W i) i).run (runStage i r A)))
/-- One term of F for each key that the adversary does not hold. -/
def prfTerms : ℝ := ∑ l, prf W.prf ((toKey W.prf l).run ((toPrf (signer S W D) (winAt S W D w i) (rest S W i) i).run (runStage i r A)) ())

/-! ## The bound -/
/-- The calls of a step of a session, and of any step of an honest party or a layer. -/
def stepCalls (ρ : Row) : ℕ := ρ.T + 3 * ρ.K + 5
def layerCalls (ρ : Row) : ℕ := 300 * (2 * ρ.T + 1) ^ 2 + 5 * stepCalls ρ
/-- The unit of the terms for hash calls. -/
def unit (W : World ρ.T) (q N : ℕ) : ℝ := let M := layerCalls ρ * (N + 2)
  ((q + layerCalls ρ * (M + 2) + M + W.qRun * (M + W.qRun) + (ρ.T + 1) ^ 4 : ℕ) : ℝ) / 2 ^ 256
/-- The right side, where x r bounds the game with an ideal key in run r. -/
def total (q N : ℕ) (x : ℕ → ℝ) : ℝ := let u := unit W q N
  ρ.T * u + u ^ 2 + identityTerms A + ∑ r ∈ range W.qG,
    ((ρ.T + 2) * u + (ρ.T + 1) ^ 3 * u ^ 2 + kemTerms w i r A + prfTerms w i r A + x r)
/-- The calls of the hashes that stage makes. It makes at most N + 4 other moves. -/
def stageCalls (ρ : Row) (q N : ℕ) : ℕ := q + 2 * (stepCalls ρ + 1) * (N + 4)
/-- The right side with the bound of Theorem 1 in each run, where key gives the term of MLWE. -/
def full (key : Core.Caller ρ → ℝ) (q N : ℕ) : ℝ := total w i A q N fun r => let B := front D i (stage i r A)
  bound κ D w (stageCalls ρ q N) (N + 4) (key B) (Common.World.rom.stmsis65 (toTarget D B))
end

/-! ## The claims -/
/-- **From key generation to the ideal key,** for any row with at most 2^30 samples in a key check. -/
def ToIdealKey : Prop := ∀ (ρ : Row) S W (D : Draws ρ), Premises S W D → ∀ i ∉ W.C, ∀ w (A : Attacker (signer S W D)) q N, Bounded A q N →
  (game _ (winAt S W D w i)).chance A ≤ total w i A q N (fun r => chance D i w (stage i r A)) ∧
    ∀ r, Counted D (stage i r A) (stageCalls ρ q N) (N + 4)
/-- **Theorem 1** at each honest party i. -/
def UnforgeableWithKeys : Prop := ∀ ρ κ, RimeCapped.Fit ρ κ → ∀ D : Draws ρ, D.Near κ → ∀ S W, Premises S W D → ∀ i ∉ W.C,
  ∀ w (A : Attacker (signer S W D)) q N, Bounded A q N → (game _ (winAt S W D w i)).chance A ≤ full κ w i A (keyTerm D w) q N
/-- The same from MLWE with continuous errors, on grid pieces. -/
def ContinuousWithKeys : Prop := ∀ ρ κ, RimeCapped.Fit ρ κ → ¬ ρ.stock → ∀ D : Draws ρ, D.Near κ → ∀ S W, Premises S W D → ∀ i ∉ W.C,
  ∀ w (A : Attacker (signer S W D)) q N, Bounded A q N →
    (game _ (winAt S W D w i)).chance A ≤ full κ w i A (fun B => (1 + 1 / 2 ^ 14) * continuousTerm D w B) q N
/-- **Corollary 1,** under static corruption. The weak win has the bound of the approval win at any honest party. A win at some honest party has the sum of
the bounds over the honest parties. -/
def Corollary : Prop := ∀ ρ κ, RimeCapped.Fit ρ κ → ∀ D : Draws ρ, D.Near κ → ∀ S W, Premises S W D →
  ∀ (A : Attacker (signer S W D)) q N, Bounded A q N →
    (∀ i ∉ W.C, (game _ (weakWin S W D)).chance A ≤ full κ .approval i A (keyTerm D .approval) q N) ∧
    ∀ w, (game _ (winAtSome S W D w)).chance A ≤ ∑ i ∈ univ \ W.C, full κ w i A (keyTerm D w) q N
/-- The same from MLWE with continuous errors, on grid pieces. -/
def CorollaryContinuous : Prop := ∀ ρ κ, RimeCapped.Fit ρ κ → ¬ ρ.stock → ∀ D : Draws ρ, D.Near κ → ∀ S W, Premises S W D →
  ∀ (A : Attacker (signer S W D)) q N, Bounded A q N → let key (w) (B) := (1 + 1 / 2 ^ 14) * continuousTerm D w B
    (∀ i ∉ W.C, (game _ (weakWin S W D)).chance A ≤ full κ .approval i A (key .approval) q N) ∧
    ∀ w, (game _ (winAtSome S W D w)).chance A ≤ ∑ i ∈ univ \ W.C, full κ w i A (key w) q N
/-- **The calls of the reductions to the three primitives.** The shapes hold for each signing form that fits, and this form fits with work at most
layerCalls. So the forger asks for at most one signature in a move, and the two distinguishers make at most about 2^37 calls in a move at the eight rows. -/
def Shapes : Prop := (Shell.EufShape ∧ KemShape ∧ PrfShape) ∧ ∀ (ρ : Row) S W (D : Draws ρ), Premises S W D → ∀ i ∉ W.C,
  Hops.Fit (signer S W D) (rest S W i) i (stepCalls ρ) ∧ work (setting S W) (stepCalls ρ) ≤ layerCalls ρ
end RimeCapped.Keygen
