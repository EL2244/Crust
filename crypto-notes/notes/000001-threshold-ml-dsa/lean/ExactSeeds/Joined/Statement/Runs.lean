import ExactSeeds.Joined.Statement.WholeDeployed
import ExactSeeds.Joined.Statement.WrittenDesign
import SeedEngine.Setup.Statement.Honest
/-! # Many keys: a factor for the names that all honest holders have started

In `Statement.KeyClaims` and `Statement.WholeClaims` the factor `r + 1` bounds the inputs that honest parties take for key generation, on all
answers, and the start of one party counts. Here the game counts the names of runs that each honest holder has started, and the
forger loses if there are more than `r + 1` at the end. The reductions are those of these two files.

**Limits.**
* The claims are weaker than Theorem 10, whose factor counts the runs in which the seed shows. Here runs that stop before the seed
  count too. The factor also multiplies the terms under a key and the guess of the seed.
* The coordinator sets the count. One salt and one start at each honest holder add a name, and no party counts or refuses. So
  callers must cap starts from outside. `OneCap` takes such a cap as a premise on the asks to one honest holder. A deployment does not
  know an honest holder, so `f + 1` holders must cap, over restarts too. The coordinator can spend such a cap and so end key generation.
* Inputs that single parties take leave the factor only. They stay in the bound of the engine, once each in the term for the link,
  and the caps at the design stop them at `2⁶⁴`.
* The solvers for the KEM and for `F` evaluate the count, which is cheap if it tests the names in the list of one honest holder only.
  No claim here splits their term for long streams, as `Statement.WholeLong` does for the game with no cap.
* At a spoil of key generation the simulator of the engine keeps its conditional draw. `Statement.Played` shows a run with no
  corrupt holder only.

All other premises and limits of `Statement.Keys`, `Statement.Whole`, `Statement.WholeDeployed` and `Statement.Claims` stand. A suite fits one
corrupt set, and `Statement.RunsMore` has forms for one deployment and a layer by which a holder refuses. -/
noncomputable section
namespace ExactSeeds.Joined
open Classical Finset Function Common Common.Regularity
open Shares (Engine)
open SeedEngine.Setting (Call real)
open SeedEngine.Setup.Setting (Serves Wire Joint above wired wiredBound wiredTerms wiredSimulator setTerms)
open scoped BigOperators

namespace Suite
variable {Γ : Profile} {G : Engine Γ} {S : Suite Γ G}
/-- The number of names of runs that each honest holder has started, whatever came of them. -/
def Memory.joined (m : S.Memory) (C : Finset G.H) : ℕ := #{rid : S.E.Dg | ∀ i ∉ C, ∃ y ∈ m.runs i, y.2.1 = rid}
variable (Y : S.Keyring) {P : SeedEngine.Setup.Setting} (T : Serves S.E Y.keying P) (F : P.Dg → Y.keying.Fn) (W : P.Wiring)
  (H : Bytes → Out) (C : Finset G.H) (runs cap : ℕ) (strong : Bool)
/-- The game of `Statement.Keys`, which is lost beyond `runs` such names. -/
def playRuns (B : S.Forger) : Prog S.E.Call (Call.Ans S.E) Prop := do
  let ((kid, msg, σ), m, w) ← B.serve (host call C (apart H C)) (⟨0, fun _ => [], fun _ _ => none⟩, fun _ => none)
  pure (m.joined C ≤ runs ∧ Wins H C cap strong m kid ((w kid).elim (.start _) (·.1.1)) msg σ)
def gameRuns (B : S.Forger) : ℝ := (real S.X).Pr (playRuns H C runs cap strong B)
/-- The same for the game of `Statement.Whole`. -/
def wholeRuns (B : S.Attacker W) : Joint Y.keying P (Wire W) Wire.Ans Prop := do
  let ((kid, msg, σ), m, w) ← B.serve (parties Y W call C fun kid => onStore Y H C kid (streamed Y W kid))
    (⟨0, fun _ => [], fun _ _ => none⟩, Stores.start)
  pure (m.joined C ≤ runs ∧ Wins H C cap strong m kid (w kid).1 msg σ)
def wholeGameRuns (B : S.Attacker W) : ℝ := wired (above T S.X F (wholeRuns Y W H C runs cap strong B))
/-- The terms for keys, as in `forKeys`, for solvers that run this game. The number `ways` is 1 if programs read hidden streams in more
than one way. -/
def keyTerms (B : S.Attacker W) (m : SeedEngine.Setting.Counts) (pairs : ℕ) (δ : ℝ) (ways : ℕ) : ℝ :=
  let A := wholeRuns Y W H C runs cap strong B
  wiredBound (above T S.X F A) pairs + |setTerms T S.X F Wire.opens (wiredSimulator W) {S.E.plus} A| +
    S.E.readCost m (m.steps + m.tests) δ ways
end Suite
open Suite

/-- **Many keys reduce to one ideal key,** at a factor for the names that each honest holder has started. -/
def RunsReduce : Prop := ∀ (H : Bytes → Out) (expandA : Rho → Mat) (Γ : Profile) (G : Engine Γ) (S : Suite Γ G) (C : Finset G.H)
    (cap k r : ℕ) (strong : Bool) (B : S.Forger) (m : SeedEngine.Setting.Counts) (n : Counts),
    S.Fits expandA C k → G.Fits C k → Suite.Keeps B m n →
  gameRuns H C (r + 1) cap strong B ≤ SeedEngine.Setting.bound S.X m k 1 + (r + 1) *
    ((World.plain H expandA).Pr (game S.J H expandA C cap strong (guess H C r B)) + (n.batch.hashes + n.hashes : ℕ) / 2 ^ 256)
/-- **A cap on the asks to one honest holder is enough.** If it gets at most `runs` asks to start, refused ones among them, both games are
those of `Statement.Keys` and `Statement.Whole`. This is a premise on callers. -/
def OneCap : Prop := ∀ (H : Bytes → Out) (Γ : Profile) (G : Engine Γ) (S : Suite Γ G) (C : Finset G.H) (runs cap : ℕ) (strong : Bool),
  ∀ i ∉ C, let starts : S.Calls → Bool := fun | .inr (.start j _) => j = i | _ => false
  (∀ B : S.Forger, B.Calls starts runs → playRuns H C runs cap strong B = play H C cap strong B) ∧
  ∀ (Y : S.Keyring) (P : SeedEngine.Setup.Setting) (W : P.Wiring) (B : S.Attacker W), B.Calls (Acts.mark starts) runs →
    wholeRuns Y W H C runs cap strong B = whole Y W H C cap strong B
/-- **The bound of `KeysUnforgeable`** with this factor, for the reduction that runs the written draw. -/
def RunsUnforgeable : Prop := ∀ (H : Bytes → Out) (expandA : Rho → Mat) (Γ : Profile) (G : Engine Γ) (S : Suite Γ G)
    (h : ∀ A, (S.J A).D.Sound) (C : Finset G.H) (Q L k r : ℕ) (B : S.Forger) (m : SeedEngine.Setting.Counts) (n : Counts) (ε : ℝ),
    S.Fits expandA C k → (∀ A, (S.J A).Fits A C k) → G.Fits C k → Suite.Keeps B m n → (∀ A, (S.J A).term n k ≤ ε) →
    Γ.σ.delta < 1 →
  let V : World := .plain H expandA
  let U := Γ.setting
  let B' := Online.toStock V U L (Protocol.toOnline V Γ (written S.J h) C Q (toWritten S.J h V C (guess H C r B)))
  let each : ℝ := (n.batch.hashes + n.hashes : ℕ) / 2 ^ 256 + ε + G.bound n.runs k
  gameRuns H C (r + 1) Q false B ≤ SeedEngine.Setting.bound S.X m k 1 + (r + 1) * (each + U.theta ^ Q *
    (V.euf65 true (L + 1) B' + (𝔼 rho, min 1 (Q * U.term (expandA rho))) + Q / 2 ^ 299)) ∧
  gameRuns H C (r + 1) Q true B ≤ SeedEngine.Setting.bound S.X m k 1 + (r + 1) * (each + U.theta ^ Q *
    (V.suf65 true (L + 1) B' + (𝔼 rho, min 1 (Q * Further.strongTerm U L (expandA rho))) + Q / 2 ^ 299)) ∧
  ∀ pk, (B' pk).Calls Sum.isRight Q
/-- **The whole protocol reduces to one ideal key,** at this factor. -/
def WholeRunsReduce : Prop := ∀ (H : Bytes → Out) (expandA : Rho → Mat) (Γ : Profile) (G : Engine Γ) (S : Suite Γ G) (Y : S.Keyring)
    (P : SeedEngine.Setup.Setting) (T : Serves S.E Y.keying P) (F : P.Dg → Y.keying.Fn) (W : P.Wiring)
    (C : Finset G.H) (cap k r pairs ways : ℕ) (δ η : ℝ) (strong : Bool) (B : S.Attacker W)
    (m : SeedEngine.Setting.Counts) (n : Counts), P.Ok → S.Fits expandA C k → (∀ A, (S.J A).Fits A C k) → G.Fits C k →
    Y.Reads δ ways → B.Keeps m n pairs → (∀ A, reading (S.J A) n δ ways ≤ η) →
  wholeGameRuns Y T F W H C (r + 1) cap strong B ≤
    keyTerms Y T F W H C (r + 1) cap strong B m pairs δ ways + SeedEngine.Setting.bound S.X m k 1 + (r + 1) *
      ((World.plain H expandA).Pr (game S.J H expandA C cap strong (toOne Y T F W H C r B)) +
        (n.batch.hashes + n.hashes : ℕ) / 2 ^ 256 + η)
/-- The game makes the calls of `Suite.whole`. `Statement.RunsMore` counts those of its solvers. -/
def RunsCalls : Prop := ∀ (H : Bytes → Out) (Γ : Profile) (G : Engine Γ) (S : Suite Γ G) (Y : S.Keyring)
    (P : SeedEngine.Setup.Setting) (W : P.Wiring) (C : Finset G.H) (runs cap : ℕ) (strong : Bool) (B : S.Attacker W) o n,
  (wholeRuns Y W H C runs cap strong B).Calls o n ↔ (whole Y W H C cap strong B).Calls o n
/-- **The bound of `WrittenWhole`** with this factor. -/
def WholeRunsUnforgeable : Prop := ∀ (H : Bytes → Out) (expandA : Rho → Mat) (Γ : Profile) (G : Engine Γ) (S : Suite Γ G)
    (h : ∀ A, (S.J A).D.Sound) (Y : S.Keyring) (P : SeedEngine.Setup.Setting) (T : Serves S.E Y.keying P) (F : P.Dg → Y.keying.Fn)
    (W : P.Wiring) (C : Finset G.H) (Q L k r pairs ways : ℕ) (δ η ε : ℝ)
    (B : S.Attacker W) (m : SeedEngine.Setting.Counts) (n : Counts), P.Ok → S.Fits expandA C k → (∀ A, (S.J A).Fits A C k) →
    G.Fits C k → Y.Reads δ ways → B.Keeps m n pairs → (∀ A, reading (S.J A) n δ ways ≤ η) →
    (∀ A, (S.J A).term n k ≤ ε) → Γ.σ.delta < 1 →
  let V : World := .plain H expandA
  let U := Γ.setting
  let B' := Online.toStock V U L (Protocol.toOnline V Γ (written S.J h) C Q (toWritten S.J h V C (toOne Y T F W H C r B)))
  let first (strong : Bool) : ℝ := keyTerms Y T F W H C (r + 1) Q strong B m pairs δ ways + SeedEngine.Setting.bound S.X m k 1
  let each : ℝ := (n.batch.hashes + n.hashes : ℕ) / 2 ^ 256 + η + ε + G.bound n.runs k
  wholeGameRuns Y T F W H C (r + 1) Q false B ≤ first false + (r + 1) * (each + U.theta ^ Q *
    (V.euf65 true (L + 1) B' + (𝔼 rho, min 1 (Q * U.term (expandA rho))) + Q / 2 ^ 299)) ∧
  wholeGameRuns Y T F W H C (r + 1) Q true B ≤ first true + (r + 1) * (each + U.theta ^ Q *
    (V.suf65 true (L + 1) B' + (𝔼 rho, min 1 (Q * Further.strongTerm U L (expandA rho))) + Q / 2 ^ 299)) ∧
  ∀ pk, (B' pk).Calls Sum.isRight Q
open Fips204 Fips204.Fixed in
/-- **The bound of `WholeAsWritten` for the reduction that runs the written draw,** with the factor for started names, and with that for
inputs. -/
def WholeRunsStandard : Prop := ∀ (X : Xof) (b : Bound) (Γ : Profile) (G : Engine Γ) (S : Suite Γ G) (h : ∀ A, (S.J A).D.Sound)
    (Y : S.Keyring) (P : SeedEngine.Setup.Setting) (T : Serves S.E Y.keying P) (F : P.Dg → Y.keying.Fn) (W : P.Wiring)
    (C : Finset G.H) (strong : Bool) (Q L M k r pairs ways : ℕ) (δ η ε : ℝ)
    (B : S.Attacker W) (m : SeedEngine.Setting.Counts) (n : Counts) (pre : Bytes) (solver : LowBits.Solver), P.Ok →
    S.Fits (matrixOf X.G b) C k → (∀ A, (S.J A).Fits A C k) → G.Fits C k → Y.Reads δ ways → B.Keeps m n pairs →
    (∀ A, reading (S.J A) n δ ways ≤ η) → (∀ A, (S.J A).term n k ≤ ε) → Γ.σ.delta < 1 → b.tries = L + 1 → b.ball ≤ 256 →
  let V := plain X b
  let U := Γ.setting
  let D : Fixed.Forger := toReal X b (LowBits.reduce V pre solver M (Online.toStock V U L
    (Protocol.toOnline V Γ (written S.J h) C Q (toWritten S.J h V C (toOne Y T F W X.out C r B)))))
  let derived : ℝ :=
    - advantage X b strong false D (Q + M) + (Q + M) ^ 2 / 2 ^ 256 + matrixFails X.G b + runsOut X b strong false D
  let hidden : ℝ := LowBits.atypical V pre Stock.key (L + 1) + LowBits.cone M + M / 2 ^ 512
  let each : ℝ := (n.batch.hashes + n.hashes : ℕ) / 2 ^ 256 + η + ε + G.bound n.runs k + U.theta ^ Q *
    (Fixed.chance X b strong false D + derived + hidden +
      (𝔼 rho, min 1 (Q * (if strong then Further.strongTerm U L else U.term) (matrixOf X.G b rho))) + Q / 2 ^ 299)
  wholeGameRuns Y T F W X.out C (r + 1) Q strong B ≤ keyTerms Y T F W X.out C (r + 1) Q strong B m pairs δ ways +
    SeedEngine.Setting.bound S.X m k 1 + (r + 1) * each ∧
  (m.names ≤ r + 1 → wholeGame Y T F W X.out C Q strong B ≤ once Y T F W X.out C Q strong B m pairs k δ ways + (r + 1) * each) ∧
  ∀ pk, (D pk).Calls (·.isRight) (Q + M)
open Fips204 in
open Fips204.Fixed (plain toReal advantage runsOut) in
/-- **The figure of `WholeAtDesign`** with this factor, for the reduction that runs the written draw, and with the sizes of `Setup.AtSize`.
The terms that stay named are those of the solvers against the KEM and `F`, of the finders of collisions, and the prices of reading. They have no figure
here, and with streams from AES they are the largest terms, `2⁻³⁶` to `2⁻³³` by `proofs/yedoma.md`. At `r + 1 = 2⁶⁴` the computed part is no better than
`2⁻⁵⁶`. At `2⁶⁴` names of runs of the set-up its own term is `2⁻¹⁰⁵`, with up to `2⁶⁹` terms each for the KEM and for `F`. Among the parameter sets of
ML-KEM, only ML-KEM-1024 meets the premise on failures. -/
def WholeRunsAtDesign : Prop := ∀ (X : Xof) (Γ : Profile) (G : Engine Γ) (S : Suite Γ G) (h : ∀ A, (S.J A).D.Sound) (Y : S.Keyring)
    (P : SeedEngine.Setup.Setting) (T : Serves S.E Y.keying P) (F : P.Dg → Y.keying.Fn) (W : P.Wiring) (C : Finset G.H)
    (strong : Bool) (Q l l' r pairs ways : ℕ) (δ η : ℝ) (B : S.Attacker W) (m : SeedEngine.Setting.Counts) (n : Counts)
    (pre : Bytes) (solver : LowBits.Solver), P.Ok → S.Fits (matrixOf X.G .least) C (q ^ 11) → (∀ A, (S.J A).Fits A C (q ^ 11)) →
    G.Fits C (q ^ 11) → Y.Reads δ ways → B.Keeps m n pairs → (∀ A, reading (S.J A) n δ ways ≤ η) →
    S.E.Paired l → S.E.Rings l S.X.used → m.Capped S.X → Sized S.J l' n → (Q : ℝ) ≤ 5.14 * 2 ^ 64 →
    Fintype.card P.K = 2 ^ 256 → Fintype.card P.Dg = 2 ^ 512 → Fintype.card P.Id ≤ 2 ^ 64 → Fintype.card P.H ≤ 32 →
    W.κ.failure ≤ 1 / 2 ^ 174 → pairs ≤ 2 ^ 128 →
  let V := plain X .least
  let U := Γ.setting
  let A := wholeRuns Y W X.out C (r + 1) Q strong B
  let D : Fixed.Forger := toReal X .least (LowBits.reduce V pre solver (2 ^ 38) (Online.toStock V U 813
    (Protocol.toOnline V Γ (written S.J h) C Q (toWritten S.J h V C (toOne Y T F W X.out C r B)))))
  let named : ℝ := wiredTerms (above T S.X F A) + |setTerms T S.X F Wire.opens (wiredSimulator W) {S.E.plus} A| +
    S.E.readCost m (m.steps + m.tests) δ ways
  let hard : ℝ := Fixed.chance X .least strong false D - advantage X .least strong false D (Q + 2 ^ 38) + runsOut X .least strong false D
  let premises : ℝ := matrixFails X.G .least + LowBits.atypical V pre Stock.key (813 + 1) +
    𝔼 rho, min 1 (Q * (if strong then Further.strongTerm U 813 else U.term) (matrixOf X.G .least rho))
  wholeGameRuns Y T F W X.out C (r + 1) Q strong B ≤ named + 1 / 2 ^ 125 + Fintype.card P.Id / 2 ^ 169 + 1 / 2 ^ 120 +
    (r + 1) * (1 / 2 ^ 120 + 1 / 2 ^ 127 + η + 1.07 * (hard + premises + 1 / 2 ^ 123)) ∧
  ∀ pk, (D pk).Calls (·.isRight) (Q + 2 ^ 38)
end ExactSeeds.Joined
