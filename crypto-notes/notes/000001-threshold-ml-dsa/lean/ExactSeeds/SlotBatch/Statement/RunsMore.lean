import ExactSeeds.SlotBatch.Statement.Runs
import ExactSeeds.SlotBatch.Statement.DeployedClaims
/-! # The factor for started names on slots: the count, a holder that refuses, the calls of the solvers, and one deployment

These are the claims of `Joined.Statement.RunsMore` on slots. The limits in the header of `Statement.Runs` stand. The layer by which a holder
refuses is for ideal streams and one holder that is known to be honest, and no claim here bounds a forger behind it. -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined
open Classical Finset Function Common Common.Regularity
open SlotRuns (Engine)
open SeedEngine (Sets)
open SeedEngine.Setup.Setting (Serves Wire Slot above client inner setSolver hiddenSets wiredTerms wiredSimulator setTerms)
open Suite
open scoped BigOperators

/-- A layer between the coordinator and the parties, by which holder `i` refuses to start after `runs` asks. -/
def Suite.limit {Γ : Profile} {G : Engine Γ} {S : Suite Γ G} (i : G.H) (runs : ℕ) : (c : S.Calls) → ℕ → S.Caller (S.Answers c × ℕ)
  | .inr (.start j x), n =>
    if j = i then if n < runs then (·, n + 1) <$> call (R := S.Answers) (.inr (.start j x)) else pure (.refused, n)
    else (·, n) <$> call (R := S.Answers) (.inr (.start j x))
  | c, n => (·, n) <$> call c

/-- **The count ranges over the list of one honest holder,** and tests each name in the lists of all honest holders. -/
def Listed : Prop := ∀ (Γ : Profile) (G : Engine Γ) (S : Suite Γ G) (C : Finset G.H) (m : S.Memory), ∀ i ∉ C,
  m.joined C = #{rid ∈ ((m.runs i).map (·.2.1)).toFinset | ∀ j ∉ C, ∃ y ∈ m.runs j, y.2.1 = rid}
/-- **A holder that refuses caps the count.** Behind this layer at an honest holder, the game with many keys is the game with the cap, for
each forger. -/
def Refusing : Prop := ∀ (H : Bytes → Out) (Γ : Profile) (G : Engine Γ) (S : Suite Γ G) (C : Finset G.H) (runs cap : ℕ) (strong : Bool),
  ∀ i ∉ C, ∀ B : S.Forger, let B' : S.Forger := Prod.fst <$> B.serve (limit i runs) 0
    playRuns H C runs cap strong B' = play H C cap strong B'
/-- **The bound of `KeysReduce` under a cap at one honest holder,** in place of the cap on the inputs of all parties. These inputs stay
in the bound of the engine. -/
def CappedReduce : Prop := ∀ (H : Bytes → Out) (expandA : Rho → Mat) (Γ : Profile) (G : Engine Γ) (S : Suite Γ G) (C : Finset G.H)
    (cap k r : ℕ) (strong : Bool) (B : S.Forger) (m : SeedEngine.Setting.Counts) (n : Counts),
    S.Fits expandA C k → G.Fits C k → Suite.Keeps B m n → ∀ i ∉ C, B.Calls (fun | .inr (.start j _) => j = i | _ => false) (r + 1) →
  S.game H C cap strong B ≤ SeedEngine.Setting.bound S.X m k 1 + (r + 1) *
    ((World.plain H expandA).Pr (game S.J H expandA C cap strong (guess H C r B)) + (n.batch.hashes + n.hashes : ℕ) / 2 ^ 256)
/-- **The counts of `SolverCalls`** for the solvers that run the game with the cap. -/
def RunsSolverCalls : Prop := ∀ (H : Bytes → Out) (Γ : Profile) (G : Engine Γ) (S : Suite Γ G) (Y : S.Keyring)
    (P : SeedEngine.Setup.Setting) (T : Serves S.E Y.keying P) (F : P.Dg → Y.keying.Fn) (W : P.Wiring) (C : Finset G.H)
    (runs cap pairs t l β : ℕ) (strong : Bool) (B : S.Attacker W) (m : SeedEngine.Setting.Counts) (n : Counts), B.Keeps m n pairs →
    S.X.Shaped → (∀ A, (S.J A).stepReads ≤ β) →
    B.Calls (fun | .inl (.inl (.inl .keys)) | .inl (.inl (.inl (.hash _))) => false | .inl (.inl (.inl _)) => true | _ => false) t →
    B.Calls (fun | .inl (.inl (.inr (.read ..))) => true | _ => false) l →
  let A := wholeRuns Y W H C runs cap strong B
  let A' := above T S.X F A
  A.Calls (fun | .inr (.stream ..) => true | _ => false) (n.streams G β) ∧
  (∀ x w, (GyreHelped.Links.Kem.opener Slot.host (client A') x w).Calls Sum.isRight (t * Fintype.card P.H)) ∧
  (inner A').Calls SeedEngine.Setup.Setting.Call.isStep t ∧
  (inner A').Calls SeedEngine.Setup.Setting.Call.isRead
    ((m.steps + m.tests) * (Fintype.card (Sym2 S.E.H) * (Fintype.card S.E.H + 1)) + (l + n.streams G β)) ∧
  ∀ a ∈ hiddenSets {S.E.plus}, let D := setSolver T S.X F Wire.opens (wiredSimulator W) {S.E.plus} a A
    D.Calls Sum.isRight (m.steps + m.tests + n.streams G β) ∧ D.Calls Sum.isLeft (m.calls S.E)
/-- **`WholeRunsReduce` for one deployment** and each set of corrupt parties whose holders lie in a set of `f`. -/
def RunsDeployed : Prop := ∀ (H : Bytes → Out) (expandA : Rho → Mat) (Γ : Profile) (I : Installation Γ) (cap k r pairs ways : ℕ)
    (δ η : ℝ) (strong : Bool) (m : SeedEngine.Setting.Counts) (n : Counts), I.Fits expandA ∅ k δ ways →
    (∀ A, reading (I.S.J A) n δ ways ≤ η) → ∀ (D : Finset I.P.H) (U : Sets I.G.H Γ.f), I.holders D ⊆ U.1 →
  let I' := I.under D U
  let C := I.holders D
  ∀ B : I'.S.Attacker I'.W, B.Keeps m n pairs →
    wholeGameRuns I'.Y I'.T I'.F I'.W H C (r + 1) cap strong B ≤
      keyTerms I'.Y I'.T I'.F I'.W H C (r + 1) cap strong B m pairs δ ways + SeedEngine.Setting.bound I.S.X m k 1 + (r + 1) *
        ((World.plain H expandA).Pr (game I'.S.J H expandA C cap strong (toOne I'.Y I'.T I'.F I'.W H C r B)) +
          (n.batch.hashes + n.hashes : ℕ) / 2 ^ 256 + η)
open Fips204 in
open Fips204.Fixed (plain toReal advantage runsOut) in
/-- **`WholeRunsAtDesign` for one deployment** and each such set. -/
def RunsDeployedAtDesign : Prop := ∀ (X : Xof) (Γ : Profile) (I : Installation Γ) (strong brief : Bool) (Q l l' r pairs ways : ℕ)
    (δ η : ℝ) (m : SeedEngine.Setting.Counts) (n : Counts) (pre : Bytes) (solver : LowBits.Solver),
    I.Fits (matrixOf X.G .least) ∅ (Engine.least brief) δ ways → (∀ A, reading (I.S.J A) n δ ways ≤ η) →
    I.S.E.Paired l → I.S.E.Rings l I.S.X.used → m.Capped I.S.X → (brief → m.tests ≤ 2 ^ 72) → Sized I.S.J l' n brief →
    (Q : ℝ) ≤ 5.14 * 2 ^ 64 →
    Fintype.card I.P.K = 2 ^ 256 → Fintype.card I.P.Dg = 2 ^ 512 → Fintype.card I.P.Id ≤ 2 ^ 64 → Fintype.card I.P.H ≤ 32 →
    I.W.κ.failure ≤ 1 / 2 ^ 174 → pairs ≤ 2 ^ 128 → ∀ (D : Finset I.P.H) (U : Sets I.G.H Γ.f), I.holders D ⊆ U.1 →
  let I' := I.under D U
  let C := I.holders D
  ∃ h : ∀ A, (I'.S.J A).D.Sound, ∀ B : I'.S.Attacker I'.W, B.Keeps m n pairs →
  let V := plain X .least
  let Z := Γ.setting
  let A := wholeRuns I'.Y I'.W X.out C (r + 1) Q strong B
  let E : Fixed.Forger := toReal X .least (LowBits.reduce V pre solver (2 ^ 38) (Online.toStock V Z 813
    (Protocol.toOnline V Γ (written I'.S.J h) C Q (toWritten I'.S.J h V C (toOne I'.Y I'.T I'.F I'.W X.out C r B)))))
  let named : ℝ := wiredTerms (above I'.T I'.S.X I'.F A) +
    |setTerms I'.T I'.S.X I'.F Wire.opens (wiredSimulator I'.W) {I'.S.E.plus} A| + I'.S.E.readCost m (m.steps + m.tests) δ ways
  let hard : ℝ := Fixed.chance X .least strong false E - advantage X .least strong false E (Q + 2 ^ 38) + runsOut X .least strong false E
  let premises : ℝ := matrixFails X.G .least + LowBits.atypical V pre Stock.key (813 + 1) +
    𝔼 rho, min 1 (Q * (if strong then Further.strongTerm Z 813 else Z.term) (matrixOf X.G .least rho))
  wholeGameRuns I'.Y I'.T I'.F I'.W X.out C (r + 1) Q strong B ≤ named + 1 / 2 ^ 125 + Fintype.card I.P.Id / 2 ^ 169 +
    machinery brief + (r + 1) * (machinery brief + 1 / 2 ^ 127 + η + 1.07 * (hard + premises + 1 / 2 ^ 123)) ∧
  ∀ pk, (E pk).Calls (·.isRight) (Q + 2 ^ 38)
end ExactSeeds.SlotBatch.Joined
