import Rep3.Spec.EndToEnd
import Potluck.Spec.BlackBoxThreshold
/-!
# The three-party deployments from ordinary unforgeability of FAEST′

This chains `thm:e2e` with `thm:blackbox` for classical adversaries and a static corruption. `H₂⁰`, `H₂³`, `H₃` and `H₇` are random
oracles, which the adversary and the honest parties call outside the MPC protocol. The other hashes are the fixed function `D.H`.
The differences from the paper are those of `EndToEnd.lean`, but for the first one in `Composition.lean`, and the losses are those of
`BlackBoxThreshold.lean`. The proofs are in `Rep3/EndToEnd/Oracle*.lean`.
-/
namespace Faest.Rep3.E2E
open Prog hiding pure bind
open BlackBox
variable {S : Sig} {m : Nat} {α : Type}

/-- The interface `S` with a hash oracle. -/
abbrev AndHash (S : Sig) (m : Nat) : Sig := ⟨S.Q ⊕ Query, fun | .inl q => S.R q | .inr _ => BitVec m⟩

def calling (p : Prog S α) : Prog (AndHash S m) α := p.lift fun q => ask (S := AndHash S m) (.inl q)
def hashing (p : Prog (RO m) α) : Prog (AndHash S m) α := p.lift (S := RO m) fun q => ask (S := AndHash S m) (.inr q)

/-- Sample the four random oracles lazily, and answer the other hashes by `H`. -/
def sampling (H : Query → BitVec m) : (q : (AndHash S m).Q) → Cache m → Prog S ((AndHash S m).R q × Cache m)
  | .inl q, c => .query q fun a => pure (a, c)
  | .inr q, c => if isRandom q.tag then (lazyRO q c).noOracle else pure (H q, c)

abbrev OracleAdversary (C : Ctx) := Dealt C → Prog (AndHash (Api C) C.P.M) (Bits × List Bits)

/-- As `Adversary.Bounded`, with at most `qh t` queries to the random oracle `t`. -/
def OracleAdversary.Bounded {C : Ctx} (A : OracleAdversary C) (qh : Tag → Nat) (qr qs : Nat) : Prop := ∀ start,
  (∀ t, isRandom t → (A start).AtMost (Sum.elim (fun _ => false) (·.tag = t)) (qh t)) ∧
  (A start).AtMost (Sum.elim Call.isRequest fun _ => false) qr ∧ (A start).AtMost (Sum.elim Call.isSign fun _ => false) qs

namespace Scenario
variable (D : Scenario)

/-! ## The game -/
section
variable (owner : Option (Owner D.C))

/-- As `parties`. The two rounds and the owner call the oracle. -/
def oracleParties : (q : (AndHash (Api D.C) D.C.P.M).Q) → Memory D.C →
    Prog (AndHash (Needs D.C) D.C.P.M) ((AndHash (Api D.C) D.C.P.M).R q × Memory D.C)
  | .inr q, s => .query (.inr q) fun a => pure (a, s)
  | .inl (.round1 ses i Q msg key), s =>
    match D.ready owner s ses i with
    | none => pure (none, s)
    | some (pk, _) =>
      if ¬ Q[i] ∨ ¬ (trio D.C).isQuorum (ses.sid D.C) Q then pure (none, s) else do
      let r : (trio D.C).Request := ⟨ses.sid D.C, Q, ← hashing (D.C.digest pk msg)⟩
      let coins ← calling (D.expand pk ses i)
      let masks ← calling (mapList (D.mask pk r key i) (((trio D.C).members Q).filter (· ≠ i)))
      pure (some (wordPart ses.batch ((trio D.C).round1 coins i Q r.mu masks)), { s with votes := ⟨r, i, msg⟩ :: s.votes })
  | .inl (.round2 ses i msg a m), s =>
    match D.ready owner s ses i with
    | none => pure (.refused, s)
    | some (pk, ch2) => do
      let mu ← hashing (D.C.digest pk msg)
      let coins ← calling (D.expand pk ses i)
      if m ≠ (trio D.C).mac coins a mu then pure (.badMac, s) else
      pure ((← hashing (D.C.challenge ch2 a mu)).elim .noCounter fun c => .pads c ((ses.batch.code D.C).release c.1 coins.pad), s)
  | .inl (.sign msg rho), s =>
    match owner with
    | none => pure (none, s)
    | some o => do
      let σ ← hashing (D.C.sign' o.k o.pk msg rho)
      pure (σ, { s with signed := (msg, σ) :: s.signed })
  | .inl q, s => calling (D.parties owner q s)

/-- As `wins`. -/
def oracleWins (strong : Bool) (out : Bits × List Bits) (s : Memory D.C) : Prog D.C.O Bool := do
  let valid ← mapList (fun i => (D.holding owner s i).elim (pure false) fun h => do
    pure ((← mapList (D.C.verifyBits' h.1 out.1) out.2).all id)) (List.finRange 3)
  pure ((trio D.C).singleUse { corrupt := D.corrupt.toList, votes := s.votes } && valid.any id &&
    decide out.2.Nodup && decide (D.timesSigned s out.1 < out.2.length) && (strong || D.timesSigned s out.1 == 0))

end
variable (M : Simulation D.C) (strong : Bool) (A : OracleAdversary D.C)

def oraclePlay : Prog (AndHash (Needs D.C) D.C.P.M) Bool := do
  let owner ← D.drawOwner
  let r ← (A (D.told owner)).simulate (D.oracleParties owner) {}
  hashing (D.oracleWins owner strong r.1 r.2)

/-- As `experiment`. -/
def oracleExperiment : Prog (Boxes D.C) Bool :=
  (((D.oraclePlay strong A).simulate (sampling D.H) []).simulate (keys D.C) []).bind (.pure ·.1.1)

/-- As `advantage`. -/
def oracleAdvantage : Rat := (((D.oracleExperiment strong A).simulate (realBoxes D) fun _ => {}).bind (.pure ·.1)).prob

/-! ## The reductions -/

/-- As `distinguisher`. It samples the four oracles itself. -/
def oracleDistinguisher : Prog Streams Bool := ((D.oracleExperiment strong A).simulate (D.givenStreams M) fun _ => {}).bind (.pure ·.1)

/-- As `simulatedParties`. Queries to the random oracles are passed on. -/
def oracleSimulated (pk : PK D.C.P) (keyLeak : Result) : (q : (AndHash (Api D.C) D.C.P.M).Q) → Simulated D.C →
    Prog D.Ideal ((AndHash (Api D.C) D.C.P.M).R q × Simulated D.C)
  | .inr q, s => if isRandom q.tag then .query (.ro q) fun a => pure (a, s) else pure (D.H q, s)
  | .inl (.round1 ses i Q msg key), s =>
    if (D.ready (D.dummyOwner pk) s.memory ses i).isNone then pure (none, s) else do
    let mu ← (D.C.digest pk msg).lift fun q => ask (S := D.Ideal) (.ro q)
    let known := (D.corrupt.filter (Q[·])).elim (.replicate _ 0) fun c =>
      D.prf.mask key (withHash D.H (D.C.label pk), ⟨ses.sid D.C, Q, mu⟩, (trio D.C).pair i c)
    .query (.round1 (ses.sid D.C) i Q msg known) fun y => pure (Option.map (wordPart ses.batch) y, s)
  | .inl q, s => D.simulatedParties M pk keyLeak q s

/-- As `forger`. -/
def oracleForger : Static.Forger (trio D.C) := fun pk shares => do
  let o ← D.generated pk (fun i => (shares i).getD default) (D.retries + 1)
  let r ← (A (if D.dealt then some (pk, D.corrupt.bind shares) else none)).simulate
    (D.oracleSimulated M pk ((withhold D.helper o).leak D.corrupt)) {}
  pure r.1

/-- The forger against one signer with presignatures, and the distinguisher for the PRF. -/
def singleForger : D.C.PreForger := Static.reduction D.setup (D.oracleForger M A)
def prfDistinguisher : Prog (Static.PrfSig (trio D.C)) Bool := Static.experiment D.setup strong (D.oracleForger M A)

/-- The signatures that an owner makes. -/
def owed (qs : Nat) : Nat := if D.dealt then qs else 0

end Scenario

/-- `bound` holds the advantage of a forger against `N` ordinary signatures (a chosen-message forger, by `RandomIsChosen`) and those of
distinguishers for AES as a PRP. The difference in brackets is an advantage against the PRF. -/
def FromOrdinary : Prop := ForAllDeployments fun D M => D.C.TablesOK → D.C.WtreeInjective →
  ∀ (A : OracleAdversary D.C) qh qr qs, A.Bounded qh qr qs →
  ∀ strong det (N : Nat) [NeZero N] (η η' : Rat), D.owed qs + D.qp ≤ N → 0 ≤ η → 0 ≤ η' →
    let q t := qh t + if t = .H20 then 3 * qr else 0
    let P := D.prfDistinguisher M strong A
    D.oracleAdvantage strong A ≤ advCtr D.counter η (D.oracleDistinguisher M strong A) + (1 + η) *
      (bound D.C D.H N strong det (D.singleForger M A) q η' + epsDigest D.C (q .H20 + D.owed qs + 3)
        + (probMixed D.H (Static.withPrf D.prf P) - probMixed D.H (Static.withRandom P))
        + ((173 * (D.qp + 1) + qr : Nat) : Rat) / 2 ^ 128)

/-- No distinguisher for the PRP has an advantage above `ε`. -/
def Scenario.PrpAtMost (D : Scenario) (M : Simulation D.C) (strong : Bool) (A : OracleAdversary D.C) (N : Nat) [NeZero N] (ε : Rat) : Prop :=
  ∀ j J, D.C.advPRP 0 (Pred.distinguisher D.C D.H (predictor D.C N strong (D.singleForger M A)) j J) ≤ ε

/-- The game of the single signer is the textbook one. -/
def Scenario.ordinaryBound (D : Scenario) (M : Simulation D.C) (strong det : Bool) (A : OracleAdversary D.C) (N : Nat) [NeZero N]
    (η ε : Rat) : Rat :=
  let P := D.prfDistinguisher M strong A
  advCtr D.counter η (D.oracleDistinguisher M strong A) + (1 + η) *
    (probMixed D.H (Checks.cmaGame D.C strong det (asCma D.C (BlackBox.forger D.C N strong (D.singleForger M A)))) + 112 * N * ε
      + (probMixed D.H (Static.withPrf D.prf P) - probMixed D.H (Static.withRandom P)) + 1 / 2 ^ 63)

/-- The same for at most `2^32` sessions and signatures, `2^64` requests and `2^80` queries to each oracle. -/
def FromOrdinaryNumbers : Prop := ForAllDeployments fun D M => D.C.TablesOK → D.C.WtreeInjective →
  ∀ (A : OracleAdversary D.C) qs, A.Bounded (fun _ => 2 ^ 80) (2 ^ 64) qs →
  ∀ strong det (N : Nat) [NeZero N] (η ε : Rat), D.owed qs + D.qp ≤ N → N ≤ 2 ^ 32 → 0 ≤ η → D.PrpAtMost M strong A N ε →
    D.oracleAdvantage strong A ≤ D.ordinaryBound M strong det A N η ε

/-- The calls of the four kinds of programs in these bounds. -/
def FromOrdinaryResources : Prop := ∀ (D : Scenario) M, D.Standard → ∀ (A : OracleAdversary D.C) qh qr qs, A.Bounded qh qr qs →
  ∀ strong (N : Nat) [NeZero N], D.owed qs + D.qp ≤ N →
    let B := forger D.C N strong (D.singleForger M A)
    (∀ pk, (asCma D.C B pk).AtMost Ctx.WQ.isSign N) ∧
    (∀ pk signed t, isRandom t → (B pk signed).AtMost (fun x : Query => x.tag = t)
      (qh t + 1 + if t = .H20 then 3 * qr + 2 * N + 1 else if t = .H23 then 2 ^ 32 else 0)) ∧
    (D.C.nMarked ≤ 110 ∧ ∀ j J, (Pred.distinguisher D.C D.H (predictor D.C N strong (D.singleForger M A)) j J).AtMost (fun _ => true) 32) ∧
    (D.prfDistinguisher M strong A).AtMost Static.PrfQ.isCoins (3 * D.qp) ∧
    (D.prfDistinguisher M strong A).AtMost Static.PrfQ.isMask (3 * qr) ∧
    (D.oracleDistinguisher M strong A).AtMost (fun _ => true) (D.qp + 1)

/-- Answer all hash queries by `H`. -/
def fixing (H : Query → BitVec m) (p : Prog (AndHash S m) α) : Prog S α :=
  p.lift (S := AndHash S m) fun | .inl q => ask q | .inr q => pure (H q)

/-- With fixed functions in the place of the four oracles this is the game of `RealGame.lean`, and neither the programs of the box nor
our listings depend on these functions. -/
def OraclesStayOutside : Prop := ∀ (D : Scenario) (H : Query → D.C.Ans), (∀ q, isRandom q.tag = false → H q = D.H q) →
  let D' : Scenario := { D with H }
  (∀ strong A, ((fixing H (D.oraclePlay strong A)).simulate (keys D.C) []).bind (.pure ·.1) =
    D'.experiment strong fun start => fixing H (A start)) ∧
  D'.program = D.program ∧ ∀ s T sk (e : D.C = faest s T sk), ourListing D' e = ourListing D e

/-- `x` is the mean of `f` over the four oracles: some program has the probability `f H` under each `H`, and `x` with the oracles. -/
def Averages (H₀ : Query → BitVec m) (f : (Query → BitVec m) → Rat) (x : Rat) : Prop :=
  let Has (p : Prog (RO m) Bool) := ∀ H, (∀ q, isRandom q.tag = false → H q = H₀ q) → probWith H p = f H
  (∃ p, Has p) ∧ ∀ p, Has p → probMixed H₀ p = x

/-- Answer the forger's hash queries by `H`. -/
def answering {G : Group} (H : Query → G.C.Ans) : (q : Static.Call G) → Prog (Static.Api G) ((Static.Api G).R q)
  | .ro q => .pure (H q)
  | q => ask (S := Static.Api G) q

/-- The advantage and the distinguisher are the means of those for a fixed hash, the forger under a fixed hash is that of
`RealReductions.lean`, and `n` calls in all are within the budgets `n`. -/
def OraclesAverage : Prop := ∀ (D : Scenario) M strong (A : OracleAdversary D.C),
  let D' H : Scenario := { D with H }
  let A' H : Adversary D.C := fun start => fixing H (A start)
  Averages D.H (fun H => (D' H).advantage strong (A' H)) (D.oracleAdvantage strong A) ∧
  (∀ g : (n : Nat) → Prog Sig.empty (BitVec n), Averages D.H (fun H => (((D' H).distinguisher M strong (A' H)).lift (S := Streams) g).prob)
    ((D.oracleDistinguisher M strong A).lift (S := Streams) g).prob) ∧
  (∀ H, (∀ q, isRandom q.tag = false → H q = D.H q) → ∀ pk shares,
    (D.oracleForger M A pk shares).lift (S := D.Ideal) (answering (G := trio D.C) H) = (D' H).forger M (A' H) pk shares) ∧
  ∀ n, D.owed n ≤ n ∧ ((∀ start, (A start).AtMost (fun _ => true) n) → A.Bounded (fun _ => n) n n)

/-- As `Sanity.thief`. -/
def oracleThief (C : Ctx) : OracleAdversary C := fun dealt => do
  let v ← calling (Sanity.runJob C (.presign ⟨none, 1, false, false, false⟩ []) [] (Sanity.sweep ++ Sanity.sweep))
  let k : C.K := Checks.total [0, 1] fun i => (trio C).weight [0, 1] i * ⟨slice (Sanity.openedTo v i) 0 _⟩
  pure ([], ((← hashing (C.sign' k.val (dealt.elim ⟨0, 0⟩ (·.1)) [] 0)).map Signature.toBits).toList)

/-- As `Sanity.LeakyProtocolLoses`: the game with oracles can be won, within the budget and almost always. -/
def OracleGameWinnable : Prop := ∀ D : Scenario, D.Standard → D.C.TablesOK → D.corrupt = none → D.dealt = true → 1 ≤ D.qp →
  D.helper = none → (∀ job pk, D.protocol job pk = Sanity.leaky) → (oracleThief D.C).Bounded (fun _ => 2 ^ 32) 0 0 ∧ ∀ strong,
  D.oracleAdvantage strong (oracleThief D.C) = probMixed D.H (D.C.keyGen.bind fun key => do pure (← D.C.sign' key.1 key.2 [] 0).isSome) ∧
  1 - (1 / 2) ^ 4096 ≤ D.oracleAdvantage strong (oracleThief D.C)

/-- The budget counts the calls of `Adversary.Bounded` and the queries to the four oracles, and nothing else. -/
def OracleBudgets : Prop := ∀ (C : Ctx) qh qr qs,
  (∀ A : Adversary C, OracleAdversary.Bounded (fun start => calling (A start)) qh qr qs ↔ A.Bounded qr qs) ∧
  ∀ p, OracleAdversary.Bounded (C := C) (fun _ => hashing p) qh qr qs ↔ ∀ t, isRandom t → p.AtMost (fun x : Query => x.tag = t) (qh t)

/-- With that protocol some adversary almost always wins, while the four computational terms of the bound are 0. So the bound is false
without its hypothesis on the menu. -/
def OracleLeakBeatsBound : Prop := ∀ D : Scenario, D.Standard → ∃ A : OracleAdversary D.C, A.Bounded (fun _ => 2 ^ 32) 0 0 ∧ ∀ strong,
  (∀ det (N : Nat) [NeZero N] η, 0 ≤ η → D.PrpAtMost (Sanity.mute D.C) strong A N 0 ∧
    D.ordinaryBound (Sanity.mute D.C) strong det A N η 0 = (1 + η) * (1 / 2 ^ 63)) ∧
  (D.C.TablesOK → D.corrupt = none → D.dealt = true → 1 ≤ D.qp → D.helper = none → (∀ job pk, D.protocol job pk = Sanity.leaky) →
    1 - (1 / 2) ^ 4096 ≤ D.oracleAdvantage strong A)

/-! ## The hypotheses can be met -/

/-- Those of `FromOrdinaryNumbers` on the adversary hold together, at the full size and with `ε = 0`. -/
def NumbersHypotheses : Prop := ∀ (D : Scenario) M, D.qp ≤ 2 ^ 31 → D.owed (2 ^ 31) + D.qp ≤ 2 ^ 32 ∧
  ∃ A : OracleAdversary D.C, A.Bounded (fun _ => 2 ^ 80) (2 ^ 64) (2 ^ 31) ∧ ∀ strong, D.PrpAtMost M strong A (2 ^ 32) 0

/-- No masks, or all masks with `n` pairs of layers. -/
def Tuning.of (depth : Nat) : Option Nat → Tuning
  | none => ⟨fun _ => .replicate depth .direct, false, byRound, Three.plainSettings⟩
  | some n => ⟨fun _ => [.masked (.replicate n true ++ .replicate (depth - 2 * n) false)], true, byRound, Three.plainSettings⟩

/-- For each 128-bit set these tunings meet the hypotheses of `OurListingsQualify`. So with SHAKE128 for `H₅` they make valid menus, and
with suitable tables all hypotheses of `FromOrdinary` on the deployment hold. -/
def TuningsExist : Prop := ∀ s : ParamSet, s.params.lam = 128 →
  let depth (job : Job) := if job = .keyGen then 10 else forestDepth s
  (∀ (job : Job) pairs, let t := Tuning.of (depth job) pairs
    pairs.all (2 * · ≤ depth job) → t.sched.Sound ∧ (∀ before, (t.settings.plan before).Valid (unchecked before)) ∧
      (∀ before m, (t.settings.manner before).Keeps m) ∧ ∀ ivpre, ((t.plan ivpre).map Stretch.depth).sum = depth job) ∧
  ∀ sk, ∃ T, (faest s T sk).TablesOK ∧ (faest s T sk).WtreeInjective ∧ IsShake (shakeHash (faest s T sk).P.M) ∧
    ∀ (D : Scenario) (e : D.C = faest s T sk), IsShake D.H → D.Standard ∧
      ∀ pairs : Job → Option Nat, (∀ job, (pairs job).all (2 * · ≤ depth job)) → ∃ length,
        D.ValidMenu ⟨fun job pk _ => let t := Tuning.of (depth job) (pairs job); ⟨ourListing D e t job pk, t.settings⟩, length⟩

end Faest.Rep3.E2E
