import Rep3.Spec.Composition
import Potluck.Spec.Sanity
/-!
# Evidence that the game of `RealGame.lean` is not vacuous

An honest network and coordinator, using only the adversary's interface, obtain the single signer's signature, unless the protocol
stops, key generation gives up or no counter works. Any valid signature on another message then wins. With a dealt key and an MPC protocol
that leaks its inputs, an efficient adversary wins as often as the key's owner finds a counter.

Both need `TablesOK`. That stops are rare is proved only for a uniform stream, and not for this game. Nobody is corrupt in these runs,
there is no helper, and the compact form (O3) is not covered. The last section states the parts of the game for any corruption.
The proofs are in the files `Rep3/EndToEnd/Sanity*.lean`.
-/
namespace Faest.Rep3.E2E.Sanity
open Prog hiding pure bind
open List (range finRange)
open Checks (padsOf)

/-! ## An honest network -/

/-- The channels on which a message is delivered, in order. -/
abbrev Schedule := List (Party × Party)

def honestStatus (π : Protocol) (ident : Bits) (schedule : Schedule) (expand : Party → Seed → Stream) (fresh : Party → Seed × Seed)
    (input : Party → Bits) : Party → Status Result :=
  ((netAfter none (fun i => π.start expand (fresh i) i)
    ((finRange 3).map (fun i => .join i ident (input i)) ++ schedule.map fun c => .deliver c.1 c.2)).view none).status

/-- Three honest parties all get the program's output, unless they stop (as step V1 may). -/
def Completes (π : Protocol) (P : Program) (ident : Bits) (schedule : Schedule) : Prop := ∀ expand fresh input,
  honestStatus π ident schedule expand fresh input 0 = .stopped ∨
  ∃ coins, ∀ i, honestStatus π ident schedule expand fresh input i = .output ((P.run (fun i => ofBits _ (input i)) coins).to i)

/-- All three join, and the messages are delivered. As nobody is corrupt, the last call only looks. -/
def runJob (C : Ctx) (job : Job) (ident : Bits) (schedule : Schedule) : Prog (Api C) (View Bits) := do
  let _ ← mapList (β := Option (View Bits)) (fun i => ask (S := Api C) (.join job i ident)) (finRange 3)
  let _ ← mapList (β := View Bits) (fun c : Party × Party => ask (S := Api C) (.deliver job c.1 c.2)) schedule
  ask (S := Api C) (.send job 0 [])

def hasStopped (v : View Bits) : Bool := match v.status 0 with | .stopped => true | _ => false
def openedTo (v : View Bits) (i : Party) : Bits := (outputs v i).getD []

/-! ## An honest coordinator -/

/-- Entry `c` of `ŝ_i` followed by `k̂_i`. The masked shares are at the end of the opened bits. -/
def masked (C : Ctx) (s : Session) (opened : Bits) (i : Party) (c : Nat) : C.K :=
  let who := if s.batch.normal then s.batch.signers.tail else s.batch.signers
  let w := s.batch.width C
  let each := w * who.length * C.P.lam
  if i ∈ who then ⟨slice opened (opened.length - each * s.batch.size + each * s.index + C.P.lam * (w * who.idxOf i + c)) _⟩ else 0

/-- Entry `c` of the value at `μ` of a vector with the shape of a ticket. -/
def valueAt (C : Ctx) (mu : C.Mu) (T : Nat → C.K) (c : Nat) : C.K :=
  if c < 7 then T c else T (7 + 3 * (c - 7)) + (C.mu0 mu * T (7 + 3 * (c - 7) + 1) + C.mu1 mu * T (7 + 3 * (c - 7) + 2))

structure Plan (C : Ctx) where
  ident : Bits
  schedule : Job → PK C.P → Schedule
  session : Session
  /-- the quorum of Round 1, and the signers that answer Round 2 -/
  Q : (trio C).Quorum
  R : List Party
  msg : Bits

variable (D : Scenario) (p : Plan D.C)

/-- The two rounds of `fig:protocol`. -/
def online (pk : PK D.C.P) (opened : Bits) : Prog (Api D.C) (Option (Signature D.C.P)) :=
  (readPub D.C D.H pk p.session.batch.size opened p.session.index).elim (pure none) fun pub => do
  let S := p.session.batch.signers
  let Q := (trio D.C).members p.Q
  let mu := withHash D.H (D.C.digest pk p.msg)
  let ys ← mapList (β := Option (List D.C.K)) (fun i => ask (S := Api D.C) (.round1 p.session i p.Q p.msg 0)) Q
  let tk (c : Nat) : D.C.K := Checks.total (Q.zip ys) fun (i, y) =>
    (y.getD []).getD c 0 + (trio D.C).weight Q i * valueAt D.C mu (masked D.C p.session opened i) c
  let a : Vector D.C.K 7 := Vector.ofFn fun c => tk c
  let rs ← mapList (β := (trio D.C).Reply) (fun i => ask (S := Api D.C) (.round2 p.session i p.msg a (tk (7 + S.idxOf i)))) p.R
  pure ((withHash D.H (D.C.challenge pub.ch2 a mu)).map fun (ch3, ctr) =>
    D.C.assemble pub a mu ch3 ctr ((D.C.revealed (ch3.setWidth _)).zipIdx.map fun (α, n) => GF.val <|
      Checks.total (p.R.zip rs) fun (i, r) =>
        (trio D.C).weight p.R i * (masked D.C p.session opened i (7 + 3 * S.length + (α - 1)) + (padsOf r).getD n 0)))

abbrev Outcome (C : Ctx) := Option (PK C.P × Option (Signature C.P))

def presignAndSign (pk : PK D.C.P) : Prog (Api D.C) (Outcome D.C) := do
  let v ← runJob D.C p.session.job p.ident (p.schedule p.session.job pk)
  if hasStopped v then pure none else pure (some (pk, ← online D p pk (openedTo v 0)))

/-- It gives up only if the MPC protocol stops or key generation rejects all its candidates. -/
def honestRun : Dealt D.C → Prog (Api D.C) (Outcome D.C)
  | some (pk, _) => presignAndSign D p pk
  | none => do
    let v ← runJob D.C .keyGen p.ident (p.schedule .keyGen ⟨0, 0⟩)
    if hasStopped v ∨ openedTo v 0 = List.replicate (D.retries + 1) true then pure none
    else presignAndSign D p ((readKey D.C (openedTo v 0, [])).elim ⟨0, 0⟩ (·.1))

/-- As `Scenario.advantage`, up to the test `wins`. -/
def play {α : Type} (A : Dealt D.C → Prog (Api D.C) α) : Prog Sig.empty (Option (Owner D.C) × α × Memory D.C) := do
  let owner ← D.drawOwner
  let r ← (((A (D.told owner)).simulate (D.parties owner) {}).simulate (keys D.C) []).simulate (realBoxes D) fun _ => {}
  pure (owner, r.1.1)

def PlayIsTheGame : Prop := ∀ (D : Scenario) strong A,
  D.advantage strong A = ((play D A).bind fun r => .pure (D.wins r.1 strong r.2.1 r.2.2)).prob

structure Plan.Valid {D : Scenario} (p : Plan D.C) : Prop where
  index : p.session.index < p.session.batch.size
  helper : D.helper = none
  budget : p.session.batch.size ≤ D.qp
  table : p.session.batch.compact = false
  quorum : (trio D.C).isQuorum (p.session.sid D.C) p.Q = true
  round2 : p.R.Nodup ∧ 2 ≤ p.R.length ∧ ∀ i ∈ p.R, i ∈ p.session.batch.signers

/-- With a dealt or a generated key, two or three signers, any batch and any of O1 and O2: unless the honest run gives up, its result is
`Finish` of a presignature under a valid key, and verifies. The message has then been signed once, and any other one not at all. -/
def HonestRunSigns : Prop := ∀ (D : Scenario) (p : Plan D.C), D.Standard → D.C.TablesOK → D.corrupt = none → p.Valid →
  (∀ job pk, job.Proper → Completes (D.protocol job pk) (D.program job pk) p.ident (p.schedule job pk)) →
  (play D (honestRun D p)).Always fun (owner, outcome, s) => ∀ pk σ, outcome = some (pk, σ) →
    (∃ k r ivpre, D.C.validKey pk k = true ∧
      σ = withHash D.H do D.C.finish (← D.C.preSign k pk r ivpre) (← D.C.digest pk p.msg)) ∧
    (∀ x, σ = some x → withHash D.H (D.C.verifyBits' pk p.msg x.toBits) = true) ∧
    D.timesSigned s p.msg = 1 ∧
    ∀ strong msg x, msg ≠ p.msg → withHash D.H (D.C.verifyBits' pk msg x) = true → D.wins owner strong (msg, [x]) s = true

/-! ## The game can be won -/

/-- After the set-up, each party announces its input. -/
def leaky : Protocol := fun _ _ input _ _ => .done (input, [])

def sweep : Schedule := [(0, 1), (0, 2), (1, 0), (1, 2), (2, 0), (2, 1)]

/-- Start one session, interpolate the key from two inputs, and sign the empty message. -/
def thief : Adversary D.C := fun dealt => do
  let v ← runJob D.C (.presign ⟨none, 1, false, false, false⟩ []) [] (sweep ++ sweep)
  let k : D.C.K := Checks.total [0, 1] fun i => (trio D.C).weight [0, 1] i * ⟨slice (openedTo v i) 0 _⟩
  pure ([], ((withHash D.H (D.C.sign' k.val (dealt.elim ⟨0, 0⟩ (·.1)) [] 0)).map Signature.toBits).toList)

/-- With that protocol it wins as often as the owner of the key finds a counter. -/
def LeakyProtocolLoses : Prop := ∀ D : Scenario, D.Standard → D.C.TablesOK → D.corrupt = none → D.dealt = true → 1 ≤ D.qp →
  D.helper = none → (∀ job pk, D.protocol job pk = leaky) → (thief D).Bounded 0 0 ∧ ∀ strong,
  D.advantage strong (thief D) = (D.C.keyGen.bind fun key => .pure (withHash D.H (D.C.sign' key.1 key.2 [] 0)).isSome).prob

/-! ## The bound is not trivial -/

/-- Simulators that let nobody finish. -/
def mute (C : Ctx) : Simulation C := ⟨fun _ => 0, fun _ _ _ _ => ⟨fun _ => none, fun _ _ => ⟨fun _ _ => [], fun _ => .stopped⟩⟩⟩

/-- As `thief`, but it gives up unless both parties announce something. -/
def careful : Adversary D.C := fun dealt => do
  let v ← runJob D.C (.presign ⟨none, 1, false, false, false⟩ []) [] (sweep ++ sweep)
  let k : D.C.K := Checks.total [0, 1] fun i => (trio D.C).weight [0, 1] i * ⟨slice (openedTo v i) 0 _⟩
  pure ([], if (outputs v 0).isSome && (outputs v 1).isSome then
    ((withHash D.H (D.C.sign' k.val (dealt.elim ⟨0, 0⟩ (·.1)) [] 0)).map Signature.toBits).toList else [])

/-- It wins as often as `thief`, while the four computational terms of the bound are 0. So `Composes` needs its hypothesis. -/
def LeakBeatsBound : Prop := ∀ D : Scenario, D.Standard → (careful D).Bounded 0 0 ∧ ∀ strong,
  (∀ η, 0 ≤ η → D.bound (mute D.C) strong (careful D) 0 η = (1 + η) * (((173 * (D.qp + 1) : Nat) : Rat) / 2 ^ 128)) ∧
  (D.C.TablesOK → D.corrupt = none → D.dealt = true → 1 ≤ D.qp → D.helper = none → (∀ job pk, D.protocol job pk = leaky) →
    D.advantage strong (careful D) = D.advantage strong (thief D))

/-! ## The parts of the game -/

/-- The votes and signatures as a state of the games with an ideal box. Each session with a vote is listed once, and `pre` is not read. -/
def ledger (s : Memory D.C) (pre : D.C.Presig × Vector (Group.Coins (trio D.C)) 3) : (trio D.C).State :=
  { corrupt := D.corrupt.toList, votes := s.votes, signed := s.signed, sessions := (s.votes.map (·.req.sid)).eraseDups.map (·, pre) }

/-- `Group.wins` under the `pk` of some honest party. -/
def groupWins (owner : Option (Owner D.C)) (s : Memory D.C) (use strong : Bool) (t : (trio D.C).State) (out : Bits × List Bits) : Bool :=
  (finRange 3).any fun i => (D.holding owner s i).any fun h =>
    (trio D.C).wins use strong t out.1 out.2 (out.2.map fun σ => withHash D.H (D.C.verifyBits' h.1 out.1 σ))

/-- The winning condition is that of the games with an ideal box. -/
def SameWins : Prop := ∀ (D : Scenario) owner strong out s pre, let t := ledger D s pre
  D.wins owner strong out s = groupWins D owner s ((trio D.C).singleUse t) strong t out

/-- The owner answers with its signature, and the corrupt party is given its dealt shares. -/
def OwnerAnswers : Prop := ∀ (D : Scenario) (o : Owner D.C),
  (∀ s msg rho, let σ := withHash D.H (D.C.sign' o.k o.pk msg rho)
    D.parties (some o) (.sign msg rho) s = .pure (σ, { s with signed := (msg, σ) :: s.signed })) ∧
  ∀ c, D.corrupt = some c → D.told (some o) = some (o.pk, some (o.share c))

/-- A corruption changes nothing in what the other two parties do, but that the adversary names the keys they share with the corrupt one. -/
def CorruptionIsLocal : Prop := ∀ (D : Scenario) c owner s key (q : Call D.C),
  (match q with | .join _ i _ | .round2 _ i .. => i ≠ c | .round1 _ i _ _ k => i ≠ c ∧ k = key | _ => True) →
  Scenario.parties { D with corrupt := some c } owner q s =
    (Scenario.parties { D with corrupt := none } owner q s).lift (S := Needs D.C) fun
      | .key name => if c ∈ name.2 then pure key else ask (S := Needs D.C) (.key name)
      | .box m => ask (S := Needs D.C) (.box m)

/-- Block `j` of a stream is the encryption of `s ⊕ counter j`. -/
def CtrIsCounterMode : Prop := ∀ counter (key s : BitVec 128) (j : Nat),
  bvOfFn 128 (fun n => ctrStream counter (s ++ key) (128 * j + n)) = aes 128 key (s ^^^ counter j)

end Faest.Rep3.E2E.Sanity
