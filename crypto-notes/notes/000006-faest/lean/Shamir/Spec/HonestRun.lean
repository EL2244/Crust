import Shamir.Spec.RealSanity
/-!
# An honest run of the game of RealGame.lean signs

An honest network and coordinator, using only the adversary's interface, obtain the single signer's signature, unless the protocol stops,
key generation gives up or no counter works. Any valid signature on another message then wins. This follows Rep3/Spec/RealSanity.lean.
Nobody is corrupt, and the compact form (O3) is not covered. The proofs are in Shamir/EndToEnd/HonestRun.lean and HonestComplete.lean.
-/
namespace Faest.Shamir.E2E.Honest
open Rep3 (Program Output Status withHash)
open Rep3.E2E (slice readPub)
open Rep3.E2E.Sanity (valueAt)
open Prog hiding pure bind
open List (range finRange)
open Checks (padsOf)
variable {n : Nat} {G : Group}

/-- The channels on which a message is delivered, in order. -/
abbrev Schedule (n : Nat) := List (Fin n × Fin n)

def honestStatus (π : Protocol n) (ids : List (StreamId n)) (ident : Bits) (schedule : Schedule n) (expand : StreamId n → Seed → Rep3.Stream)
    (fresh : Fin n → StreamId n → Seed) (input : Fin n → Input) : Fin n → Status Output :=
  (viewAfter (fun _ => false) (fun i => π.start ids expand (fresh i) i)
    ((finRange n).map (fun i => .join i ident (input i)) ++ schedule.map fun c => .deliver c.1 c.2)).status

/-- Honest members all get the program's output, unless they all stop (as step V1 may). -/
def Completes (Φ : Frame n) (π : Protocol n) (P : Program) (ident : Bits) (schedule : Schedule n) : Prop := ∀ expand fresh input,
  let status := honestStatus π Φ.ids ident schedule expand fresh input
  (∀ i, status i = .stopped) ∨ ∃ coins, ∀ i, status i = .output (Φ.roles.only (· = i) (P.run (Φ.roles.inputs P input) coins))

/-- Entry c of ŝ_i followed by k̂_i. The masked shares are at the end of the opened bits. -/
def masked (s : Session G) (opened : Bits) (i : G.Party) (c : Nat) : G.K :=
  let who := s.batch.receivers
  let each := s.batch.width * who.length * G.C.P.lam
  if i ∈ who then ⟨slice opened (opened.length - each * s.batch.size + each * s.index + G.C.P.lam * (s.batch.width * who.idxOf i + c)) _⟩
  else 0

structure Plan (G : Group) where
  ident : Bits
  schedule : Job G → PK G.C.P → Schedule G.n
  session : Session G
  /-- the quorum of Round 1, and the signers that answer Round 2 -/
  Q : G.Quorum
  R : List G.Party
  msg : Bits

variable (D : Scenario) (p : Plan D.G)

/-- All join, and the messages are delivered. As nobody is corrupt, the last call only looks. -/
def runJob (job : Job D.G) (ident : Bits) (schedule : Schedule D.G.n) : Prog (Api D.G) (View D.G.n Bits) := do
  let _ ← mapList (β := Option (View D.G.n Bits)) (fun i => ask (S := Api D.G) (.join job i ident)) (finRange _)
  let _ ← mapList (β := View D.G.n Bits) (fun c : Fin _ × Fin _ => ask (S := Api D.G) (.deliver job c.1 c.2)) schedule
  ask (S := Api D.G) (.send job D.someone D.someone [])

def hasStopped (v : View D.G.n Bits) : Bool := match v.status D.someone with | .stopped => true | _ => false
def openedIn (v : View D.G.n Bits) : Bits := (outputs v D.someone).getD []

/-- The two rounds of fig:protocol. -/
def online (pk : PK D.C.P) (opened : Bits) : Prog (Api D.G) (Option (Signature D.C.P)) :=
  (readPub D.C D.H pk p.session.batch.size opened p.session.index).elim (pure none) fun pub => do
  let S := p.session.batch.signers
  let Q := D.G.members p.Q
  let mu := withHash D.H (D.C.digest pk p.msg)
  let ys ← mapList (β := Option (List D.C.K)) (fun i => ask (S := Api D.G) (.round1 p.session i p.Q p.msg fun _ => 0)) Q
  let tk (c : Nat) : D.C.K := Checks.total (Q.zip ys) fun (i, y) =>
    (y.getD []).getD c 0 + D.G.weight Q i * valueAt D.C mu (masked p.session opened i) c
  let a : Vector D.C.K 7 := Vector.ofFn fun c => tk c
  let rs ← mapList (β := D.G.Reply) (fun i => ask (S := Api D.G) (.round2 p.session i p.msg a (tk (7 + S.idxOf i)))) p.R
  pure ((withHash D.H (D.C.challenge pub.ch2 a mu)).map fun (ch3, ctr) =>
    D.C.assemble pub a mu ch3 ctr ((D.C.revealed (ch3.setWidth _)).zipIdx.map fun (α, k) => GF.val <|
      Checks.total (p.R.zip rs) fun (i, r) =>
        D.G.weight p.R i * (masked p.session opened i (7 + 3 * S.length + (α - 1)) + (padsOf r).getD k 0)))

abbrev Outcome (C : Ctx) := Option (PK C.P × Option (Signature C.P))

def presignAndSign (pk : PK D.C.P) : Prog (Api D.G) (Outcome D.C) := do
  let v ← runJob D p.session.job p.ident (p.schedule p.session.job pk)
  if hasStopped D v then pure none else pure (some (pk, ← online D p pk (openedIn D v)))

/-- It gives up only if the MPC protocol stops or key generation rejects all its candidates. -/
def honestRun : Dealt D.G → Prog (Api D.G) (Outcome D.C)
  | some (pk, _) => presignAndSign D p pk
  | none => do
    let v ← runJob D .keyGen p.ident (p.schedule .keyGen ⟨0, 0⟩)
    if hasStopped D v ∨ openedIn D v = List.replicate (D.retries + 1) true then pure none
    else presignAndSign D p ((readKey D.someone ⟨openedIn D v, fun _ => []⟩).elim ⟨0, 0⟩ (·.1))

/-- As Scenario.advantage, up to the test wins. -/
def play {α : Type} (A : Dealt D.G → Prog (Api D.G) α) : Prog Sig.empty (Option (Owner D.G) × α × Memory D.G) := do
  let owner ← D.drawOwner
  let r ← (((A (D.told owner)).simulate (D.parties owner) {}).simulate (keys D.G) []).simulate (realBoxes D) fun _ => {}
  pure (owner, r.1.1)

def PlayIsTheGame : Prop := ∀ (D : Scenario) strong A,
  D.advantage strong A = ((play D A).bind fun r => .pure (D.wins r.1 strong r.2.1 r.2.2)).prob

structure Plan.Valid {D : Scenario} (p : Plan D.G) : Prop where
  proper : p.session.batch.proper = true
  index : p.session.index < p.session.batch.size
  budget : p.session.batch.size ≤ D.qp
  table : p.session.batch.compact = false
  quorum : D.G.isQuorum p.session.sid p.Q = true
  round2 : p.R.Nodup ∧ D.G.t ≤ p.R.length ∧ ∀ i ∈ p.R, i ∈ p.session.batch.signers

/-- With a dealt or a generated key, any signers, quorums and batch: unless the honest run gives up, its result is Finish of a presignature
under a valid key, and verifies. The message has then been signed once, and any other one not at all. -/
def HonestRunSigns : Prop := ∀ (D : Scenario) (p : Plan D.G), D.Standard → D.C.TablesOK → D.corrupt = [] → p.Valid →
  (∀ job pk, job = .keyGen ∨ job = p.session.job →
    Completes (D.frame job) (D.protocol job pk) (D.program job pk) p.ident (p.schedule job pk)) →
  (play D (honestRun D p)).Always fun (owner, outcome, s) => ∀ pk σ, outcome = some (pk, σ) →
    (∃ k r ivpre, D.C.validKey pk k = true ∧
      σ = withHash D.H do D.C.finish (← D.C.preSign k pk r ivpre) (← D.C.digest pk p.msg)) ∧
    (∀ x, σ = some x → withHash D.H (D.C.verifyBits' pk p.msg x.toBits) = true) ∧
    D.timesSigned s p.msg = 1 ∧
    ∀ strong msg x, msg ≠ p.msg → withHash D.H (D.C.verifyBits' pk msg x) = true → D.wins owner strong (msg, [x]) s = true

/-- The deployments of Unforgeable meet the hypothesis of HonestRunSigns, for the batches that the menu allows. -/
def DeploymentsComplete : Prop := ∀ (D : Scenario) L, D.ValidMenu L → ∀ ident, ∃ schedule : Job D.G → PK D.C.P → Schedule D.G.n,
  ∀ job pk, job.Proper → L.allows job →
    Completes ((D.running L).frame job) ((D.running L).protocol job pk) ((D.running L).program job pk) ident (schedule job pk)

end Faest.Shamir.E2E.Honest
