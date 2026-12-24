import Shamir.Spec.GamePins
import Shamir.Spec.HonestRun
import Shamir.Spec.Menus
/-!
# Deployments, requests and budgets in the games for t of n members

Each statement fails if a definition makes honest members refuse more, the adversary's budget smaller or the bound larger.
The proofs are in Shamir/EndToEnd/DeploymentPins.lean.
-/
namespace Faest.Shamir.E2E.Pins
open Rep3 (Output withHash)
open Rep3.E2E (readPub)
open Prog hiding pure bind
open List (finRange)

/-! ## Deployments -/

/-- Key generation and every batch within the limit run the protocol of Party.lean, and their simulator is that of Secure. For a larger batch
the finder gets nothing. -/
def MenusRun : Prop := ∀ (D : Scenario) (L : Menu D.G) job pk,
  let G : Committee D.G.n := ⟨L.scheme, L.seeded, D.roles job, D.hash⟩
  let inputs := (D.program job pk).inputs
  (D.running L).frame job = G.frame (D.length job) ∧
  ((∀ b nonce, job = .presign b nonce → b.size ≤ L.limit) →
    L.allows job ∧ (D.running L).protocol job pk = protocol G inputs (L.choice job pk) ∧
      D.simulation L job pk = simulator G inputs (L.choice job pk)) ∧
  (L.allows job = false → ∀ E σ h out, (D.simulation L job pk E σ).pair h out = ([], []))

/-- The menu of MenuExists allows batches of 1024 sessions. -/
def OurMenuAllows : Prop := ∀ (D : Scenario) s T sk n t f records (e : D.G = ⟨faest s T sk, n, t, f, records⟩) scheme seeded via parts,
  let L := ourMenu D e scheme seeded via parts
  L.scheme = scheme ∧ L.seeded = seeded ∧ L.allows .keyGen ∧ ∀ b nonce, b.size ≤ 1024 → L.allows (.presign b nonce)

/-- Any distinct signers, any t of them for the key, any size and any options make a batch that honest members join, and without O3 a plan
of HonestRunSigns for any session, quorum and t or more signers in Round 2. -/
def BatchesExist : Prop := ∀ (D : Scenario) (b : Batch D.G) nonce, b.signers.Nodup → b.first.toList.Nodup → (∀ i ∈ b.first.toList, i ∈ b.signers) →
  1 ≤ b.size → b.size ≤ D.qp → Job.Proper (.presign b nonce) ∧ (∀ i, (D.starting [] b nonce i).isSome) ∧
  ∀ p : Honest.Plan D.G, p.session.batch = b → b.compact = false → p.session.index < b.size →
    (∀ l ∈ [D.G.members p.Q, p.R], l.Nodup ∧ D.G.t ≤ l.length ∧ ∀ i ∈ l, i ∈ b.signers) → p.Valid

/-! ## Requests -/

/-- The adversary names the identifier, the messages of corrupt members and the order of delivery, and sees what the instance shows. -/
def MovesPassOn : Prop := ∀ (D : Scenario) owner (s : Memory D.G) job,
  let pass (m : Move D.G) (s : Memory D.G) {α} (f : View D.G.n Bits → α) : Prog (Needs D.G) (α × Memory D.G) :=
    .query (.box m) fun v => .pure (f (shown v), { s with output := update s.output m.job (outputs v) })
  (∀ v : View D.G.n Output, (shown v).messages = v.messages ∧ ∀ i, outputs (shown v) i = (outputs v i).map (·.opened) ∧
    (((shown v).status i matches .stopped) = (v.status i matches .stopped))) ∧
  (∀ c j m, D.parties owner (.send job c j m) s = pass { job, action := .send c j m } s id) ∧
  (∀ i j, D.parties owner (.deliver job i j) s = pass { job, action := .deliver i j } s id) ∧
  (∀ i ident, i ∉ D.corrupt → D.parties none (.join .keyGen i ident) s = pass { job := .keyGen, action := .join i ident fun _ => [] } s some) ∧
  ∀ b nonce i ident pk share started, D.holding owner s i = some (pk, share) → D.starting s.started b nonce i = some started →
    D.parties owner (.join (.presign b nonce) i ident) s =
      (mapList (fun j => D.expand pk ⟨b, nonce, j⟩ i) (if i ∈ b.signers then List.range b.size else [])).bind fun sessions =>
        pass ⟨.presign b nonce, .join i ident (signerInput b i share sessions), pk⟩ { s with started } some

/-- An instance is the network of Worlds.lean, with streams in counter mode, and shows all messages to the corrupt members. -/
def InstancesAreReal : Prop := ∀ (D : Scenario) m nets, (realBoxes D m nets).Always fun r => ∃ fresh,
  let N := (nets m.job).act (· ∈ D.corrupt) (fun i => (D.protocol m.job m.pk).start D.ids (fun _ => ctrStream D.counter) fresh i) m.action
  r = (N.view (· ∈ D.corrupt), fun job => if job = m.job then N else nets job)

/-- With any options, a signer whose batch has finished answers Round 1 for any quorum, with one vote, and Round 2 for a correct MAC. -/
def SignersAnswer : Prop := ∀ (D : Scenario) owner (s : Memory D.G) (ses : Session D.G) i pk share r pub msg,
  i ∈ ses.batch.signers → ses.index < ses.batch.size → D.holding owner s i = some (pk, share) → s.output ses.job i = some r →
  readPub D.C D.H pk ses.batch.size r.opened ses.index = some pub →
  let mu := withHash D.H (D.C.digest pk msg)
  (∀ Q key, i ∈ D.G.members Q → D.G.isQuorum ses.sid Q → (D.parties owner (.round1 ses i Q msg key) s).Always fun x =>
    x.1.isSome ∧ x.2 = { s with votes := ⟨⟨ses.sid, Q, mu⟩, i, msg⟩ :: s.votes }) ∧
  ∀ a m, D.parties owner (.round2 ses i msg a m) s = (D.expand pk ses i).bind fun coins => .pure (
    if m ≠ D.G.mac coins a mu then .badMac else
    (withHash D.H (D.C.challenge pub.ch2 a mu)).elim .noCounter fun c => .pads c (ses.batch.code.release c.1 coins.pad), s)

/-! ## Budgets and bounds -/

/-- A program with at most n calls in all, hash queries in superposition included, is within the budgets n. -/
def BudgetsCount : Prop := ∀ (G : Group) n,
  (∀ A : QuantumAdversary G, (∀ start, (A.run start).AtMost (fun _ => true) (fun _ => true) n) → A.Bounded n n n) ∧
  ∀ A : Adaptive.QuantumAttacker G, (∀ start, (A.run start).AtMost (fun _ => true) (fun _ => true) n) → A.Bounded n n n

/-- A request costs 2^-128. -/
def RequestsArePriced : Prop := ∀ (D : Scenario) M strong A qr η,
  D.bound M strong A qr η = D.bound M strong A 0 η + (1 + η) * ((qr : Rat) / 2 ^ 128)

/-- The adaptive bounds add one term for each guess, and nothing else. -/
def GuessesAddUp : Prop := ∀ (G : Group) (f : List G.Party → Rat) (x : Rat), (∀ c ∈ Adaptive.guesses G.n G.t, f c = x) →
  Adaptive.overGuesses G f = (Adaptive.guesses G.n G.t).length * x

open Adaptive in
/-- The adaptive game ends with the test wins. -/
def AdaptivePlayIsTheGame : Prop := ∀ (D : Scenario) strong (A : Attacker D.G), advantage D strong A =
  (D.drawOwner.bind fun owner => (((A (owner.map (·.pk))).simulate (oracles D (realBox D) owner) {}).simulate (drawKeys D.G _) []).bind fun r =>
    .pure (wins D owner strong r.1.1 r.1.2)).prob

/-! ## Single use (prop:single) -/

/-- The answers of session sid (a) have one digest; or each signer answers for one digest, and the answers (b) name one quorum, or
(c) name quorums with 2|Q| ≥ |S| + t. -/
def Coordinated {G : Group} (votes : List G.Vote) (sid : G.Sid) : Prop :=
  let votes := votes.filter (·.req.sid = sid)
  (∀ v ∈ votes, ∀ w ∈ votes, v.req.mu = w.req.mu) ∨
  (∀ v ∈ votes, ∀ w ∈ votes, v.party = w.party → v.req.mu = w.req.mu) ∧ ((∀ v ∈ votes, ∀ w ∈ votes, v.req.Q = w.req.Q) ∨
    ∀ v ∈ votes, sid.signers.length + G.t ≤ 2 * (G.members v.req.Q).length)

def RulesHold {G : Group} (corrupt : List G.Party) (votes : List G.Vote) : Prop :=
  let s := G.honestPart { corrupt, votes }
  corrupt.length < G.t → (∀ sid, Coordinated s.votes sid) → G.singleUse s = true

/-- On every run of the four games, whatever the instances and the keys answer. -/
def RulesGiveSingleUse : Prop := ∀ (D : Scenario) owner,
  (∀ A : Prog (Api D.G) (Bits × List Bits), (A.simulate (D.parties owner) {}).Always fun r => RulesHold D.corrupt r.2.votes) ∧
  (∀ d (A : QProg (Api D.G) D.C.P.M d (Bits × List Bits)), (A.against (D.parties owner) {}).Always fun r => RulesHold D.corrupt r.2.votes) ∧
  let h := Adaptive.oracles D (Adaptive.realBox D) owner
  (∀ A : Prog (Adaptive.Requests D.G) (Bits × List Bits), (A.simulate h {}).Always fun r => RulesHold r.2.corrupt r.2.memory.votes) ∧
  ∀ d (A : QProg (Adaptive.Requests D.G) D.C.P.M d (Bits × List Bits)), (A.against h {}).Always fun r => RulesHold r.2.corrupt r.2.memory.votes

end Faest.Shamir.E2E.Pins
