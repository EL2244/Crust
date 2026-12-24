import Shamir.Spec.AdaptiveQuantum
import Shamir.Spec.RealSanity
import Potluck.Spec.Deployment
/-!
# The parts of the games for t of n members

These follow the last sections of Rep3/Spec/RealSanity.lean and Rep3/Spec/AdaptiveSanity.lean. The proofs are in Shamir/EndToEnd/Pins*.lean.
-/
namespace Faest.Shamir.E2E.Pins
open Rep3 (Output withHash)
open Prog hiding pure bind
open List (finRange)
variable (D : Scenario) {G : Group}

/-! ## Winning -/

/-- The votes and signatures as a state of the games with an ideal box. Each session with a vote is listed once, and pre is not read. -/
def ledger (s : Memory D.G) (pre : D.C.Presig × Vector (Group.Coins D.G) D.G.n) : D.G.State :=
  { corrupt := D.corrupt, votes := s.votes, signed := s.signed, sessions := (s.votes.map (·.req.sid)).eraseDups.map (·, pre) }

/-- Group.wins under the pk of some honest member. -/
def groupWins (owner : Option (Owner D.G)) (s : Memory D.G) (strong : Bool) (t : D.G.State) (out : Bits × List Bits) : Bool :=
  (finRange D.G.n).any fun i => (D.holding owner s i).any fun h =>
    D.G.wins (D.G.singleUse t) strong t out.1 out.2 (out.2.map fun σ => withHash D.H (D.C.verifyBits' h.1 out.1 σ))

/-- The winning condition is that of the games with an ideal box. -/
def SameWins : Prop := ∀ (D : Scenario) owner strong out s pre, D.wins owner strong out s = groupWins D owner s strong (ledger D s pre) out

/-- With adaptive corruptions too, on the votes of the members that stayed honest. -/
def SameAdaptiveWins : Prop := ∀ (D : Scenario) owner strong out (s : Adaptive.Game D.G) pre,
  let D' := D.corrupting s.corrupt
  Adaptive.wins D owner strong out s = groupWins D' owner s.memory strong (D.G.honestPart (ledger D' s.memory pre)) out

/-- After one signature by the owner, two valid signatures on its message win the strong game only, and one wins neither. -/
def StrongAndWeak : Prop := ∀ (D : Scenario) (o : Owner D.G) i msg σ x y strong, i ∉ D.corrupt → x ≠ y →
  withHash D.H (D.C.verifyBits' o.pk msg x) = true → withHash D.H (D.C.verifyBits' o.pk msg y) = true →
  let s : Memory D.G := { signed := [(msg, σ)] }
  D.wins (some o) strong (msg, [x, y]) s = strong ∧ D.wins (some o) strong (msg, [x]) s = false

/-- A request counts once all honest members of its quorum have answered, and not before. -/
def QuorumsCount : Prop := ∀ (D : Scenario) (r : D.G.Request) msg (voters : List D.G.Party), voters ≠ [] →
  D.timesSigned { votes := voters.map (⟨r, ·, msg⟩) } msg = if (D.G.members r.Q).all fun i => i ∈ D.corrupt ∨ i ∈ voters then 1 else 0

/-! ## Budgets -/

def once {S : Sig} (q : S.Q) : Prog S (Bits × List Bits) := .query q fun _ => .pure ([], [])

/-- The requests and the signatures that a call costs. -/
def price : Call G → Nat × Nat
  | .join .. | .send .. | .deliver .. => (0, 0)
  | .round1 .. | .round2 .. => (1, 0)
  | .sign .. => (0, 1)

/-- Each call is charged to its budget, in all four games, and corruptions and keys are free. -/
def CallsArePriced : Prop := ∀ (G : Group) qh qr qs,
  (∀ q : Call G, let fits := (price q).1 ≤ qr ∧ (price q).2 ≤ qs
    (Adversary.Bounded (fun _ => once (S := Api G) q) qr qs ↔ fits) ∧
    (QuantumAdversary.Bounded ⟨1, fun _ => .ofProg (once (S := Api G) q)⟩ qh qr qs ↔ fits) ∧
    (Adaptive.Attacker.Bounded (fun _ => once (S := Adaptive.Requests G) (.call q)) qr qs ↔ fits) ∧
    (Adaptive.QuantumAttacker.Bounded ⟨1, fun _ => .ofProg (once (S := Adaptive.Requests G) (.call q))⟩ qh qr qs ↔ fits)) ∧
  (∀ i, Adaptive.Attacker.Bounded (fun _ => once (S := Adaptive.Requests G) (.corrupt i)) qr qs) ∧
  (∀ name, Adaptive.Attacker.Bounded (fun _ => once (S := Adaptive.Requests G) (.key name)) qr qs) ∧
  ∀ c (A : Adversary G), A.Bounded qr qs → (Adaptive.atOnce c A).Bounded qr qs

/-- A signer starts a new batch exactly if all batches together have at most q_p sessions, and joining a started one is free. -/
def SessionsAddUp : Prop := ∀ (D : Scenario) started (b : Batch D.G) nonce i, b.proper = true → i ∈ b.signers →
  let used : Nat := (started.map (·.1.size)).sum
  D.starting started b nonce i =
    if (b, nonce) ∈ started then (if used ≤ D.qp then some started else none)
    else if b.size + used ≤ D.qp then some ((b, nonce) :: started) else none

/-! ## Corruptions -/

/-- The owner answers with its signature, which counts once, and the adversary is given the dealt shares of the corrupt members only. -/
def OwnerAnswers : Prop := ∀ (D : Scenario) (o : Owner D.G),
  (∀ s msg rho, let σ := withHash D.H (D.C.sign' o.k o.pk msg rho)
    D.parties (some o) (.sign msg rho) s = .pure (σ, { s with signed := (msg, σ) :: s.signed })) ∧
  ∃ shares, D.told (some o) = some (o.pk, shares) ∧ ∀ i, shares i = if i ∈ D.corrupt then some (o.share i) else none

/-- Corruptions change nothing in what the other members do, but that the adversary names the keys they share with corrupt ones. -/
def CorruptionIsLocal : Prop := ∀ (D : Scenario) c owner s (key : D.G.Party → D.G.Seed) (q : Call D.G),
  (match q with | .join _ i _ | .round2 _ i .. => i ∉ c | .round1 _ i _ _ k => i ∉ c ∧ k = key | _ => True) →
  (D.corrupting c).parties owner q s =
    ((D.corrupting []).parties owner q s).lift (S := Needs D.G) fun
      | .key name => (name.2.find? (· ∈ c)).elim (ask (S := Needs D.G) (.key name)) fun j => pure (key j)
      | .box m => ask (S := Needs D.G) (.box m)

open Adaptive in
/-- At any time a call is answered as in the static game whose corrupt members are those corrupted by then. -/
def CallsAreStatic : Prop := ∀ (D : Scenario) owner (s : Game D.G) q ring,
  let D' := D.corrupting s.corrupt
  let nets (runs : Job D.G → Run D.G) job := net D s.corrupt job (runs job)
  (((oracles D (realBox D) owner (.call q) s).simulate (drawKeys D.G _) ring).bind fun r =>
    .pure (r.1.1, r.1.2.corrupt, r.1.2.memory, r.2, nets r.1.2.runs)) =
  (((D'.parties owner q s.memory).simulate (keys D.G) ring).simulate (realBoxes D') (nets s.runs)).bind fun r =>
    .pure (r.1.1.1, s.corrupt, r.1.1.2, r.1.2, r.2)

open Adaptive in
/-- A late corruption shows the member's shares, all that determines its process in every instance, and then each key that it holds.
Corruption number t is refused, and so is a key of honest members. -/
def LateCorruptionShows : Prop := ∀ (D : Scenario) owner (s : Game D.G) i,
  (s.corrupt.length + 1 < D.G.t → ∃ e c, oracles D (realBox D) owner (.corrupt i) s = .pure (some e, { s with corrupt := c }) ∧
    (∀ j, j ∈ c ↔ j = i ∨ j ∈ s.corrupt) ∧ e.share = owner.map (·.share i) ∧
    ∀ job, (net D [] job (s.runs job)).trace i = (net D [] job ⟨fun _ => e.joins job, fun j _ => e.received job j⟩).trace i) ∧
  (D.G.t ≤ s.corrupt.length + 1 → oracles D (realBox D) owner (.corrupt i) s = .pure (none, s)) ∧
  ∀ name, oracles D (realBox D) owner (.key name) s =
    if name.2.any (· ∈ s.corrupt) then .query (.inr name) fun key => .pure (some key, s) else .pure (none, s)

open Adaptive in
/-- As QuantumExtends. -/
def QuantumAdaptiveExtends : Prop := ∀ (D : Scenario) (A : Attacker D.G),
  let Q : QuantumAttacker D.G := ⟨1, fun start => .ofProg (A start)⟩
  (∀ qr qs, A.Bounded qr qs → Q.Bounded 0 qr qs) ∧ (∀ strong, quantumAdvantage D strong Q = advantage D strong A) ∧
  ∀ c, quantumGuessing D c Q = ⟨1, fun start => .ofProg (guessing D c A start)⟩

/-! ## The terms of the bound -/

/-- The finders return only what the simulator of an instance that honest members join returns. -/
def FindersNeedSimulators : Prop := ∀ (D : Scenario) (M : Simulation D.G),
  (∀ job pk I σ h out, job.Proper → (D.frame .keyGen).collides ((M job pk (D.setting job I) σ).pair h out) = false) →
  ∀ strong, (∀ A, D.advHash M strong A = 0) ∧ ∀ A, D.quantumAdvHash M strong A = 0

/-- If nobody is corrupt, the hash terms of Unforgeable and QuantumUnforgeable are 0, whatever the hash is. -/
def HonestMembersNeverClash : Prop := ∀ (D : Scenario) L, D.ValidMenu L → D.corrupt = [] →
  ∀ strong, (∀ A, (D.running L).advHash (D.simulation L) strong A = 0) ∧ ∀ A, (D.running L).quantumAdvHash (D.simulation L) strong A = 0

/-- On classical adversaries the quantum bound differs from the classical one only in the finder, which stops early. -/
def QuantumBoundExtends : Prop := ∀ (D : Scenario) M strong (A : Adversary D.G) qr η,
  let Q : QuantumAdversary D.G := ⟨1, fun start => .ofProg (A start)⟩
  D.quantumBound M strong Q qr η + (1 + η) * D.advHash M strong A = D.bound M strong A qr η + (1 + η) * D.quantumAdvHash M strong Q

/-- Block j of a stream is the encryption of s ⊕ counter j. -/
def CtrIsCounterMode : Prop := ∀ counter (key s : BitVec 128) (j : Nat),
  bvOfFn 128 (fun k => ctrStream counter (⟨key⟩, ⟨s⟩) (128 * j + k)) = aes 128 key (s ^^^ counter j)

/-- Simulators that let nobody finish. -/
def mute (G : Group) : Simulation G := fun _ _ _ _ => ⟨fun _ => none, fun _ _ => ⟨fun _ _ => [], fun _ => .stopped⟩, fun _ _ => ([], [])⟩

/-- As Sanity.thief, but it gives up unless every member announces something. -/
def careful : Adversary D.G := fun dealt => do
  let out ← Sanity.thief D dealt
  let v : View D.G.n Bits ← ask (S := Api D.G) (.send (.presign (Sanity.everyone D) []) D.someone D.someone [])
  pure (if (finRange D.G.n).all fun i => (outputs v i).isSome then out else ([], []))

/-- It wins as often as thief, while the five computational terms of the bound are 0. So Composes needs its hypothesis. -/
def LeakBeatsBound : Prop := ∀ D : Scenario, D.Standard → (∀ job, D.length job = 0) → (careful D).Bounded 0 0 ∧ ∀ strong,
  (∀ η, 0 ≤ η → D.bound (mute D.G) strong (careful D) 0 η = (1 + η) * (((203 * (D.qp + 1) : Nat) : Rat) / 2 ^ 128)) ∧
  (D.C.TablesOK → D.corrupt = [] → D.dealt = true → 1 ≤ D.qp → (∀ job pk, D.protocol job pk = Sanity.leaky) →
    D.advantage strong (careful D) = D.advantage strong (Sanity.thief D))

end Faest.Shamir.E2E.Pins
