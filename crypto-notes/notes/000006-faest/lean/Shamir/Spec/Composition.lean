import Shamir.Spec.RealReductions
import Shamir.Spec.Statement
import Potluck.Spec.StaticStatement
/-!
# Corollary cor:e2e-shamir, for classical adversaries and static corruptions

t of n ≥ 2t - 1 members sign, fewer than t are corrupt, and all n run every instance. The proofs are in Shamir/EndToEnd/Main.lean.

**Differences from the paper.** Those in the headers of Statement.lean and Rep3/Spec/Composition.lean. The committee is the whole
group, and every member holds a key share. Members stop after the set-up if a batch exceeds Menu.limit, as its inputs must fit one
certification. Committees of three members run this protocol too. The counter encoding and the hash are any functions. Composes has
content only for simulators whose pairs do not come from a known collision, and Unforgeable names such simulators.
-/
namespace Faest.Shamir.E2E
open Rep3.E2E (advCtr)

/-- One of the four parameter sets with λ = 128, with any tables, and fewer than t corruptions, which the MPC tolerates. -/
def Scenario.Standard (D : Scenario) : Prop :=
  (∃ s T skWithX, D.G.C = faest s T skWithX ∧ s.params.lam = 128) ∧ D.G.records = false ∧ D.G.n < 2 ^ 128 ∧
    D.corrupt.length < D.G.t ∧ D.G.t ≤ D.d + 1 ∧ 2 * D.d < D.G.n ∧ D.ids.Nodup

/-- Honest members join no other instances. -/
def Job.Proper {G : Group} : Job G → Prop | .keyGen => True | .presign b _ => b.proper = true

def Scenario.Realised (D : Scenario) (M : Simulation D.G) (ε : Rat) : Prop :=
  ∀ job pk, job.Proper → (D.frame job).Realises (D.protocol job pk) (D.program job pk) (M job pk) ε

def Scenario.bound (D : Scenario) (M : Simulation D.G) (strong : Bool) (A : Adversary D.G) (qr : Nat) (η : Rat) : Rat :=
  advCtr D.counter η (D.distinguisher strong A) + (1 + η) *
    (probWith D.H (D.C.preGame strong (Static.reduction D.setup (D.forger M A)))
      + probWith D.H (D.C.collisionGame (Static.collisionFinder D.setup (D.forger M A)))
      + Static.advPrf (G := D.G) D.H D.prf (Static.experiment D.setup strong (D.forger M A))
      + D.advHash M strong A + ((203 * (D.qp + 1) + qr : Nat) : Rat) / 2 ^ 128)

def Composes : Prop := ∀ (D : Scenario) M, D.Standard → D.Realised M (200 / 2 ^ 128) →
  ∀ (A : Adversary D.G) qr qs, A.Bounded qr qs → ∀ strong η, 0 ≤ η → D.advantage strong A ≤ D.bound M strong A qr η

/-- D' reads the hidden streams of at most q_p + 1 instances. B asks for at most q_p presignatures, and for signatures only on
behalf of the owner. -/
def Resources : Prop := ∀ (D : Scenario) M, D.Standard → ∀ (A : Adversary D.G) qr qs, A.Bounded qr qs →
  (∀ strong, (D.distinguisher strong A).AtMost (fun _ => true) ((D.qp + 1) * D.ids.countP (hidden D.corrupted))) ∧
  ∀ pk, let B := Static.reduction D.setup (D.forger M A) pk
    B.AtMost Ctx.PreQ.isSign (if D.dealt then qs else 0) ∧ B.AtMost Ctx.PreQ.isPre D.qp

/-- The sharing, the source of double sharings, the largest batch, and what each extended identifier names. -/
structure Menu (G : Group) where
  scheme : Scheme G.n
  seeded : Bool
  limit : Nat
  choice : Job G → PK G.C.P → Bits → Choice G.n

def Menu.allows {G : Group} (L : Menu G) : Job G → Bool | .keyGen => true | .presign b _ => b.size ≤ L.limit

/-- The simulator for members that stop after the set-up. -/
def refusing {n : Nat} (ids : List (StreamId n)) (E : Setting n) (_ : Streams n) : Simulator n where
  supply _ := none
  view h _ := let v := play E ids (fun _ => .stop) h; ⟨v.messages, fun i => match v.status i with | .stopped => .stopped | _ => .waiting⟩
  pair _ _ := ([], [])

namespace Scenario
variable (D : Scenario) (L : Menu D.G)

def committee (job : Job D.G) : Committee D.G.n := ⟨L.scheme, L.seeded, D.roles job, D.hash⟩

/-- D, with the protocol of Party.lean in the place of the box. Members stop if a batch is larger than the limit. -/
abbrev running : Scenario := { D with
  d := L.scheme.d
  ids := (D.committee L .keyGen).ids
  protocol := fun job pk =>
    if L.allows job then Shamir.protocol (D.committee L job) (D.program job pk).inputs (L.choice job pk) else fun _ _ _ _ => .stop }

def ValidMenu : Prop := L.scheme.Laws ∧
  ∀ job pk ident, job.Proper → L.allows job → (L.choice job pk ident).Valid (D.committee L job) (D.program job pk) (D.length job)

def simulation : Simulation D.G := fun job pk =>
  if L.allows job then simulator (D.committee L job) (D.program job pk).inputs (L.choice job pk) else refusing (D.committee L job).ids

end Scenario

def Unforgeable : Prop := ∀ (D : Scenario) L, (D.running L).Standard → D.ValidMenu L →
  ∀ (A : Adversary D.G) qr qs, A.Bounded qr qs → ∀ strong η, 0 ≤ η →
    (D.running L).advantage strong A ≤ (D.running L).bound (D.simulation L) strong A qr η

end Faest.Shamir.E2E
