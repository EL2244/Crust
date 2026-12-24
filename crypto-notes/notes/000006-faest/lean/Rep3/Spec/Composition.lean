import Rep3.Spec.RealReductions
import Potluck.Spec.StaticStatement
/-!
# Theorem `thm:e2e`, given that each instance realises the box

This is the bound for classical adversaries and a static corruption. Its hypothesis is what `Three.Secure` provides, and `EndToEnd.lean`
puts the two together.

**Differences from the paper.**
* The adversary and the simulators have the fixed hash built in, so `B` is not an oracle algorithm, and its hash evaluations are not
  counted. So this theorem is not chained with `thm:rom` or `thm:qrom`, and the figure `2^-43.1` follows only with a value assumed for
  the single signer (`Example.lean`). `FromOrdinary.lean` chains it with `thm:blackbox`.
* Key generation gives up after `retries + 1` candidates for the key, with probability `4^-(retries + 1)` (`KeyGenLaw.lean`). The paper
  has 64 candidates, and the bound holds for every number.
* Presigning opens `iv_pre` before the key check, as in `app:mpc-listing`, with one layout of the inputs and outputs. `Layouts.lean` treats others.
* The budget `q_p` is enforced by the honest signers, where the paper restricts the adversary.
* The exchange of pair keys and the owner's dealing are not shown as messages. The honest parties have these keys and shares from the start.
* The cipher is AES. The committee has one order, the Shamir points are 1, 2 and 3, and the sketch has the implementation's
  points. All signers follow one rule for sharing seeds between sessions. The corrupt party is a parameter, and not a random choice.
* The PRF has fixed output types, of which a batch uses a part (see `Static.Prf`).
* Running time is not bounded. `StreamBudget.lean` bounds the lengths of the streams of `D'`. The calls of `D` are counted only in `FromOrdinaryResources`.
-/
namespace Faest.Rep3.E2E

/-- One of the four parameter sets with `λ = 128`, with any tables. -/
def Scenario.Standard (D : Scenario) : Prop := ∃ s T skWithX, D.C = faest s T skWithX ∧ s.params.lam = 128

/-- Honest parties join no other instances. -/
def Job.Proper : Job → Prop | .keyGen => True | .presign b _ => 1 ≤ b.size

def Scenario.Realised (D : Scenario) (M : Simulation D.C) (ε : Rat) : Prop :=
  ∀ job pk, job.Proper → Realises (D.protocol job pk) (D.program job pk) (M.simulator job pk) (M.length job) ε

/-- The right-hand side of `thm:e2e`. The algorithms `B`, `C` and `D` are those of `thm:tsuf`, applied to `forger`. -/
def Scenario.bound (D : Scenario) (M : Simulation D.C) (strong : Bool) (A : Adversary D.C) (qr : Nat) (η : Rat) : Rat :=
  advCtr D.counter η (D.distinguisher M strong A) + (1 + η) *
    (probWith D.H (D.C.preGame strong (Static.reduction D.setup (D.forger M A)))
      + probWith D.H (D.C.collisionGame (Static.collisionFinder D.setup (D.forger M A)))
      + Static.advPrf (G := trio D.C) D.H D.prf (Static.experiment D.setup strong (D.forger M A))
      + ((173 * (D.qp + 1) + qr : Nat) : Rat) / 2 ^ 128)

def Composes : Prop := ∀ (D : Scenario) M, D.Standard → D.Realised M (170 / 2 ^ 128) →
  ∀ (A : Adversary D.C) qr qs, A.Bounded qr qs → ∀ strong η, 0 ≤ η → D.advantage strong A ≤ D.bound M strong A qr η

/-- `D'` reads at most `q_p + 1` streams. `B` asks for at most `q_p` presignatures, and for signatures only on behalf of the owner. -/
def Resources : Prop := ∀ (D : Scenario) M, D.Standard → ∀ (A : Adversary D.C) qr qs, A.Bounded qr qs →
  (∀ strong, (D.distinguisher M strong A).AtMost (fun _ => true) (D.qp + 1)) ∧
  ∀ pk, let B := Static.reduction D.setup (D.forger M A) pk
    B.AtMost Ctx.PreQ.isSign (if D.dealt then qs else 0) ∧ B.AtMost Ctx.PreQ.isPre D.qp

end Faest.Rep3.E2E
