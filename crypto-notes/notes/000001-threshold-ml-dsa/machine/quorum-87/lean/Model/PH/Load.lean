import Model.RO.RGame
/-! The entries of round 19. -/
namespace E2E.RO
open MM Fields Classical Skel
variable {K : Kem1}

/-- A living process at place i of the batch hd has sent its entry load on the hash th, and waits for the reply. -/
def Loading (U : Setup) (hd : Head) (rid th : Y) (i : Id) (P : RProc K) : Prop :=
  P.dead = false ∧ P.hd = hd ∧ P.i = i ∧ P.rid = some rid ∧ P.th = th ∧ ∃ cs, P.cs = some cs ∧ cs.length = (U.par hd).k + 7
/-- If all honest holders have sent on one hash, their entries lie on one family. -/
def RLoad (U : Setup) (s : RWorld K) : Prop := ∀ hd rid th, hd.kind = .batch →
  (∀ i ∈ (U.par hd).hon (U.par hd).S, ∃ P ∈ s.procs, Loading U hd rid th i P) →
  ∃ fam : Id → Vec, FitV (U.par hd).f ((U.par hd).hon (U.par hd).S) fam (3840, 65536) ∧ ∀ P ∈ s.procs, ∀ i, Loading U hd rid th i P → P.sent = fam i
noncomputable def runload (U : Setup) {α : Type} (_ : Env) (_ : α) (s : RWorld K) : BP K Bool := .ret (decide ¬ RLoad U s)
end E2E.RO
