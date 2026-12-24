import Refine.StatelessKeygen.Statement.Party
/-!
# What a party writes once stays, and what its replies need

The claim is on the specification alone, for all outside calls, states and bytes, over answer, finish and name_coordinator.
Restarts are in Statement/Restart, and views in Statement/View.
-/
noncomputable section
namespace Refine.StatelessKeygen
open Common Rust Classical

/-- From the state p to the state p', the head of the disk, the mark, the commits, the replies, held sets and noted end of the
final state, and kd stay. Names and final signatures are only appended, and a part gives way only to one of a higher draw. -/
structure Stays (p p' : Party) : Prop where
  head : p'.sk = p.sk ∧ p'.disk.rules = p.disk.rules ∧ p'.disk.π = p.disk.π ∧ p'.disk.me = p.disk.me ∧
    p'.disk.draw = p.disk.draw ∧ p'.disk.lost = p.disk.lost ∧ p'.disk.σ = p.disk.σ
  named : p.disk.named <+: p'.disk.named
  parts : ∀ j, ∀ x ∈ p.disk.parts j, ∃ y ∈ p'.disk.parts j, y = x ∨ x.draw < y.draw
  mark : ∀ m ∈ p.disk.mark, m ∈ p'.disk.mark
  commits : ∀ m ∈ p.disk.commits, m ∈ p'.disk.commits
  last : ∀ l ∈ p.disk.last, ∃ l' ∈ p'.disk.last, l'.replies = l.replies ∧ l.finals <+: l'.finals ∧ (l.ended → l'.ended) ∧
    ∀ W g, ∀ x ∈ l.sets W g, x ∈ l'.sets W g
  final : ∀ f ∈ p.final, ∃ f' ∈ p'.final, f'.kd = f.kd

variable (E : Setting)
/-- What a reply of a step from p to p' needs. Accept and Commit come from no banned party, a signature in Commit is on the Λ of
the mark, and a signature in Final is on the values last derived, of which only kd stays. -/
def Needs (p p' : Party) : Reply → Prop
  | .accept .. => ¬ p.Banned
  | .commit s _ => ¬ p.Banned ∧ ∀ x ∈ s, ∃ m ∈ p'.disk.mark, E.sig p.sk p.disk.me "commit" (E.lambda m.1) = .ok x
  | .final s _ => ∃ f ∈ p'.final, E.sig p.sk p.disk.me "final" (E.body f) = .ok s
  | _ => True

/-- From p to p', with the reply r, a party acts on the list of digest Λ alone: a reply of part B or Accept comes from a view
on Λ, signatures in Accept and Commit and a forward are on Λ, and a new final state is derived under Λ. -/
def OnList (Λ : Bytes) (p p' : Party) (r : Reply) : Prop :=
  (r.GoesOn → ∃ v ∈ p'.view, E.lambda v.list = Λ) ∧ (∀ f ∈ p'.final, f ∈ p.final ∨ f.kd0 = E.kd0 Λ) ∧ match r with
  | .accept s _ => E.sig p.sk p.disk.me "accept" Λ = .ok s
  | .commit s _ => ∀ x ∈ s, E.sig p.sk p.disk.me "commit" Λ = .ok x
  | .forward w => w.list = Λ
  | _ => True

/-- The steps that run on a view. -/
def Step.OnView : Step → Prop
  | .commit .. | .prove .. | .ends .. | .signProof | .cubes .. | .key .. | .final .. => True
  | _ => False
/-- The list of a step List or Repair. -/
def Step.listed : Step → Option Listed
  | .list L .. | .repair L .. => some L
  | _ => none

/-- **Writes once.** -/
structure WritesOnce : Prop where
  stays : ∀ (E : Setting) p x, Stays p (E.answer p x).2 ∧ Stays p (E.finish p x).2 ∧ Stays p (E.nameCoordinator p x).2
  chains : ∀ p q r, Stays p q → Stays q r → Stays p r
  /-- A mark is written only from a certificate that holds under a named coordinator, and commits only if three hold. -/
  backed : ∀ (E : Setting) p x, ∀ p' ∈ [(E.answer p x).2, (E.finish p x).2, (E.nameCoordinator p x).2],
    (∀ m ∈ p'.disk.mark, m ∈ p.disk.mark ∨ E.Certifies p.disk.named (E.lambda m.1) m.2.2) ∧
    ∀ m ∈ p'.disk.commits, m ∈ p.disk.commits ∨ E.Enough 3 "commit" (E.lambda m.1) m.2.2
  /-- Each call that makes a party gives it no view, and only answer changes the view. -/
  starts : (∀ (C : Calls) j u sk d x p, .ok p ∈ [C.drawn j u sk d x, C.redraw j u sk d x, C.afterLoss j u sk x, C.restore j u sk x] →
    p.view = none) ∧ ∀ (E : Setting) p x, (E.finish p x).2.view = p.view ∧ (E.nameCoordinator p x).2.view = p.view
  /-- A banned party with no view gets none. It gives no Accept, and each reply answers a step that runs on no view. -/
  banned : ∀ (E : Setting) p rq, p.Banned → p.view = none → (E.request p rq).2.view = none ∧
    ∀ r, (E.request p rq).1 = .ok r → ¬ r.GoesOn ∧ ∃ s ∈ rq.stepList, ¬ s.OnView ∧ E.step p s = E.request p rq
  /-- A party that has written commits acts on their list alone. -/
  bound : ∀ (E : Setting) p rq r p', E.request p rq = (.ok r, p') → ∀ m ∈ p.disk.commits, OnList E (E.lambda m.1) p p' r
  /-- A complaint, which shows a seed of the KEM, proves the accused false beside the party's own hello, on the list of a step
  List or Repair of the request. -/
  complaints : ∀ (E : Setting) p rq c p', E.request p rq = (.ok (.complaint c), p') →
    ∀ h, E.hello p.sk p.disk.σ p.disk.me p.disk.draw = .ok h → E.ValidHello h →
      ∃ s ∈ rq.stepList, ∃ L ∈ s.listed, E.Proves h L c
  /-- The reply to any request, Whole included, has what it needs. -/
  needs : ∀ (E : Setting) p rq r p', E.request p rq = (.ok r, p') → Needs E p p' r
  /-- The step Cubes replies only on three commits on the Λ of the view and a check that passes on the party's own ends and on ends
  under valid MACs, and the party is then bound to this Λ. -/
  cubes : ∀ (E : Setting) p commits ends r p', E.step p (.cubes commits ends) = (.ok r, p') → ∃ v ∈ p.view,
    E.Enough 3 "commit" (E.lambda v.list) commits ∧ (∃ m ∈ p'.disk.commits, E.lambda m.1 = E.lambda v.list) ∧
    ∃ held : ℕ → Option (List Fq), held p.disk.me = some v.ends ∧
      (∀ i ≠ p.disk.me, ∀ y ∈ held i, ∃ t, (i, y, t) ∈ ends ∧ ∃ key ∈ E.pair p v i,
        E.endsMac key v.ctx (E.proofsHash v.ctx (provers v.ws) v.proofs) i p.disk.me y = t) ∧
      Passes p.disk.me (E.challenge v.ctx) v.ws v.proofs held fun n => if n = 0 then v.o₁.getD [] else v.o₂

end Refine.StatelessKeygen
