import Refine.MoulinMajorityFull.Witness.Top.Start
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull.TopWitness
open Classical Finset Function Shared.Games Moulin.Proof Common MeasureTheory
open scoped ENNReal

def Ready (N : ℕ) (y : Dig) (t : Beside kitB N (finEnd (G := big)) outEnd (OnBytes.lost 0)) : Prop :=
  ∃ p, t.st.procs jB1 = some p ∧ p.dead = false ∧
    t.st.Passes kitB N jB1 p (.start (keyTask y)) ∧ (Public.start (keyTask y)).lastCount 0 < 2 ^ 64 ∧
    ∃ x, readTask (keyTask y) = some x ∧ x.kind = 1 ∧
      (readTask (keyTask y)).bind ((t.st.put jB1 { p with calls := p.calls + 1 }).partyFor jB1 { p with calls := p.calls + 1 } false) = some jB1 ∧
      ({ p with calls := p.calls + 1 } : Proc big).Approves false x ∧ ∀ e ∈ t.st.stored, e.host ≠ jB1

def mv1 (pk : Party big → Bytes) : Move big := .committee 0 (committeeB pk)
def mv2 (pk : Party big → Bytes) : Move big := .fn (.hash (encode (label "cohort" :: [committeeB pk])))
def mv3 (pk : Party big → Bytes) : Move big := .spawn jB1 (committeeB pk) (List.replicate 64 0) 0 calmB
def mv4 : Move big := .ask jB1 .approveKey calmB 0
def mv5 (y : Dig) : Move big := .ask jB1 (.start (keyTask y)) calmB 0

theorem host_mem {α : Type} {B : Fed big α} {g : Tables} {x : Move big} {st : B.σ × Bool × List Point}
    {r : x.Reply × B.σ × Bool × List Point} (h : r ∈ (Fed.host B g x st).support) :
    ∃ u res, res ∈ (B.step g x u st.1).support ∧
      r = (res.1, res.2.1, st.2.1 || decide (Stop g x u st.2.2 res.2.2), x.keep st.2.2 res.2.2) := by
  simp only [Fed.host, PMF.support_bind, PMF.support_map, Set.mem_iUnion, Set.mem_image] at h
  obtain ⟨u, -, res, hres, rfl⟩ := h
  exact ⟨u, res, hres, rfl⟩

end Refine.MoulinMajorityFull.TopWitness
