import Refine.MoulinMajorityFull.Proof.JoinLinkedPacked
import Refine.MoulinMajorityFull.Proof.JoinPlanSettlePacked
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Common
variable {G : Setup} {β : Type} {k : Kit G} {X : Tables}

theorem JoinedH.link {K : Kem} {out : β → Option Bytes} {s : OnState G} {c : ℕ} {p : Paused G β} (h : JoinedH K out s c p) :
    ∃ l, s.1.1.links[c]? = some l ∧ Same l p.H.l ∧ l.isOpen = true := by
  obtain ⟨_, ⟨l, _, _, _, _, a, b, m⟩, -⟩ := h
  exact ⟨l, a, b, m.2.2.2.2.2.2.2.2.2.2.1⟩

theorem Agree.planAll {view : β → Ending} {d t} {r : RunOf G} {p : Paused G β} {c common private' φ h out tries M D}
    {g : Moved G} (hP : RoundPlanAll X view d t r p.prog) (hAt : r.At t p.H) (hs : h.sound = true)
    (hF : FineAll X c p common private' φ h g)
    (hM : ∀ s' p', M s' p' → ∃ l, s'.1.1.links[c]? = some l ∧ Same l p'.H.l ∧ l.isOpen = true)
    (hA : Agree k out tries h M D g (next X (p.prog (some (common, private', φ))) (stepLine h)))
    (hpass : ¬ (r.kind = 2 ∧ r.slots ≠ 0 ∧ ¬ r.passed ∧ r.round = packedPassAt))
    (hstay : ∀ l, g.2.1.1.links[c]? = some l → l.isOpen = true → l.task = p.H.l.task) :
    let r' := (r.heard X common private').kept t (g.1.getD [])
    Agree k out tries h (fun s' p' => M s' p' ∧ RoundPlanAll X view d t r' p'.prog ∧ r'.At t p'.H) D g
      (next X (p.prog (some (common, private', φ))) (stepLine h)) := by
  intro r'
  have T := Send.RoundPlanAll.turn hP common private' φ h hs
  unfold TurnAll at T
  dsimp only at T
  rcases e : next X (p.prog (some (common, private', φ))) (stepLine h) with ⟨(_ | _ | _ | _ | _) | ⟨v, H'⟩, l'⟩ | ⟨m, q, l'⟩ | _ | _ <;>
    rw [e] at T hA <;> try exact hA
  obtain ⟨a, p', rfl, b, c'⟩ := hA
  obtain ⟨l, u, same, o⟩ := hM _ _ b
  obtain ⟨e2, e3, e4⟩ := hF.2 l u o
  have e1 : l.task = p.H.l.task := hstay l u o
  have en : l.n = p.H.l.n + 1 := by
    rcases e4 with ⟨_, en⟩ | ⟨hk, et, _, _⟩
    · exact en
    · exfalso
      have hk0 : p.H.l.task.afterCommit.slots = 0 := by
        rcases p.H.l.task with ρ | ⟨S, key, ⟨K, _ | k', w⟩⟩ | ⟨S, key, ρ⟩ <;> simp_all [Task.afterCommit, Task.slots]
      exact hk (by rw [← et.symm.trans e1]; exact hk0)
  have same' : r'.kind = r.kind ∧ r'.party = r.party ∧ r'.round = r.round + 1 := by
    simp only [r']; rw [Send.heard_eq]; unfold RunOf.kept; dsimp only
    split_ifs with h1 h2 <;> first | exact ⟨rfl, rfl, rfl⟩ | exact absurd h2.2 hpass
  refine ⟨a, p', rfl, ⟨b, by simp only [r', a]; exact T.1, same.t ▸ e1.trans hAt.1, same.party ▸ same'.2.1 ▸ e2.trans hAt.2.1,
    fun z => ?_⟩, c'⟩
  have := hAt.2.2 (same'.1 ▸ z)
  exact ⟨same.attempts ▸ e3.trans this.1, by rw [← same.n, same'.2.2]; omega⟩

end Refine.MoulinMajorityFull
