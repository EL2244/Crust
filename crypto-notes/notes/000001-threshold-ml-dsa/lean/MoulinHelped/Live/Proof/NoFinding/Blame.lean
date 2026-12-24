import MoulinHelped.Live.Proof.NoFinding.Base
import MoulinHelped.Proof.Blame.EarlyBase
import MoulinHelped.Proof.Blame.LateFrame
open MoulinMajority
open Common.Hop
noncomputable section
namespace MoulinHelped.Live
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
open Quantum
variable {G : Setup} {g : Oracles} {D : Driver G} {m : CoordRuns G} {z : St (later G g)} {s : FaithfulState G}

theorem settle_word (c : ℕ) (p : PostCommit G (Option ReadyBatch)) (s : State G) (i : Party G) : (eval g (State.settle realHooks c p s)).1 ≠ .complaint i := by
  induction p generalizing s with
  | done b =>
    rw [State.settle, eval_pure]
    rcases s.runs[c]? with _ | a
    · nofun
    · simp only [Option.elim, OnlineRun.deposit]; split_ifs <;> nofun
  | fail => nofun
  | send f k => rw [State.settle]; cases s.runs[c]? <;> nofun
  | ask x k ih =>
    rw [State.settle]
    rcases s.runs[c]? with _ | a
    · nofun
    · simp only [Option.elim, realHooks, id, eval_bind]; exact ih _ _
variable (g) in
def Clear (x : Coordinator G (Response G)) : Prop := ∀ m z, Gives (strict G g) x m z fun y _ _ => ∀ i, y = .complaint i → i ∉ G.corrupt
theorem clear_next {c r} {p : Private G} (hp : p.spoiled = ∅) : Clear g (move (.online (.next c r p))) := fun m z => Gives.after fun i e => by
  rw [answer_next] at e
  rcases ha : z.2.1.runs[c]? with _ | a <;> rw [ha] at e
  · cases e
  dsimp only at e
  rcases hy : a.take z.2.1.tags (fun _ => False) r p with _ | x | P <;> rw [hy] at e
  · cases e
  · cases e; exact (take_blame hy).resolve_left (by simp [hp])
  · exact absurd e (settle_word _ _ _ _)
theorem clear_wave {c ts msg} : Clear g (move (.online (.sign c ts msg)) : Coordinator G _) := fun m z => Gives.after fun i e => by
  rw [answer_wave] at e
  rcases ha : z.2.1.runs[c]? with _ | a <;> rw [ha] at e
  · cases e
  dsimp only at e
  rcases hk : a.result with _ | _ | pool <;> rw [hk] at e
  · cases e
  · cases e
  dsimp only at e
  split_ifs at e
  · exact absurd e (settle_word _ _ _ _)
  · cases e
variable (hG : G.Ok) (hρ : Fitting (G := G) Task.plan)
include hG hρ
theorem clear_start {j t} : Clear g (move (.start j t) : Coordinator G _) := fun m z => Gives.move fun r hr i e => by
  rcases start_cases (moves_of hG hρ hr) with h | h
  · cases e.symm.trans (Prod.mk.inj h.2).1
  · cases e.symm.trans (Prod.mk.inj h).1
theorem clear_reply {c r} {p : Private G} (hp : p.spoiled = ∅) : Clear g (move (.reply c r p)) := fun m z => Gives.move fun y hy i e => by
  have mv := moves_of hG hρ hy
  rcases hh : z.1.hears c r p with _ | x | q
  · obtain ⟨μ, h⟩ := mv
    cases e.symm.trans (congrArg Prod.fst ((answer_reply_none _ μ _ hh).symm.trans h)).symm
  · rcases ha : z.1.runs[c]? with _ | a
    · simp [World.hears, ha] at hh
    obtain ⟨μ, h⟩ := mv
    cases e.symm.trans (congrArg Prod.fst ((answer_reply_word _ μ _ ha hh).symm.trans h)).symm
    rcases hy : a.take z.1.tags (fun j => a.transcript.past.length = 2 ∧ z.1.KeysDiffer a j) r p with _ | u
    · simp [World.hears, ha, hy] at hh
    simp only [World.hears, ha, hy, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at hh
    split_ifs at hh
    · cases hh
    · subst hh; exact (take_blame hy).resolve_left (by simp [hp])
  · rcases strict_reply hy with h | ⟨a, b, κ, I, h⟩
    · rcases ha : z.1.runs[c]? with _ | a
      · simp [World.hears, ha] at hh
      obtain ⟨μ, w₁, v, -, -, -, -, -, h'⟩ := reply_goes mv ha hh
      have : Response.complaint i = (w₁.settle μ c (heard a r p v) q : Response G × World G).1 := by rw [← h']; exact e.symm
      cases q with
      | done κ => exact absurd hh (h.2 κ)
      | fail => cases this
      | send f k => cases this
      | ask x k => exact x.elim
    · obtain ⟨u, -, h'⟩ := enter_eval h.enter
      exact (settle_word (g := g) _ _ _ i (by rw [← h']; exact e)).elim
omit hG hρ
variable {t : Task G} {v : View G} {opens : Bool} {x : Party G → Coordinator G (Response G)}
theorem clear_visits (h : ∀ j, Clear g (x j)) :
    Gives (strict G g) (visits t x) m z fun y _ _ => ∀ j ∈ t.parties \ G.corrupt, ∀ i, (y j).1 = .complaint i → i ∉ G.corrupt :=
  (Gives.each (fun _ _ => True) (fun _ _ _ => True) (fun j y _ _ => ∀ i, y.1 = .complaint i → i ∉ G.corrupt) (fun j m z _ _ => by
    split_ifs with hj
    · exact Gives.visit fun z₁ n _ => (h j m z₁).mono fun w _ _ hw _ _ _ => ⟨trivial, hw, fun _ _ => ⟨id, fun _ => id⟩⟩
    · exact Gives.pure ⟨trivial, nofun, fun _ _ => ⟨id, fun _ => id⟩⟩) trivial fun _ => trivial).mono fun _ _ _ h j _ => h.2 j
theorem GivesF.unblamed (hx : ∀ j, Alone (x j)) (h : ∀ j, Clear g (x j)) : GivesF g D (MoulinHelped.gather t v opens x) m z s fun y _ _ s' =>
    Gathered g D t v s y s' ∧ ∀ j ∈ t.parties \ G.corrupt, ∀ i, y.2.1 j = .complaint i → i ∉ G.corrupt :=
  (GivesF.gather (R := fun y _ => ∀ j ∈ t.parties \ G.corrupt, ∀ i, (y j).1 = .complaint i → i ∉ G.corrupt) hx (clear_visits h)).mono
    fun _ _ _ _ ⟨h₁, _, h₂, h₃⟩ => ⟨h₁, fun j hj i e => h₂ j hj i (by rw [h₃ j hj]; exact e)⟩
end MoulinHelped.Live
