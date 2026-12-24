import MoulinHelped.Adaptive.Proof.SplitFillBase
import MoulinHelped.Adaptive.Proof.SplitBackBook
/-! # A new party that waits at the commit point of a resharing passes it on the empty reply -/
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.Rift.Fill
open Classical Finset Function Shared.Games Moulin.Proof Common
open MoulinHelped.Adaptive.Apart
variable {G : Setup} {g : Oracles} {z : Stand G} {t : Task G} {c no : ℕ} {I : SessionId G} {i j : Party G}

def lock (t : Task G) : Outgoing G (PartyState G) := { echo := t.parties ∪ t.receivers, step := .commit }
def handed (t : Task G) : PrepResult G := ⟨fun _ => none, fun i o => fun
  | .keyMask => t.plan.points t i o true | .part => if i ∈ t.parties then t.plan.outputs t true [i] fun _ => o.curve t i true 0 else 0 | _ => 0⟩
theorem hand_steps (h : t.receivers ≠ ∅) (i : Party G) : t.plan.party t i = .send {} fun _ _ =>
    .send { body := fun o => { deal := fun b => t.plan.entry t i o b } } fun _ _ => .send (lock t) fun _ _ => .done (handed t) := by
  let _ : Bad := ⟨fun _ => False⟩
  unfold Plan.party
  rw [if_neg (not_not.2 (Task.plain_of_new h)), if_neg h]
  rfl
section
variable [Bad] {w : World G} {b : PrepRun G} (f : w.FineF Task.plan c b) (hn : b.transcript.task.receivers ≠ ∅) (two : 2 ≤ b.transcript.past.length)
include f hn two
theorem third : ∃ y, b.log.reverse[2]? = some y ∧ y.1 = lock b.transcript.task := by
  have e := congrArg (·[2]?) f.sent
  have len := Later.gots_length b.transcript
  rw [steps, hand_steps hn] at e
  generalize b.transcript.gots = l at e len
  rcases l with _ | ⟨g₀, _ | ⟨g₁, l⟩⟩
  · simp at len; omega
  · simp at len; omega
  rw [List.getElem?_map] at e
  exact Option.map_eq_some_iff.1 (e.trans (by cases l <;> rfl))
theorem waiting {k} (hk : b.wait = some k) : b.transcript.past.length = 2 ∧ b.log.length = 3 ∧ k = fun _ _ => .done (handed b.transcript.task) := by
  obtain ⟨s, e⟩ := f.wait k hk
  have e' := congrArg List.length f.sent
  have len := Later.gots_length b.transcript
  rw [steps, hand_steps hn] at e e'
  generalize b.transcript.gots = l at e e' len
  rcases l with _ | ⟨g₀, _ | ⟨g₁, _ | ⟨g₂, l⟩⟩⟩
  · simp at len; omega
  · simp at len; omega
  · cases e
    exact ⟨len.symm, by simpa using e', rfl⟩
  · simp at e
end
theorem names_spoiled (c : ℕ) (p : Private G) : (z.names c p).spoiled = p.spoiled := by unfold Stand.names; split_ifs <;> rfl
/-- The run of j in a resharing that some party has passed. -/
theorem hears_empty (fit : G.Fit) (hz : z.Sane) {a b : PrepRun G} {κ} (ha : a ∈ z.w.runs) (kept : a.result = some κ)
    (hn : a.transcript.task.receivers ≠ ∅) (hb : z.w.runs[c]? = some b) (hj : b.party ∉ z.fallen) (s : b.transcript.sid.isSome)
    (e : b.transcript.sid = a.transcript.sid) (wait : b.wait.isSome) (p : Private G) (hp : p.spoiled = ∅) : b.transcript.past.length = 2 ∧
    @World.hears (Bad.of z.fallen) G z.w c {} p = some (.inr (.done (handed b.transcript.task))) := by
  let _ := Bad.of z.fallen
  have hG := hz.toTidy.ok fit
  have T := hz.tidy
  have hj' : b.party ∉ G.corrupt := by rwa [corrupt_of]
  obtain ⟨-, M⟩ := Fallen.mate_under hG T ha kept (List.mem_of_getElem? hb) hj' s e
  have f := T.runs c b hb
  have hn' : b.transcript.task.receivers ≠ ∅ := M.task ▸ hn
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 wait
  obtain ⟨len, lg, rfl⟩ := waiting f hn' M.two hk
  obtain ⟨y, hy, ey⟩ := third f hn' M.two
  have three : a.transcript.past.length = 3 := M.log.symm.trans lg
  have plain (x : PrepRun G) (hx : x ∈ z.w.runs) (tx : x.transcript.task = a.transcript.task) (h1 : x.party ∉ G.corrupt) (i) (h2 : i ∉ G.corrupt) :
      x.own.1.named i = none := by
    obtain ⟨_, -, fx⟩ := Fallen.fine_of_mem T hx
    by_contra named
    have := fx.early.2.2.2 i h2 h1 named
    rw [tx] at this
    revert this hn
    cases a.transcript.task <;> simp [Task.receivers]
  refine ⟨len, hears_inr.2 ⟨b, hb, take_inr.2 ⟨_, y.1, y.2, hk, ?_, ⟨fun c => Bool.false_ne_true (ey ▸ c.1 : (lock b.transcript.task).lists = true), fun i hi => ⟨by simp [hp], fun ci => ⟨?_, ?_⟩⟩⟩, rfl⟩,
    fun c => by omega⟩⟩
  · rw [← List.getLast?_reverse, List.getLast?_eq_getElem?, List.length_reverse, lg]; exact hy
  · rintro ⟨-, n | ⟨x, hx, n⟩⟩
    · exact n (plain b (List.mem_of_getElem? hb) M.task hj' i ci)
    · obtain ⟨m, seat, -, -⟩ := mate_spec hx
      exact n (plain x m ((mate_task hx).trans M.task) (seat ▸ ci) _ hj')
  · rw [ey] at hi ⊢
    obtain ⟨x, X⟩ := T.locked hG ha kept (j := i) (mem_sdiff.2 ⟨M.task ▸ mem_of_mem_erase hi, ci⟩)
    obtain ⟨m, seat, -, -⟩ := mate_spec X.mate
    obtain ⟨cx, -, fx⟩ := Fallen.fine_of_mem T m
    obtain ⟨u, hu, eu⟩ := third fx (X.task ▸ hn) X.two
    refine ⟨_, (T.tags _).2 ⟨x, m, 2, u, hu, by rw [eu, seat, X.task, ← M.task]; exact mem_of_mem_erase hi, rfl⟩, seat, ?_, ?_⟩
    · have e1 := X.upto
      have e2 := M.upto
      rw [three] at e1 e2
      refine (e1.trans e2.symm).trans ?_
      simp only [Transcript.upto, len, Nat.add_one_sub_one, Nat.sub_self, List.drop_zero]
    · show u.2.entry _ = _
      rw [hz.seen x m u (List.mem_reverse.1 (List.mem_of_getElem? hu)), eu]; rfl
end MoulinHelped.Adaptive.Rift.Fill
