import MoulinUnaided.Proof.Whole.Channels.AfterFits
import MoulinUnaided.Proof.Whole.Channels.AfterLift
open MoulinUnaided.Box MoulinUnaided.Whole.LatticeCommit MoulinUnaided.Whole.PadLayer
noncomputable section
namespace MoulinUnaided.Whole.CheckLayer
open Classical Finset Function Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join
open MoulinUnaided.Whole.LatticeCommit (ComKeys Trap Bound Opens sigma)
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {α γ δ Q : Type} {R : Q → Type} (β : Reading G) {r : ℕ} {j : Party G}
attribute [local irreducible] Bits.list Value.list

theorem map_congr {P : γ → Prop} {p : Prog Q R γ} (hp : Yields P p) {f f' : γ → δ} (h : ∀ a, P a → f a = f' a) :
    f <$> p = f' <$> p := by
  induction p with
  | ret a => exact congrArg Prog.ret (h a hp)
  | draw q k ih => exact congrArg (Prog.draw q) (funext fun b => ih b (hp b))
  | ask x k ih => exact congrArg (Prog.ask x) (funext fun b => ih b (hp b))

theorem field_up (L : Seen G) (m : Msg) : field (L.map (up β)) m = field L m := by
  rcases L with _ | ⟨a, L⟩ <;> cases m <;> first | rfl | (cases a <;> rfl)
theorem due_up (a : Request G) (m : Msg) : due (upWave β a) m = due a m := by
  obtain ⟨_, _, _, L, _, _, _, _, _, _, _, _, _, _, _, o3, o4⟩ := a
  rcases L with _ | ⟨a, L⟩ <;> first | rfl | (cases a <;> first | rfl | (cases o3 <;> rfl) | (cases o4 <;> rfl))
def Whole : Ask G → Prop | .up ⟨.net .., _⟩ | .up ⟨.relay .., _⟩ | .up ⟨.look, _⟩ => False | _ => True
def sets (z : PadLayer.State G) : List (Finset (Party G)) := z.w.1.runs.map (·.parties)
theorem sets_of {z z' : PadLayer.State G} (e : z'.w.1.runs = z.w.1.runs) : sets z' = sets z := congrArg (List.map Run.parties) e
theorem runs_net (y : Item G) (s : Box.State G) : Yields (fun o => o.2.runs = s.runs) (Box.answer (.net r j y) s) := by
  by_cases hy : ∃ l, y = .coms l
  · obtain ⟨l, rfl⟩ := hy
    rcases up_third (r := r) (j := j) l s with ⟨h, -⟩ | ⟨u, -, L, y, σ, k, ha, -, h⟩
    · rw [h]; rfl
    · have := h σ
      rw [← ha, put_self] at this
      rw [this]; rfl
  · exact yields_inRun rfl fun u _ => (went_step u y fun l e => hy ⟨l, e⟩).mono fun o h z hz => (h z hz).elim fun _ h => h.1.runs
theorem sets_ran (x : Ask G) (z : PadLayer.State G) : Yields (fun o => sets o.2 = ran x o.1 (sets z)) (PadLayer.answer x z) := by
  have wave {c f} (h : ∀ u b, Yields (fun o => ∀ y ∈ o, y.2.runs = z.w.1.runs) (f u b)) :
      Yields (fun o => o.2.runs = z.w.1.runs) (z.w.1.inRequest c f) := by
    unfold State.inRequest
    cases z.w.1.requests[c]?
    exacts [rfl, yields_inRun rfl fun u _ => h u _]
  rcases x with ⟨x, h⟩ | ⟨ρ, v⟩ | ⟨rid, a, u, out⟩
  · cases x with
    | ora y => exact fun _ => rfl
    | look | unpad => exact rfl
    | net r j y =>
      exact Yields.bind (P := fun o => o.2.1.runs = z.w.1.runs) (.map (runs_net y _)) fun o e =>
        pad_state z (P := fun s => s.runs.map (·.parties) = sets z) (congrArg _ e)
    | relay r j L =>
      exact .map (.map (yields_inRun rfl fun u _ => (went_follow u L).mono fun o h z hz => (h z hz).elim fun _ h =>
        congrArg (List.map Run.parties) h.1.runs))
    | turn c y =>
      refine Yields.bind (P := fun o => o.2.1.runs = z.w.1.runs) (.map (wave fun u b => ?_)) fun o e =>
        pad_state z (P := fun s => s.runs.map (·.parties) = sets z) (congrArg _ e)
      unfold State.turn
      dsimp only
      split
      · refine .any fun _ => .pure ?_
        split_ifs <;> rintro _ ⟨⟩ <;> rfl
      all_goals refine .pure ?_; rintro _ ⟨⟩
      all_goals rfl
    | toss | keygen | batch | reshare => exact h.elim
  · exact .map (.ite (fun _ => fun _ => rfl) fun _ => rfl)
  · refine Yields.bind (P := fun o => o.2.1.runs.map (·.parties) = if o.1.isSome then sets z ++ [a.t.old] else sets z) (.map ?_)
      fun | (none, _), e => .pure (by exact e) | (some _, _), e => fun _ => .pure (by exact e)
    simp only [Join.translate, Moulin.Engine.Task.old]
    cases a.t.kind <;> dsimp only <;> (try split_ifs) <;> (try exact rfl) <;> rw [serve_call, Box.answer] <;> split <;>
      repeat first | exact rfl | exact List.map_append | refine .any fun _ => ?_

abbrev Lay (G : Setup) (γ : Type) := Prog (Low G) Low.Reply (γ × Log G)
theorem held_up (a : PartyRun G) : held (upMember β a).stage = held a.stage := by
  obtain ⟨L, st⟩ := a; cases st <;> rfl
theorem go_zero (y : Item G) (k : Option Msg × Option Long → Lay G γ) :
    (Prog.ask (Low.pass (net r j (up 0 y))) k : Lay G γ) = .ask (.pass (net r j y)) k := by
  have := up_zero y
  generalize up 0 y = y' at this
  subst this; rfl
end MoulinUnaided.Whole.CheckLayer
