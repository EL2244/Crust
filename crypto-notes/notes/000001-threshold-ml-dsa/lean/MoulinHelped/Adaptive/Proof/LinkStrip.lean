import MoulinHelped.Adaptive.Proof.LinkBox
/-! # Outside the rounds of four the simulator reads no table in its state -/
open Common Moulin.Proof.Box
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
open MoulinMajority
namespace MoulinHelped.Adaptive.Link
open Classical Finset Function Shared.Games Moulin.Proof Common
variable {G : Setup} {β : Type} {g : Oracles} {n : Notes G} {l : List KeyState} {a : OnlineRun G} {c : ℕ}

/-- The result of a step of the simulator, without the tables in its state. -/
abbrev stripped (r : ((β × State G) × Notes G) × List KeyState) : ((β × State G) × Notes G) × List KeyState := (((r.1.1.1, strip r.1.1.2), r.1.2), r.2)
theorem strip_foldl : ∀ (x : List Ask) (s : State G), x.foldl (State.did g a) (strip s) = strip (x.foldl (State.did g a) s)
  | [], _ => rfl
  | x :: y, s => by
    rw [List.foldl_cons, List.foldl_cons, ← strip_foldl y]
    congr 1
    cases x <;> rfl
theorem strip_called (s : State G) (P : PostCommit G β) : (strip s).called g a P = strip (s.called g a P) := strip_foldl _ _
theorem strip_ahead (x : Step) (s : State G) : onBox G g (Sim.ahead a x (strip s) n) l =
    (onBox G g (Sim.ahead a x s n) l).map fun r => ((strip r.1.1, r.1.2), r.2) := by
  obtain ⟨j, ⟨t, past⟩, own, log, wait, kept⟩ := a
  cases t with
  | batch S key K =>
    unfold Sim.ahead
    dsimp only
    cases n.moved[own.1]? with
    | none => exact (PMF.pure_map (fun r => ((strip r.1.1, r.1.2), r.2)) ((s, n), l)).symm
    | some y =>
      dsimp only
      split_ifs <;> simp only [onBox_bind, onBox_pure, PMF.map_bind, PMF.pure_map] <;> rfl
  | _ => exact (PMF.pure_map (fun r => ((strip r.1.1, r.1.2), r.2)) ((s, n), l)).symm
theorem strip_settle (P : PostCommit G (Option ReadyBatch)) {s : State G} (h : s.runs[c]? = some a) :
    onBox G g (State.settle Sim.freeHooks c P (strip s) n) l = (onBox G g (State.settle Sim.freeHooks c P s n) l).map stripped := by
  rw [free_settle g n l P s h, free_settle g n l P (strip s) h]
  cases hh : P.head g with
  | send f k => dsimp only; rw [strip_called, strip_ahead, PMF.map_comp, PMF.map_comp]; rfl
  | _ => simp only [State.ends, hh, strip_called, PMF.pure_map] <;> rfl
theorem free_peek (s : State G) (r) : onBox G g (State.answer Sim.freeHooks (.peek c r) s n) l = PMF.pure (((s.peeked g c r, s), n), l) := by
  have one (a : OnlineRun G) (p : PostCommit G Unit) : onBox G g (State.peek Sim.freeHooks a s p n) l =
      PMF.pure (((match p.head g with | .send f _ => f.step | _ => .other), n), l) := by
    induction p with
    | ask z k ih =>
      simp only [State.peek]
      rw [sims_bind, sims_lift, fixed_serve, PMF.pure_map, PMF.pure_bind]; exact ih _
    | _ => rfl
  rw [answer_peek, State.peeked]
  cases s.runs[c]? <;> cases s.fast.waits.lookup c <;> try rfl
  dsimp only; rw [sims_map, one, PMF.pure_map]; rfl

theorem strips : Strips := by
  intro G g s n l
  have same {β : Type} (r : β) (s : State G) : onBox G g ((pure (r, strip s) : Sims G _) n) l =
      (onBox G g ((pure (r, s) : Sims G _) n) l).map stripped := (PMF.pure_map stripped (((r, s), n), l)).symm
  refine ⟨fun x long => ?_, fun e => ?_⟩
  · cases x with
    | ora z =>
      simp only [State.answer]
      rw [sims_map, sims_map, PMF.map_comp]; rfl
    | look => exact same _ s
    | peek c r => rw [free_peek, free_peek, PMF.pure_map]; rfl
    | fastSign => exact absurd (.inl rfl) long
    | fastNext => exact absurd (.inr rfl) long
    | next c r o =>
      rw [answer_next, answer_next, show (strip s).runs = s.runs from rfl, show (strip s).tags = s.tags from rfl]
      cases ha : s.runs[c]? with
      | none => exact same _ s
      | some a =>
        dsimp only
        rcases a.take s.tags (fun _ => False) r o with _ | x | P
        exacts [same _ s, same _ (s.put c (a.took r)), strip_settle P (put_get ha (a.took r))]
    | sign c ts msg =>
      rw [answer_wave, answer_wave, show (strip s).runs = s.runs from rfl]
      cases ha : s.runs[c]? with
      | none => exact same _ s
      | some a =>
        dsimp only
        rcases a.result with _ | _ | pool
        · exact same _ s
        · exact same _ s
        · dsimp only
          by_cases o : s.Opens a pool ts
          · rw [if_pos o, if_pos (show (strip s).Opens a pool ts from o)]
            exact strip_settle _ (waved_get s c a pool ts msg)
          · rw [if_neg o, if_neg (show ¬ (strip s).Opens a pool ts from o)]
            exact same _ s
  · have : e.draw (Sim.freeHooks (G := G)) = pure 0 := by unfold Entry.draw; split <;> rfl
    rw [enter_eq, enter_eq, this, pure_bind, pure_bind]
    exact strip_settle _ (add_get s (e.run s 0))
end MoulinHelped.Adaptive.Link
