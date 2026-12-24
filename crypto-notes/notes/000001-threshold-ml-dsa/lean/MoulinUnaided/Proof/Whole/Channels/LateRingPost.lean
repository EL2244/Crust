import MoulinUnaided.Proof.Whole.Channels.LateFullPost
open Common.Hop Moulin.Engine MoulinUnaided.Box MoulinUnaided.Whole.PadLayer
noncomputable section
namespace Moulin.Proof.Ring
open Classical Finset Function Shared.Games _root_.Common MoulinUnaided.Box MoulinUnaided.Join MoulinUnaided.Whole.BaseLayer Shared.Gauss.Tool
open Moulin.Engine (Task)
open MoulinUnaided.Whole.BaseView (Weighs)
open Moulin.Proof.Box (X)
variable {G : MoulinUnaided.Box.Setup}

def target : MoulinUnaided.Box.Run G → Option ℕ | .keygen _ ρ _ | .reshare _ _ ρ _ => some ρ | .batch .. => none
def Makes : Then G → Prop | .rho .. | .tee .. => True | _ => False
def Making : Stage G → Prop | .made .. => True | .sums _ _ k | .coms _ _ k | .opens _ _ k => Makes k | _ => False
structure Tie (ts : List (Engine.Task (eng G))) (runs : List (MoulinUnaided.Box.Run G)) (member : ℕ → MoulinUnaided.Box.Party G → PartyRun G) (recs : List (MoulinUnaided.Box.Party G × StoredShare)) : Prop where
  same : runs.map target = ts.map (·.to)
  stage : ∀ r j, Making (member r j).stage → ∃ u ∈ runs[r]?, target u = some u.home
  named : ∀ x ∈ recs, ∃ u ∈ runs[x.2.run]?, target u = some x.2.home
abbrev Tied (ts : List (Engine.Task (eng G))) (s : MoulinUnaided.Box.State G) : Prop := Tie ts s.runs s.place s.stored
variable {ts : List (Engine.Task (eng G))} {s : MoulinUnaided.Box.State G} {r : ℕ} {j : MoulinUnaided.Box.Party G} {u : MoulinUnaided.Box.Run G}
theorem Tied.put (h : Tied ts s) {a : PartyRun G} (ha : Making a.stage → Making (s.place r j).stage) : Tied ts (s.put r j a) := by
  refine ⟨h.same, fun r' j' hm => h.stage r' j' ?_, h.named⟩
  by_cases e : r' = r
  · subst e
    by_cases e : j' = j
    · subst e; exact ha (by simpa only [State.put, update_self] using hm)
    · simpa only [State.put, update_self, update_of_ne e] using hm
  · simpa only [State.put, update_of_ne e] using hm
theorem Tied.store (h : Tied ts s) {L key} (hk : ∃ u ∈ s.runs[key.run]?, target u = some key.home) : Tied ts (s.store r j L key) :=
  ⟨h.same, (h.put (a := ⟨L, .stored key⟩) False.elim).stage, List.forall_mem_cons.2 ⟨hk, h.named⟩⟩
def Lasts (ts : List (Engine.Task (eng G))) (o : Option (Msg × MoulinUnaided.Box.State G)) : Prop := ∀ y ∈ o, Tied ts y.2
theorem lasts_some {m} (h : Tied ts s) : Lasts ts (some (m, s)) := fun _ e => by cases e; exact h
theorem lasts_if {m} {b : Prop} {i : Decidable b} (h : Tied ts s) : Lasts ts (@ite _ b i (some (m, s)) none) := by
  cases i; exacts [nofun, lasts_some h]
theorem lasts_step (h : Tied ts s) (hu : s.runs[r]? = some u) (x) : Leaves (Lasts ts) (s.step r j u x) := by
  unfold State.step
  dsimp only
  split
  · next e => exact lasts_some (h.put fun _ => e ▸ trivial)
  · exact lasts_some (h.put False.elim)
  · exact lasts_some (h.put False.elim)
  · next k e => exact lasts_some (h.put fun hm => e ▸ by cases k <;> exact hm)
  · next e => exact lasts_if (h.put fun hm => e ▸ hm)
  · next k e =>
    refine leaves_if (fun _ => ?_) nofun
    cases k with
    | rho => exact fun _ _ => lasts_some (h.put fun _ => e ▸ trivial)
    | tee =>
      obtain ⟨u', hu', ht⟩ := h.stage r j (e ▸ trivial)
      cases hu.symm.trans hu'
      exact lasts_if (h.store ⟨_, hu, ht⟩)
    | serve => exact lasts_some (h.put False.elim)
    | weights => exact fun _ => lasts_some (h.put False.elim)
    | tie => exact lasts_if (h.put False.elim)
  · exact lasts_if (h.put (a := ⟨_, .done⟩) False.elim)
  · exact leaves_if (fun _ => leaves_map _ fun _ => lasts_some (h.put (a := ⟨_, .serving ..⟩) False.elim)) nofun
  · exact lasts_some (h.put (a := ⟨_, .entered ..⟩) False.elim)
  · nofun
theorem lasts_follow (h : Tied ts s) (hu : s.runs[r]? = some u) (L) : Leaves (Lasts ts) (s.follow r j u L) := by
  unfold State.follow
  split
  exacts [leaves_if (fun _ _ => lasts_some (h.put False.elim)) nofun, lasts_if (h.store ⟨_, hu, rfl⟩), nofun]
theorem lasts_turn (h : Tied ts s) (c a x) : Leaves (Lasts ts) (s.turn u c a x) := by
  unfold State.turn
  dsimp only
  split
  exacts [leaves_map _ fun _ => by split <;> exact lasts_some h, lasts_some h, lasts_some h, nofun]
theorem tied_inRun (h : Tied ts s) {f : MoulinUnaided.Box.Run G → X (Option (Msg × MoulinUnaided.Box.State G))} (hf : ∀ u, s.runs[r]? = some u → Leaves (Lasts ts) (f u)) :
    Leaves (Tied ts ·.2) (s.inRun r f) := by
  refine leaves_bind (P := Lasts ts) (by cases e : s.runs[r]?; exacts [nofun, hf _ e]) ?_
  rintro (_ | y) hy
  exacts [h, hy y rfl]
theorem tied_turn (h : Tied ts s) (c x) : Leaves (Tied ts ·.2) (MoulinUnaided.Box.answer (.turn c x) s) := by
  rw [MoulinUnaided.Box.answer, State.inRequest]
  cases s.requests[c]?
  exacts [h, tied_inRun h fun u _ => lasts_turn h c _ x]
theorem Tied.start (h : Tied ts s) {t : Engine.Task (eng G)} (ht : target u = t.to) {first stage}
    (hs : ∀ j, Making (stage j) → target u = some u.home) : Tied (ts ++ [t]) (s.start u first stage).2 := by
  have old {c : ℕ} {u'} (e : s.runs[c]? = some u') : (s.runs ++ [u])[c]? = some u' :=
    (List.getElem?_append_left (List.getElem?_eq_some_iff.1 e).1).trans e
  refine ⟨by simp [State.start, h.same, ht], fun r j hm => ?_, fun x hx => let ⟨u', h1, h2⟩ := h.named x hx; ⟨u', old h1, h2⟩⟩
  by_cases e : r = s.runs.length
  · subst e
    simp only [State.start, update_self] at hm
    split_ifs at hm
    exacts [hm.elim, ⟨u, by simp [State.start], hs j hm⟩]
  · obtain ⟨u', h1, h2⟩ := h.stage r j (by simpa only [State.start, update_of_ne e] using hm)
    exact ⟨u', old h1, h2⟩
theorem tied_enter (h : Tied ts s) (rid e) :
    Leaves (fun o => Tied (if o.1.isSome then ts ++ [e.t] else ts) o.2) (MoulinUnaided.Join.enter rid e s) := by
  refine leaves_if (fun _ => ?_) h
  split
  · next hk => exact Tied.start (s := { s.keep .. with made := _ }) h (by rw [Task.to, hk]; rfl) fun _ _ => rfl
  · next hk =>
    exact fun _ _ _ => Tied.start (s := { s with batches := _ }) (first := fun _ => ⟨0, fun _ => none, 0⟩) h (by rw [Task.to, hk]; rfl)
      fun _ hm => by split at hm <;> exact hm.elim
  · next hk =>
    exact fun _ => Tied.start (s := { s.keep .. with reshares := _ }) h (by rw [Task.to, hk]; rfl) fun _ _ => rfl
theorem Tied.shared (h : Tied ts s) (π) : Tied ts (MoulinUnaided.Whole.PadLayer.shared s π) := by
  unfold MoulinUnaided.Whole.PadLayer.shared
  split
  · refine ⟨h.same, fun r j hm => h.stage r j ?_, h.named⟩
    by_cases e : r = s.runs.length - 1
    · subst e
      simp only [update_self] at hm
      split at hm
      exacts [hm.elim, hm]
    · simpa only [update_of_ne e] using hm
  · exact h

theorem tied_stepped {z : MoulinUnaided.Whole.PadLayer.State G} {x r} (h : Tied ts r.2.1) : Leaves (Tied ts ·.2.w.1) (z.stepped x r) := by
  rw [State.stepped]
  cases trip x r.1 r.2.1
  exacts [h, fun _ => h]
def weight : MoulinUnaided.Whole.CheckLayer.Low G → ℕ | .pass (.gate ..) => 1 | _ => 0
end Moulin.Proof.Ring
