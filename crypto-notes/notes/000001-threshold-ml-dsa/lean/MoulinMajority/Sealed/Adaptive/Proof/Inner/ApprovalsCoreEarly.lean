import MoulinMajority.Sealed.Adaptive.Proof.Inner.ApprovalsCoreLate
/-! # Moves before the commit point -/
noncomputable section
namespace MoulinMajority.Adaptive.Approvals.Core
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority.Linking.Mch
open Moulin.Proof.Box (Ora X)
variable {G : Setup} [Bad] (o : Oracles) {β γ : Type}
/-- The run of a fallen party does not wait. -/
def Idle (a : PrepRun G) : Prop := a.party ∈ G.corrupt → a.wait = none
def seen (w : World G) : List (Party G × Transcript G) := w.runs.map fun a => (a.party, a.transcript)
abbrev μ₀ : Mode G (StateT (State G) X) := mode realHooks fun _ _ _ => pure 0
theorem at_then {p : StateT (State G) X β} {f : β → StateT (State G) X γ} {s} {P : β × State G → Prop} {U : γ × State G → Prop}
    (h : At o P (p s)) (h' : ∀ a s', P (a, s') → At o U (f a s')) : At o U ((p >>= f) s) := at_bind h fun r u => h' r.1 r.2 u
theorem seen_set {w : World G} {c : ℕ} {a a' : PrepRun G} (h : w.runs[c]? = some a) (e : (a'.party, a'.transcript) = (a.party, a.transcript)) :
    (w.runs.set c a').map (fun a => (a.party, a.transcript)) = seen w := by
  rw [List.map_set, e]
  obtain ⟨l, rfl⟩ := List.getElem?_eq_some_iff.1 h
  have := List.set_getElem_self (as := w.runs.map fun a => (a.party, a.transcript)) (i := c) (by simpa using l)
  simpa [seen] using this
theorem ok_set {w : World G} {c : ℕ} {a : PrepRun G} (ok : ∀ a ∈ w.runs, Idle a) (h : Idle a) : ∀ b ∈ w.runs.set c a, Idle b :=
  fun b m => (List.mem_or_eq_of_mem_set m).elim (ok b) fun e => e ▸ h
theorem at_settleE {w : World G} {s : State G} {c} {a : PrepRun G} {q} (ok : ∀ a ∈ w.runs, Idle a) (ok' : ∀ a ∈ s.runs, RunOk a) (st : a.party ∉ G.corrupt) :
    At o (fun y => seen y.1.2 = (seen w).set c (a.party, a.transcript) ∧ (∀ a ∈ y.1.2.runs, Idle a) ∧
      (y.2 = s ∨ Entered s (a.party, a.transcript.afterCommit) y.2 ∧ y.2.sessions = s.sessions)) (w.settle μ₀ c a q s) := by
  cases q with
  | ask x _ => exact x.elim
  | fail => exact at_pure ⟨List.map_set, ok_set ok fun u => (st u).elim, .inl rfl⟩
  | send m k => exact at_pure ⟨List.map_set, ok_set ok fun u => (st u).elim, .inl rfl⟩
  | done κ =>
    rw [settle_done]
    rcases hI : ({ a with result := some κ } : PrepRun G).transcript.sid with _ | I
    · rw [pass_none (h := hI)]
      exact at_pure ⟨List.map_set, ok_set ok fun u => (st u).elim, .inl rfl⟩
    rw [pass_eq (h := hI)]
    refine at_then o (P := fun y => y.1.runs = w.runs.set c { a with result := some κ } ∧ y.2 = s) ?_ fun w' s' u => ?_
    · unfold World.firstAt; split_ifs
      exacts [at_pure ⟨rfl, rfl⟩, at_map (at_map (at_pure ⟨rfl, rfl⟩))]
    · obtain ⟨e₁, rfl⟩ := u
      refine at_map ((at_enter o (w'.entryAt I { a with result := some κ } κ) ok' st).mono fun y u => ?_)
      exact ⟨(congrArg (List.map _) e₁).trans List.map_set, e₁ ▸ ok_set ok fun u => (st u).elim, .inr u⟩
theorem hears_some {w : World G} {c r p y} (h : w.hears c r p = some y) : ∃ a, w.runs[c]? = some a ∧ a.wait ≠ none := by
  rcases ha : w.runs[c]? with _ | a
  · simp [World.hears, ha] at h
  rcases hy : a.take w.tags (fun j => a.transcript.past.length = 2 ∧ w.KeysDiffer a j) r p with _ | y'
  · simp [World.hears, ha, hy] at h
  obtain ⟨k, hk, -⟩ := take_some hy
  exact ⟨a, rfl, by rw [hk]; nofun⟩
theorem at_reply {w : World G} {s : State G} (ok : ∀ a ∈ w.runs, Idle a) (ok' : ∀ a ∈ s.runs, RunOk a) (e r p) :
    At o (fun y => (∀ a ∈ y.1.2.runs, Idle a) ∧ (seen y.1.2 = seen w ∧ y.2 = s ∨
      ∃ j d, let a := (j, (⟨d.task, r :: d.past⟩ : Transcript G))
        (seen w)[e]? = some (j, d) ∧ j ∉ G.corrupt ∧ seen y.1.2 = (seen w).set e a ∧
        (y.2 = s ∨ Entered s (j, a.2.afterCommit) y.2 ∧ y.2.sessions = s.sessions)))
      (Adaptive.answer Task.plan μ₀ (.reply e r p) w s) := by
  rcases hh : w.hears e r p with _ | y
  · rw [answer_reply_none _ _ _ hh]; exact at_pure ⟨ok, .inl ⟨rfl, rfl⟩⟩
  obtain ⟨a, ha, wt⟩ := hears_some hh
  have st : a.party ∉ G.corrupt := fun c => wt (ok a (List.mem_of_getElem? ha) c)
  rcases y with x | k
  · rw [answer_reply_word _ _ _ ha hh]
    exact at_pure ⟨ok_set ok fun _ => rfl, .inl ⟨seen_set ha rfl, rfl⟩⟩
  rw [answer_reply _ _ _ ha hh]
  refine at_then o (P := fun y => y.1.runs = w.runs ∧ y.2 = s) ?_ fun w₁ s₁ u => ?_
  · unfold World.drawn
    rcases (⟨a.transcript.task, r :: a.transcript.past⟩ : Transcript G).sid with _ | I
    · exact at_pure ⟨rfl, rfl⟩
    · dsimp only; split_ifs
      exacts [at_pure ⟨rfl, rfl⟩, at_map (at_map (at_any fun _ => ⟨rfl, rfl⟩))]
  obtain ⟨e₁, rfl⟩ := u
  refine at_then o (P := fun y => y.2 = s₁) ?_ fun v s₂ u => ?_
  · split_ifs
    exacts [at_map (at_any fun _ => rfl), at_pure rfl]
  obtain rfl : s₂ = s₁ := u
  refine (at_settleE o (a := heard a r p v) (e₁ ▸ ok) ok' st).mono fun y ⟨u₁, u₂, u₃⟩ => ?_
  exact ⟨u₂, .inr ⟨a.party, a.transcript, by simp [seen, ha], st, u₁.trans (by rw [seen, e₁]; rfl), u₃⟩⟩
theorem at_start {w : World G} {s : State G} (ok : ∀ a ∈ w.runs, Idle a) (j t) :
    At o (fun y => (∀ a ∈ y.1.2.runs, Idle a) ∧ y.2 = s ∧ (seen y.1.2 = seen w ∨ seen y.1.2 = seen w ++ [(j, ⟨t, []⟩)] ∧ t.Ok ∧ j ∈ honest t))
      (Adaptive.begin μ₀ j t w s) := by
  rw [begin_eq]
  refine at_then o (at_pure (P := (·.2 = s)) rfl) fun b s' u => ?_
  cases u
  split_ifs with c
  swap; · exact at_pure ⟨ok, rfl, .inl rfl⟩
  refine at_pure ⟨fun a m => ?_, rfl, .inr ⟨by simp [seen, World.begun], c.1, c.2.1⟩⟩
  rcases List.mem_append.1 m with m | m
  · exact ok a m
  · rw [List.mem_singleton.1 m]; exact fun u => ((mem_sdiff.1 c.2.1).2 u).elim
theorem at_stop {w : World G} {s : State G} (ok : ∀ a ∈ w.runs, Idle a) (e) :
    At o (fun y => (∀ a ∈ y.1.2.runs, Idle a) ∧ y.2 = s ∧ seen y.1.2 = seen w) (Adaptive.answer Task.plan μ₀ (.abort e) w s) := by
  rw [answer_stop]
  rcases ha : w.runs[e]? with _ | a
  exacts [at_pure ⟨ok, rfl, rfl⟩, at_pure ⟨ok_set ok fun _ => rfl, rfl, seen_set ha rfl⟩]
end MoulinMajority.Adaptive.Approvals.Core
