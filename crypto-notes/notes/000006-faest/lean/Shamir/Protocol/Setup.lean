import Shamir.Protocol.Bisim
/-! The set-up fixes the identifier and the streams. -/
namespace Faest.Shamir
open Rep3 hiding Proc Trace Net View Seed Protocol Action World Acts Env Setting Simulator joined allJoined
variable {n : Nat}

namespace Lock

theorem view_ext {α : Type} {v w : View n α} (h : v.messages = w.messages) (k : ∀ i, v.status i = w.status i) : v = w := by
  cases v; cases w; simp only [View.mk.injEq]; exact ⟨h, funext k⟩

theorem same_start (E : Setting n) (ids : List (StreamId n)) (H : List (Action n)) (π π' : Protocol n) (ex ex' : StreamId n → Seed → Stream)
    (h : Ready E H → ∀ i, E.corrupt i = false →
      π i (identOf E.corrupt H) (inputOf H i) (fun s => ex s (seedOf ids (E.fresh i) i (first E ids H i) s)) =
      π' i (identOf E.corrupt H) (inputOf H i) fun s => ex' s (seedOf ids (E.fresh i) i (first E ids H i) s)) :
    viewAfter E.corrupt (fun i => π.start ids ex (E.fresh i) i) H = viewAfter E.corrupt (fun i => π'.start ids ex' (E.fresh i) i) H ∧
    (¬ Ready E H → ∀ i out, (viewAfter E.corrupt (fun i => π.start ids ex (E.fresh i) i) H).status i ≠ .output out) := by
  have := start_bisim E ids H π π' ex ex' (fun _ _ _ m m' => m = m') (fun _ s s' => s = s' ∧ (¬ Ready E H → ∀ out, s ≠ .output out))
    (fun _ => ⟨rfl, fun _ _ => nofun⟩) (fun _ => ⟨rfl, fun _ _ => nofun⟩) (fun _ _ _ _ _ _ => rfl)
    (fun _ _ _ _ _ e => by subst e; simp) fun rd i hi q q' r => by
      have e : q = q' := funext fun j => (r j).eq fun _ _ _ => id
      subst e
      rw [h rd i hi]
      exact ⟨fun _ => .refl _, rfl, fun x => absurd rd x⟩
  exact ⟨view_ext this.1 fun i => (this.2 i).1, fun x i => (this.2 i).2 x⟩

end Lock

theorem setupStep : SetupStep := fun n E ids h => by
  refine ⟨fun π σ => (Lock.same_start E ids h π _ _ _ fun _ i hi => ?_).1, fun body body' e => (Lock.same_start E ids h _ _ _ _ fun _ => e).1,
    fun body => ?_, fun x body body' => ?_⟩
  · congr 1
    funext s
    simp only [streamsAfter, hi, Bool.not_false, Bool.and_true]
    rfl
  · simp only [play, viewAfter, List.foldl_map]
    congr 2
    funext N a
    cases a <;> rfl
  · exact ⟨(Lock.same_start E ids h _ _ _ _ fun r => absurd r x).1,
      (Lock.same_start E ids h _ (fun i _ _ _ => body' i) _ E.expand fun r => absurd r x).2 x⟩

end Faest.Shamir
