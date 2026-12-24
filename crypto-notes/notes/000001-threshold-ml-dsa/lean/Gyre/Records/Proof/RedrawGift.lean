import Gyre.Records.Proof.Shape
import Gyre.Reshare.Proof.Program
/-! # A gift leaves once, and its note stays -/
noncomputable section
namespace Gyre.Records.Shape
open Common Gyre.Circuit Classical Finset Function
open Gyre.Engine (Setup Party Poly Rows total trim Header Event View Members Plan Suite Note Ext header Coins gyre)
open Gyre.Reshare (Committee Name Task Sid HashIn PadIn Ask Bounded luck rowsOf dealt program slice)
open Gyre.Keyed (Key closed Digest Long spread start inlay)
open scoped ENNReal
variable {p : Setup} {π : Primitives} {α : Type} {enc : Text p π → Bytes} {S : Party p × Bytes → Prop} {x : Proc p π} {sid : Batch p π}
  {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat}

theorem path_any {Q : Type} {R : Q → Type} {ans : (x : Q) → R x → Prop} (c : Prog Q R α) : Path (fun _ => True) ans (fun _ => True) c := by
  induction c with
  | ret a => trivial
  | draw l k ih => exact ih
  | ask x k ih => exact ⟨trivial, fun r _ => ih r⟩
/-- Process `n` runs a resharing and has sent its gifts. -/
def Gave (s : State p π) (n : ℕ) : Prop :=
  ∃ x, s.procs[n]? = some x ∧ (∃ a R r, x.job = .reshare a R r) ∧ ∃ V ∈ x.script, Event.told ∈ V.rest
/-- The note of a process that has sent its gifts stays. -/
theorem Gave.noted {s : State p π} {n : ℕ} (h : Gave s n) (gifts) (mv : Move p π) : noted Γ H E s gifts mv n = gifts n := by
  obtain ⟨x, h1, ⟨a, R, r, h2⟩, V, h3, h4⟩ := h
  suffices ∃ k f, (Records.noted Γ H E s gifts mv = update gifts k f ∧ k ≠ n) ∨ Records.noted Γ H E s gifts mv = gifts by
    obtain ⟨k, f, ⟨e, c⟩ | e⟩ := this <;> rw [e]
    exact update_of_ne c.symm ..
  unfold Records.noted
  split
  swap; · exact ⟨0, 0, .inr rfl⟩
  rename_i k
  split
  swap; · exact ⟨0, 0, .inr rfl⟩
  rename_i y hy
  split
  swap; · exact ⟨0, 0, .inr rfl⟩
  rename_i v c _ _ _ hp _
  refine ⟨k, _, .inl ⟨rfl, fun e => ?_⟩⟩
  subst e
  rw [h1] at hy; cases hy
  unfold place at hp
  rw [show x.script = some V from h3] at hp
  split at hp
  swap; · cases hp
  rename_i V' M e _
  cases e
  simp only [h2, Job.task, Reshare.program_reshare] at hp
  split at hp
  · rcases Reshare.moveRest_run _ V.rest with h | h | h | h
    · rw [h.1] at h4; simp at h4
    · rw [h.1] at h4; simp at h4
    · rw [h.1] at h4; simp at h4
    · rw [h.2.2.2] at hp; cases hp
  · rw [Plan.stop_run] at hp; cases hp
/-- A gift stays sent. -/
def Onward (s s' : State p π) : Prop := ∀ n, Gave s n → Gave s' n
theorem onward_same {s s' : State p π} (e : s'.procs = s.procs) : Onward s s' := fun _ h => by unfold Gave; rw [e]; exact h
theorem onward_set {s s' : State p π} {n : ℕ} {y : Proc p π} (hx : s.procs[n]? = some x) (e : s'.procs = s.procs.set n y) (hj : y.job = x.job)
    (hs : ∀ V ∈ x.script, Event.told ∈ V.rest → ∃ V ∈ y.script, Event.told ∈ V.rest) : Onward s s' := fun k ⟨w, h1, h2, V, h3, h4⟩ => by
  by_cases c : n = k
  · subst c; rw [hx] at h1; cases h1
    exact ⟨y, by rw [e, List.getElem?_set_self (List.getElem?_eq_some_iff.1 hx).1], hj ▸ h2, hs V h3 h4⟩
  · exact ⟨w, by rw [e, List.getElem?_set_ne c]; exact h1, h2, V, h3, h4⟩
theorem step_onward {n : ℕ} {s : State p π} (hx : s.procs[n]? = some x) (spares) (mv : Move p π) :
    Path (fun _ => True) (Ans S) (fun r => Onward s r.2) (step enc Γ H E n x sid spares mv s) := by
  have same : Onward s s := onward_same rfl
  have keep {s' : State p π} {y : Proc p π} (e : s'.procs = s.procs.set n y) (hj : y.job = x.job) (hs : y.script = x.script) : Onward s s' :=
    onward_set hx e hj fun V h1 h2 => ⟨V, hs ▸ h1, h2⟩
  have next {s' : State p π} {y : Proc p π} {V ev} (hV : x.script = some V) (e : s'.procs = s.procs.set n y) (hj : y.job = x.job)
      (hs : y.script = some (V.push ev)) : Onward s s' :=
    onward_set hx e hj fun V' h1 h2 => ⟨_, hs, by cases hV.symm.trans h1; exact List.mem_append_left _ h2⟩
  unfold step
  generalize place Γ H E s x = pl
  obtain ⟨c, locked⟩ := pl
  dsimp only
  split
  · cases x.own.bind (·.wires _) with
    | none => exact same
    | some w => exact (path_any _).bind fun _ _ => by split; exacts [same, (path_any _).bind fun _ _ => same]
  · split; exacts [(path_any _).map fun _ _ => same, same]
  · split; exacts [same, (path_any _).map fun _ _ => keep rfl rfl rfl]
  · exact (path_any _).map fun _ _ => by split <;> exact same
  · split
    · exact same
    · next h =>
      refine ((path_test (Y := fun _ => True) (Z := fun _ _ => True) (W := fun _ => True) (fun e => h (.inl e)) (fun e => h (.inr e)) ..).mono
        (fun _ _ => trivial) fun _ => id).map fun r hr => onward_set hx rfl hr.job fun V h1 => (h (.inr ?_)).elim
      rw [show x.script = some V from h1]; rfl
  split
  swap; · exact same
  rename_i V hh hV
  split
  · split; exacts [(path_any _).map fun _ _ => same, same]
  · rw [Path.pure_iff]; split; exacts [next hV rfl rfl rfl, same]
  · exact (path_any _).map fun _ _ => next hV rfl rfl rfl
  · exact (path_any _).map fun _ _ => keep rfl rfl rfl
  · exact (path_any _).map fun _ _ => by dsimp only; split; exacts [next hV rfl rfl rfl, same]
  · exact next hV rfl rfl rfl
  · exact (path_any _).bind fun _ _ => by rw [Path.pure_iff]; dsimp only; split <;> exact keep rfl rfl rfl
  · split
    · exact (path_any _).bind fun _ _ => by split; exacts [(path_any _).bind fun _ _ => next hV rfl rfl rfl, same]
    · rw [if_neg (by simp), pure_bind, Path.pure_iff]; dsimp only; split <;> exact next hV rfl rfl rfl
  · refine (path_any _).bind fun _ _ => ?_
    rw [Path.pure_iff]; dsimp only; split
    · split <;> exact next hV rfl rfl rfl
    · exact same
  · exact same
theorem drive_onward {s : State p π} (mv : Move p π) (hm : ∀ n M e a b, mv = .deal n M e a b → s.procs[n]? = none) :
    Path (fun _ => True) (Ans S) (fun r => Onward s r.2) (drive enc Γ H E mv s) := by
  have same : Onward s s := onward_same rfl
  unfold drive
  split
  · exact (path_any _).map fun _ _ => same
  · split; exacts [(path_any _).bind fun _ _ => (path_any _).bind fun _ _ => onward_same rfl, same]
  · split
    swap; · exact same
    refine (path_any _).bind fun ok _ => ?_
    split
    swap; · exact same
    refine (path_any _).bind fun _ _ => (path_any _).bind fun _ _ n ⟨w, h1, h2⟩ => ⟨w, ?_, h2⟩
    dsimp only; rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 h1).1]; exact h1
  · refine (path_any _).bind fun _ _ => ?_
    split
    · rw [Path.pure_iff]; cases Reshare.pick _ _ _ <;> exact onward_same rfl
    · exact same
  · next h => exact absurd ((hm _ _ _ _ _ rfl).symm.trans h) (by simp)
  · exact same
  · rename_i x _ _ _ _ _ _ hx
    cases x.members with
    | none => exact same
    | some M => exact step_onward hx ..
  · exact same
/-- A giver reaches the newcomers and then hands out its gifts, after which they are sent. -/
theorem Releases.drive {s : State p π} {mv : Move p π} {V M} (h : Releases Γ H E s x mv V) (hx : s.procs[mv.proc]? = some x) (hM : x.members = some M) :
    ∃ R share s', Gave s' mv.proc ∧ Onward s s' ∧ drive enc Γ H E mv s = reach s.seeds x R >>= fun links =>
      links.elim (pure ({}, s)) fun links => (·, s') <$> hand enc x (x.job, M.1) V links share := by
  obtain ⟨⟨n, rfl⟩, h1, h2, ⟨v, k, h3⟩, a, R, r, h4⟩ := h
  refine ⟨R, fun l k => (slice v l).getD k 0, { s with
      procs := s.procs.set n { x with script := some (V.push .told), said := .shares V [] :: x.said }
      first := if ∃ k, ((x.job, M.1), V, k) ∈ s.first then s.first else ((x.job, M.1), V, 0) :: s.first },
    ⟨_, List.getElem?_set_self (List.getElem?_eq_some_iff.1 hx).1, ⟨a, R, r, h4⟩, V.push .told, rfl, List.mem_append_right _ List.mem_cons_self⟩,
    onward_set hx rfl rfl fun _ _ _ => ⟨_, rfl, List.mem_append_right _ List.mem_cons_self⟩, ?_⟩
  have hx : s.procs[n]? = some x := hx
  simp only [Records.drive, Move.proc, hx, hM, Option.elim, step, h1, h2, h3]
  split
  swap; · next c => exact (c _ _ _ h4).elim
  rename_i e
  cases h4.symm.trans e
  exact congrArg (Prog.bind _) (funext fun links => by cases links <;> rfl)
end Gyre.Records.Shape
