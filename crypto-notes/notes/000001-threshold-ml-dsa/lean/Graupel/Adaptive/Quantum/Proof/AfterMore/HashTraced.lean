import Graupel.Adaptive.Keys.Witness.Base
import Graupel.Adaptive.Quantum.Proof.AfterMore.HashTied
import Graupel.Adaptive.Quantum.Witness.StrongGames
/-! # After an altered dealer: each mark of the record stands for steps in the log -/
noncomputable section
namespace Graupel.Adaptive.After.More.Hash
open Classical Finset Function Common Common.Threshold Graupel.Control
open Graupel.Adaptive.After.Strong.Front (Plays)
open Graupel.Adaptive.Control (prfOf oraOf down step_down)
open Graupel.Adaptive.Strong (Mark hashAt)
open Graupel.Adaptive.Strong.Split (Traced clean step_clean)
open Graupel.Control.Trace (Whole Picked)
open Graupel.Tamper.Release (Test)
variable {S : Source} {E : Evaluator} {F : Primitives E} {T N : ℕ} {g : (z : Query) → z.Ans} {α : Type}
attribute [local irreducible] Tamper.Short Proof.Signer.least offsetPoint firstGood
variable (F T N) in
/-- No party has run a step, and each holds the table of the log. -/
def Fresh (c : Config (scheme F T N)) : Prop := (∀ i r x o n, Event.step (S := scheme F T N) i r x o n ∉ c.log.events) ∧
  ∀ i, ∃ p : Secrets, (c.state i : State E × List (State E)).1 = ⟨p, fun _ => .idle, fun _ => none⟩ ∧ p.id = i
theorem traced_fresh {c : Config (scheme F T N)} (h : Fresh F T N c)
    (table : ∀ i, (c.state i : State E × List (State E)).1.secrets.table = c.log.pub) : Traced g (c, []) := by
  have no {i r x o n} : .step i r x o n ∉ (down (prfOf g) (clean F T N c)).log.events := fun m => h.1 _ _ _ _ _ (step_clean.1 (step_down.1 m))
  have run (i r) : State.run ((down (prfOf g) (clean F T N c)).state i) r = .idle := by
    obtain ⟨p, e, -⟩ := h.2 i
    exact congrArg (State.run · r) e
  have batch (i r) : State.batch ((down (prfOf g) (clean F T N c)).state i) r = none := by
    obtain ⟨p, e, -⟩ := h.2 i
    exact congrArg (State.batch · r) e
  refine ⟨⟨[], ⟨fun i => ⟨fun r => (run i r).symm ▸ trivial, fun r => (batch i r).symm ▸ trivial⟩, fun _ _ _ _ _ m => (no m).elim,
      fun _ _ _ _ _ _ _ m => (no m).elim, fun _ _ _ _ _ _ _ _ _ _ _ ⟨_, _, _, m⟩ => (no m).elim, fun i r u => ((run i r ▸ u : More.Late .idle)).elim,
      fun _ _ _ _ _ m => (no m).elim, fun _ _ _ _ _ m => (no m).elim⟩,
    ⟨fun i r u => (u (run i r)).elim, fun _ _ _ _ _ _ m => (no m).elim, fun _ _ _ _ m => (no m).elim,
      fun i r _ u => (nomatch (run i r).symm.trans u), fun i r _ _ _ _ u => (nomatch (batch i r).symm.trans u),
      fun i r _ _ _ _ _ _ u => nomatch (run i r).symm.trans u⟩,
    fun i => ⟨?_, fun r _ _ _ _ _ u => (nomatch (run i r).symm.trans u), fun r _ _ _ _ _ u => (nomatch (run i r).symm.trans u),
      fun r _ _ u => (nomatch (batch i r).symm.trans u), fun r _ _ _ _ u => nomatch (batch i r).symm.trans u⟩,
    fun _ _ _ _ ⟨_, _, m⟩ => (no m).elim, fun _ _ _ ⟨_, _, _, m, _⟩ => (no m).elim⟩,
    table, fun i r _ _ _ _ _ _ u => (nomatch (run i r).symm.trans u), fun i r _ _ _ _ u => (nomatch (run i r).symm.trans u),
    fun _ _ _ _ _ m => (no m).elim, nofun⟩
  obtain ⟨p, e, id⟩ := h.2 i
  exact (congrArg (·.secrets.id) e).trans id
/-- A served step stands at the head of the log. -/
theorem logged (i run x) (c : Config (scheme F T N)) : Leaves (fun r => ∀ y, r.1 = some y → r.2.log = c.log.add (.step i run x y.1 y.2))
    ((model F T N).answer (.step i run x) c) := by
  rw [Model.answer]; split_ifs
  swap; · exact nofun
  refine fun _ => Leaves.bind (P := fun _ => True) (p := .ret _) trivial fun _ _ => Leaves.bind (Leaves.of_forall (P := fun _ => True)
    (fun _ => trivial) _) ?_
  rintro ⟨⟨y, u⟩, z⟩ - _ ⟨rfl⟩
  rfl
theorem mem_entries {test : Test E} {κ} {c : Config (scheme F T N)} {x r e} (m : e ∈ entries F T N test κ c x r) :
    ∃ i run vs z n t rid view live a k, x = .step i run (.inr (.values vs)) ∧ 
      HEq r (some (Output.responseShares z, n) : Option (Output × List (Threshold.Note types))) ∧
      State.run (c.state i : State E × List (State E)).1 run = .told t rid view live ∧ live a = some k ∧ (vs a).isSome ∧
      e.1 = i ∧ e.2.1 = run ∧ e.2.2.1.attempt = a := by
  unfold entries at m
  split at m
  swap; · cases m
  dsimp only at m
  split at m
  swap; · cases m
  next told =>
  obtain ⟨a, -, u⟩ := List.mem_filterMap.1 m
  obtain ⟨k, e₁, u⟩ := Option.bind_eq_some_iff.1 u
  obtain ⟨l, e₂, u⟩ := Option.bind_eq_some_iff.1 u
  split_ifs at u
  cases u
  exact ⟨_, _, _, _, _, _, _, _, _, a, k, rfl, HEq.rfl, told, e₁, e₂ ▸ rfl, rfl, rfl, rfl⟩
/-- The invariant holds for the marks of each test. -/
theorem traced_move (test : Test E) (κ) {c : Config (scheme F T N)} {k : List Mark} (h : Traced g (c, k)) (x) :
    Sure g ((model F T N).answer x c) fun r => Traced g (r.2, ((entries F T N test κ c x r.1).map
      fun e => ((e, hashAt (c.state e.1).1 e.2.1 e.2.2.1.attempt) : Mark)) ++ k) := by
  have head : Sure g ((model F T N).answer x c) fun r => ∀ i run z, ∀ e : x = .step i run z, ∀ y : Output × List (Threshold.Note types), HEq r.1 (some y) →
      r.2.log = c.log.add (.step i run z y.1 y.2) := by
    rcases x with _ | ⟨i, run, z⟩ | _ | _
    · exact sure_all _ fun _ => nofun
    · refine (Trace.sure_of fun r m => Proof.Hops.Core.support_fixed g (logged i run z c) r m).mono fun r u _ _ _ e y w => ?_
      cases e; exact u y (eq_of_heq w)
    · exact sure_all _ fun _ => nofun
    · exact sure_all _ fun _ => nofun
  refine ((sure_map.1 (h.move x)).and head).mono fun r ⟨⟨good, w⟩, log⟩ => ⟨good, w.table, w.opened, w.told, w.third, fun m u => ?_⟩
  rcases List.mem_append.1 u with u | u
  swap; · exact w.marks m (List.mem_append_right _ u)
  obtain ⟨e, u₀, rfl⟩ := List.mem_map.1 u
  obtain ⟨i, run, vs, z, n, t, rid, view, live, a, p, same, reply, told, pick, value, rfl, rfl, rfl⟩ := mem_entries u₀
  have ev : (down (prfOf g) (clean F T N r.2)).log = (down (prfOf g) (clean F T N c)).log.add
      (.step e.1 e.2.1 (.inr (.values vs)) (Output.responseShares z) n) := by
    show Adaptive.Control.downLog _ ⟨r.2.log.pub, r.2.log.events.filter _⟩ = _
    rw [log _ _ _ same _ reply]; rfl
  obtain ⟨q, rid', I, o, b, z', ⟨o', n', a₁⟩, a₂, a₃, a₄, a₅⟩ := h.2.told _ _ _ _ _ _ told
  refine ⟨p.2, vs, z, n, ?_, ?_, ?_, value⟩
  · simp only [hashAt, told, pick, Option.map_some]
  · dsimp only
    rw [ev]
    exact ⟨q, rid', I, o, b, z', ⟨o', n', .tail _ a₁⟩, a₂, a₃, .tail _ a₄, fun _ _ ⟨u, v⟩ => u ▸ v ▸ a₅ _ _ ⟨_, pick⟩⟩
  · dsimp only
    rw [ev]; exact .head _
variable (g) in
/-- Before the change no party has moved and nothing is marked, and after it the invariant holds. -/
def Along (s : Play F T N × List Mark) : Prop := if s.1.changed then Traced g (s.1.g, s.2) else Fresh F T N s.1.g ∧ s.2 = []
theorem Along.move {test} {s} (h : Along g s) (x) : Sure g (marking S F T N test x s) fun r => Along g r.2 := by
  obtain ⟨⟨a, b, κ, c, l⟩, k⟩ := s
  refine sure_map.2 ?_
  rcases x with (x | d) | y
  · cases b
    · obtain ⟨h, rfl⟩ : Fresh F T N c ∧ k = [] := h
      refine sure_map.2 ?_
      have keep {w : Config (scheme F T N)} (u : Fresh F T N w) : Along g ((⟨a, false, κ, w, l⟩ : Play F T N),
        ((l.take (l.length - l.length)).map fun e => ((e, hashAt (c.state e.1).1 e.2.1 e.2.2.1.attempt) : Mark)) ++ []) := ⟨u, by simp⟩
      rcases x with z | _ | i | ⟨_, x⟩
      · exact keep h
      · exact keep h
      · refine sure_map.2 (sure_pure.2 ?_)
        split_ifs
        exacts [keep ⟨fun _ _ _ _ _ m => h.1 _ _ _ _ _ ((List.mem_cons.1 m).resolve_left nofun), h.2⟩, keep h]
      · exact x.elim
    · refine sure_map.2 ((traced_move test κ h x).mono fun r u => ?_)
      show Traced g (r.2, List.map _ (List.take ((_ ++ l).length - l.length) (_ ++ l)) ++ k)
      rw [List.length_append, Nat.add_sub_cancel, List.take_left' rfl]
      exact u
  · refine sure_pure.2 ?_
    dsimp only
    split_ifs with u
    · obtain rfl : b = false := Bool.eq_false_iff.2 u.2
      obtain ⟨h, rfl⟩ : Fresh F T N c ∧ k = [] := h
      show Traced g (changed F T N d κ c, List.map _ (List.take (l.length - l.length) l) ++ [])
      rw [Nat.sub_self]
      refine traced_fresh ⟨h.1, fun i => ?_⟩ fun _ => rfl
      obtain ⟨p, e, id⟩ := h.2 i
      simp only [changed]
      erw [e]; exact ⟨_, rfl, id⟩
    · show Along g (_, List.map _ (List.take (l.length - l.length) l) ++ k)
      rw [Nat.sub_self]; exact h
  · cases a
    · intro y _
      show Along g (_, List.map _ (List.take (l.length - l.length) l) ++ k)
      rw [Nat.sub_self]; exact h
    · show Along g (_, List.map _ (List.take (l.length - l.length) l) ++ k)
      rw [Nat.sub_self]; exact h
variable (F T N) in
/-- The run with the record of marks. -/
def run (test : Test E) (A : Plays F T N S α) : Prog Query Query.Ans (α × Play F T N × List Mark) :=
  opening F T N >>= fun y => (A y.1).serve (marking S F T N test) (⟨false, false, y.2.1, y.2.2, []⟩, [])
theorem sure_along (test) (A : Plays F T N S α) : Sure g (run F T N test A) fun r => Along g r.2 := by
  have all (p : Prog _ (Reply S F T N) α) : ∀ s, Along g s → Sure g (p.serve (marking S F T N test) s) fun r => Along g r.2 := by
    induction p with
    | ret a => exact fun _ => id
    | draw _ k ih => exact fun s u b _ => ih b s u
    | ask x k ih => exact fun s u => (u.move x).bind fun r e => ih _ _ e
  rw [run, After.Control.opening_eq]
  exact sure_bind.2 (sure_skip fun κ => sure_skip fun a => sure_skip fun K => sure_pure.2 (all _ _ ⟨⟨nofun, fun _ => ⟨_, rfl, rfl⟩⟩, rfl⟩))
end Graupel.Adaptive.After.More.Hash
