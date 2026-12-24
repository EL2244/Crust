import Refine.Yedoma.Statement.Rounds
import Refine.Yedoma.Proof.Basics
/-! What the steps that grow the program leave unchanged. -/
noncomputable section
namespace Refine.Yedoma.Sign
open Aeneas Aeneas.Std Rust yedoma Classical Script
open _root_.seed_engine.program (Check)
variable [X : Engine] {α β : Type}

/-- What the schedule reads of an attempt and of a script. -/
structure Mind where (alive : Bool) (c w1 : List ℕ) (ct : Common.Bytes)
def Try.mind (t : Try) : Mind := ⟨t.alive, t.c, t.w1, t.cTilde⟩
structure Core where
  (p : Profile) (limits : rule.Limits) (mu : Common.Bytes) (gates done : ℕ) (check : Option Check) (stage : Stage) (minds : List Mind)
  (current begun : ℕ) (v : List ℕ) (shifts : List ℤ) (count : Tally) (spend : List ℕ)
def Script.core (s : Script) : Core :=
  ⟨s.p, s.limits, s.mu, s.gates, s.done, s.check, s.stage, s.tries.map Try.mind, s.current, s.begun, s.v, s.shifts, s.count, s.spend⟩

namespace Model
def Keeps (x : Grows α) : Prop := ∀ s a s', x s = some (a, s') → s'.core = s.core
theorem Keeps.pure (a : α) : Keeps (pure a : Grows α) := fun s b s' h => by simp at h; rw [h.2]
theorem Keeps.bind {x : Grows α} {f : α → Grows β} (hx : Keeps x) (hf : ∀ a, Keeps (f a)) : Keeps (x >>= f) := fun s b s' h => by
  obtain ⟨a, t, h1, h2⟩ := run_bind.1 h
  rw [hf a t b s' h2, hx s a t h1]
theorem Keeps.map {x : Grows α} (g : α → β) (hx : Keeps x) : Keeps (g <$> x) := fun s b s' h => by
  obtain ⟨a, t, h1, h2⟩ := run_map.1 h
  cases h2; exact hx s a _ h1
theorem run_get (s : Script) : (get : Grows Script) s = some (s, s) := rfl
theorem run_modify (f : Script → Script) (s : Script) : (modify f : Grows Unit) s = some ((), f s) := rfl
theorem run_set (t s : Script) : (set t : Grows Unit) s = some ((), t) := rfl
theorem Keeps.get : Keeps (get : Grows Script) := fun s a s' h => by cases h; rfl
theorem Keeps.need (p : Prop) : Keeps (need p : Grows Unit) := fun s a s' h => by cases (run_need.1 h).2; rfl
theorem Keeps.entry (l : List α) (i : ℕ) : Keeps (entry l i : Grows α) := fun s a s' h => by obtain ⟨_, e⟩ := run_entry.1 h; cases e; rfl
theorem Keeps.on (x : Build.Makes α) : Keeps (on x) := fun s a s' h => by
  obtain ⟨_, _, e⟩ := Option.map_eq_some_iff.1 h; cases e; rfl
theorem Keeps.reply (x : Option α) : Keeps (reply x) := fun s a s' h => by
  obtain ⟨_, _, e⟩ := Option.map_eq_some_iff.1 h; cases e; rfl
theorem Keeps.modify {f : Script → Script} (h : ∀ s, (f s).core = s.core) : Keeps (modify f : Grows Unit) := fun s a s' e => by
  cases e; exact h s
theorem Keeps.ite {p : Prop} [Decidable p] {x y : Grows α} (hx : Keeps x) (hy : Keeps y) : Keeps (if p then x else y) := by
  split <;> assumption
theorem Keeps.forM {l : List α} {f : α → Grows PUnit} (h : ∀ a, Keeps (f a)) : Keeps (l.forM f) := by
  induction l with
  | nil => exact Keeps.pure _
  | cons a l ih => exact (h a).bind fun _ => ih
theorem Keeps.foldlM {l : List α} {f : β → α → Grows β} (h : ∀ b a, Keeps (f b a)) (b : β) : Keeps (l.foldlM f b) := by
  induction l generalizing b with
  | nil => exact Keeps.pure _
  | cons a l ih => rw [List.foldlM_cons]; exact (h b a).bind ih
theorem Keeps.mapM {l : List α} {f : α → Grows β} (h : ∀ a, Keeps (f a)) : Keeps (l.mapM f) := by
  rw [mapM_as_fold]; exact Keeps.foldlM (fun _ a => (h a).map _) _
theorem keeps_attempt (a : ℕ) : Keeps (attempt a) := Keeps.get.bind fun _ => Keeps.entry _ _
theorem keeps_places (a part : ℕ) : Keeps (places a part) := (keeps_attempt a).bind fun _ => Keeps.entry _ _
theorem keeps_tagged (i : ℕ) : Keeps (tagged i) := Keeps.on _
theorem run_attempt {a : ℕ} {s : Script} {r} : attempt a s = some r ↔ ∃ h : a < s.tries.length, r = (s.tries[a], s) := by
  simp [attempt, run_get]
theorem run_places {a part : ℕ} {s : Script} {r} :
    places a part s = some r ↔ ∃ h : a < s.tries.length, ∃ h' : part < s.tries[a].parts.length, r = (s.tries[a].parts[part], s) := by
  simp only [places, run_bind, run_attempt, run_entry]
  constructor
  · rintro ⟨_, _, ⟨h, e⟩, h', rfl⟩; cases e; exact ⟨h, h', rfl⟩
  · rintro ⟨h, h', rfl⟩; exact ⟨_, _, ⟨h, rfl⟩, h', rfl⟩
theorem keeps_edit (a part : ℕ) (f : Places → Places) : Keeps (edit a part f) := fun s b s' h => by
  simp only [edit, run_bind, run_attempt, run_places, run_need, setTry, run_modify] at h
  obtain ⟨_, _, ⟨ha, e⟩, _, _, ⟨_, _, e'⟩, _, _, ⟨_, e''⟩, e4⟩ := h
  cases e; cases e'; cases e''; cases e4
  simp only [Script.core, List.map_set, Core.mk.injEq, true_and, and_true]
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.getElem_set, List.getElem_map]
  split
  · next e => subst e; rfl
  · rfl
theorem keeps_want (r n w) : Keeps (want r n w) :=
  Keeps.get.bind fun _ => (Keeps.on _).bind fun _ => Keeps.get.bind fun _ => (Keeps.need _).bind fun _ =>
    Keeps.bind (Keeps.modify (by intro _; rfl)) fun _ => Keeps.pure _

theorem keeps_fetch (a part keep) : Keeps (fetch a part keep) := by
  unfold fetch
  repeat' with_reducible first
    | exact Keeps.pure _ | exact Keeps.get | exact Keeps.need _ | exact Keeps.entry _ _ | exact Keeps.on _ | exact keeps_tagged _
    | exact keeps_want .. | exact keeps_edit .. | exact keeps_attempt _ | exact keeps_places .. | exact Keeps.reply _
    | apply Keeps.forM | apply Keeps.ite | refine Keeps.bind ?_ fun _ => ?_ | intro _
theorem keeps_shift (a part) : Keeps (shift a part) := by
  unfold shift
  repeat' with_reducible first
    | exact Keeps.pure _ | exact Keeps.get | exact Keeps.need _ | exact Keeps.entry _ _ | exact Keeps.on _ | exact keeps_tagged _
    | exact keeps_want .. | exact keeps_edit .. | exact keeps_attempt _ | exact keeps_places .. | exact keeps_fetch ..
    | apply Keeps.forM | apply Keeps.ite | refine Keeps.bind ?_ fun _ => ?_ | intro _ | split
theorem keeps_afterwards (side) : Keeps (afterwards side) := by
  unfold afterwards
  repeat' with_reducible first
    | exact Keeps.pure _ | exact Keeps.get | exact Keeps.entry _ _ | exact Keeps.on _ | exact keeps_tagged _
    | exact keeps_edit .. | exact keeps_places .. | apply Keeps.forM | refine Keeps.bind ?_ fun _ => ?_ | intro _ | split
theorem keeps_mark (y a part) : Keeps (mark y a part) := by
  unfold mark
  repeat' with_reducible first
    | exact Keeps.pure _ | exact Keeps.get | exact Keeps.entry _ _ | exact Keeps.on _ | exact keeps_tagged _ | exact Keeps.reply _
    | exact keeps_want .. | exact keeps_edit .. | exact keeps_attempt _ | exact keeps_places .. | refine Keeps.bind ?_ fun _ => ?_
theorem keeps_due : Keeps due := by
  refine Keeps.get.bind fun s => ?_
  cases s.check with
  | none => exact Keeps.pure _
  | some c => exact (Keeps.on _).bind fun _ => Keeps.pure _

theorem checks_core {n s a s'} (h : checks n s = some (a, s')) : ∃ c, s'.core = { s.core with check := some c } := by
  simp only [checks, run_bind, run_get, run_modify] at h
  obtain ⟨_, _, e, _, s1, h1, _, s2, h2, c, s3, h3, _, _, e', h4⟩ := h
  cases e; cases e'
  have := Keeps.need _ _ _ _ h1; have := Keeps.on _ _ _ _ h2; have := Keeps.on _ _ _ _ h3; have := keeps_tagged _ _ _ _ h4
  exact ⟨c, by simp_all [Script.core]⟩

theorem opens_core {st n s a s'} (h : opens st n s = some (a, s')) : s'.core = { s.core with stage := st } := by
  simp only [opens, run_bind, run_get, run_modify] at h
  obtain ⟨_, _, e, h⟩ := h
  cases e
  have key : ∀ slots s1, s1.core = s.core → (do
      need (n < lanes)
      on (Build.named s.current 6)
      modify ({ · with pieces := [] })
      (List.range s.p.t).forM fun i => do
        let first := cut n i s.p.t
        let n := cut n (i + 1) s.p.t - first
        let parts ← List.foldlM (init := []) (fun out r => do
          on (Build.turnTo r)
          if n = 0 then pure out else (out ++ [·]) <$> want .Residue n (match st with
            | .low => .low s.current r first n | .band => .band first n | _ => .release s.current r first n)) slots
        on (Build.turnTo 0)
        if parts ≠ [] then do
          let senders := panel s.online i (s.p.f + 1)
          let u ← on (if parts.length = 1 then Build.open [] parts.head? senders s.done else Build.openParts parts senders s.done)
          modify fun s => { s with pieces := s.pieces ++ [u] }
      on (Build.tag 0#u64)
      modify ({ · with stage := st }) : Grows Unit) s1 = some (a, s') → s'.core = { s.core with stage := st } := by
    intro slots s1 e h
    simp only [run_bind, run_modify] at h
    obtain ⟨_, s2, h1, _, s3, h2, _, _, e1, _, s4, h3, _, s5, h4, e2⟩ := h
    cases e1; cases e2
    have k3 : s4.core = s3.core := by
      refine (Keeps.forM (fun i => ?_) _ _ _ h3).trans rfl
      repeat' first
        | exact Keeps.modify (by intro _; rfl)
        | with_reducible first
          | exact Keeps.pure _ | exact Keeps.on _ | exact (keeps_want ..).map _
          | apply Keeps.foldlM | apply Keeps.ite | refine Keeps.bind ?_ fun _ => ?_ | intro _
    have := Keeps.need _ _ _ _ h1; have := Keeps.on _ _ _ _ h2; have := Keeps.on _ _ _ _ h4
    simp_all [Script.core]
  split at h
  · obtain ⟨_, _, e, h⟩ := run_bind.1 h
    cases e; exact key _ _ rfl h
  · obtain ⟨_, _, e, h⟩ := run_bind.1 h
    exact key _ _ (((keeps_attempt _).map _) _ _ _ e) h

end Model
end Refine.Yedoma.Sign
