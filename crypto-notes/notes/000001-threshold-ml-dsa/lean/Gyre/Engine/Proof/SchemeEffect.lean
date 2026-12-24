import Gyre.Engine.Proof.SchemeLaw
/-! # What one move can change: messages, the disk and the number of processes -/
noncomputable section
namespace Gyre.Engine.Scheme
open Common Gyre.Circuit Classical Finset Function
variable {p : Setup} {H : Bytes → Out} {E : Rho → Mat}

def Heard (mv : Move p) (s : State p) (l : List (Proc p)) : Prop := ∀ n x', l[n]? = some x' → ∀ m, Event.message m ∈ x'.view →
  (∃ x, s.procs[n]? = some x ∧ Event.message m ∈ x.view) ∨ mv = .message n m
def Effect (mv : Move p) (s s' : State p) : Prop :=
  Heard mv s s'.procs ∧ (s'.disk = s.disk ∨ ∃ n P, mv = .take n P) ∧ (s'.procs.length = s.procs.length ∨ ∃ i t, mv = .start i t)
theorem heard_same (mv : Move p) (s : State p) : Heard mv s s.procs := fun _ x h _ hm => .inl ⟨x, h, hm⟩
theorem heard_set {mv : Move p} {s : State p} {n x} (hx : s.procs[n]? = some x) (x' : Proc p)
    (h : ∀ m, Event.message m ∈ x'.view → Event.message m ∈ x.view ∨ mv = .message n m) : Heard mv s (s.procs.set n x') := by
  intro k y hy m hm
  by_cases e : n = k
  · subst e
    rw [List.getElem?_set_self (List.getElem?_eq_some_iff.1 hx).1] at hy
    cases hy
    exact (h m hm).imp (fun a => ⟨x, hx, a⟩) id
  · rw [List.getElem?_set_ne e] at hy
    exact .inl ⟨y, hy, hm⟩
theorem effect_same (mv : Move p) (s : State p) : Effect mv s s := ⟨heard_same mv s, .inl rfl, .inl rfl⟩
theorem leaves_map' {Z α β : Type} {V : Z → Type} {P : β → Prop} (c : Prog Z V α) {f : α → β} (h : ∀ a, P (f a)) :
    Leaves P (f <$> c) := leaves_bind_all c h
theorem step_effect (ω : Coins p) (x : Proc p) (sid : Sid p) (mv : Move p) (s : State p) (hx : s.procs[mv.proc]? = some x) :
    Leaves (fun y => Effect mv s y.2.1) (step (Q := Empty) (R := fun _ => Unit) gyre H E plainHook ω mv.proc x sid mv s ()) := by
  have same := effect_same mv s
  have set : ∀ (x' : Proc p) (s' : State p), s'.procs = s.procs.set mv.proc x' → (s'.disk = s.disk ∨ ∃ n P, mv = .take n P) →
      (∀ m, Event.message m ∈ x'.view → Event.message m ∈ x.view ∨ mv = .message mv.proc m) → Effect mv s s' :=
    fun x' s' a b c => ⟨a ▸ heard_set hx x' c, b, .inl (by rw [a, List.length_set])⟩
  unfold step
  dsimp only
  generalize node gyre H E ω s sid x.party x.view = c
  obtain ⟨c, locked⟩ := c
  split
  · show Effect _ _ _
    split
    · exact same
    · exact set _ _ rfl (.inl rfl) fun _ h => .inl h
  · show Effect _ _ (Prod.fst (Prod.snd (ite _ _ _)))
    split <;> exact same
  · split
    · exact same
    · refine leaves_bind_all _ fun γ => ?_
      show Effect _ _ (ite _ _ _)
      split
      · exact set _ _ rfl (.inl rfl) (by simp +contextual)
      · exact set _ _ rfl (.inl rfl) fun _ h => .inl h
  split
  · exact same
  split
  · split
    · exact leaves_map' _ fun _ => same
    · exact same
  · show Effect _ _ (ite _ _ _)
    split
    · exact set _ _ rfl (.inl rfl) (by simp +contextual)
    · exact same
  · exact leaves_map' _ fun _ => set _ _ rfl (.inl rfl) (by simp +contextual)
  · exact same
  · show Effect _ _ (ite _ _ _)
    split
    · exact set _ _ rfl (.inl rfl) (by simp +contextual)
    · exact same
  · exact set _ _ rfl (.inl rfl) fun m h => by
      rcases List.mem_append.1 h with h | h
      · exact .inl h
      · obtain ⟨rfl⟩ := List.mem_singleton.1 h; exact .inr rfl
  · cases locked <;> exact same
  · cases locked <;> exact set _ _ rfl (.inl rfl) (by simp +contextual)
  · show Effect _ _ (ite _ _ _)
    split
    · split <;> exact set _ _ rfl (.inr ⟨_, _, rfl⟩) (by simp +contextual)
    · exact same
  · exact same
theorem answer_effect (ω : Coins p) (mv : Move p) (s : State p) :
    Leaves (fun y => Effect mv s y.2.1) (answer (Q := Empty) (R := fun _ => Unit) gyre H E plainHook ω mv (s, ())) := by
  have same := effect_same mv s
  have rest : (∀ n M, mv ≠ .deal n M) → Leaves (fun y => Effect mv s y.2.1) (match s.procs[mv.proc]? with
      | none => pure ([], s, ())
      | some x => x.members.elim (pure ([], s, ())) fun M =>
        step (Q := Empty) (R := fun _ => Unit) gyre H E plainHook ω mv.proc x (x.task, M) mv s ()) := fun _ => by
    split
    · exact same
    · rename_i x hx
      cases x.members
      · exact same
      · exact step_effect ω x _ mv s hx
  cases mv
  case hash => exact leaves_map' _ fun _ => same
  case pad =>
    simp only [answer]
    split
    · exact leaves_map' _ fun _ => same
    · exact same
  case start i t =>
    show Effect _ _ (ite _ _ _)
    refine ite_ind (P := Effect (.start i t) s) (fun _ => ?_) fun _ => same
    · refine ⟨fun n y hy m hm => .inl ⟨y, ?_, hm⟩, .inl rfl, .inr ⟨_, _, rfl⟩⟩
      rcases lt_or_ge n s.procs.length with h | h
      · rwa [List.getElem?_append_left h] at hy
      · rw [List.getElem?_append_right h] at hy
        obtain rfl := List.mem_singleton.1 (List.mem_of_getElem? hy)
        cases hm
  case deal n M =>
    simp only [answer]
    rcases hx : s.procs[(Move.deal n M).proc]? with _ | x
    · exact same
    · dsimp only
      split
      · exact leaves_bind_all _ fun _ => ⟨heard_set hx _ fun _ h => .inl h, .inl rfl, .inl (List.length_set ..)⟩
      · exact same
  all_goals
    have := rest (by simp)
    revert this
    simp only [answer]
    generalize s.procs[Move.proc _]? = o
    cases o <;> exact id
end Gyre.Engine.Scheme
