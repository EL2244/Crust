import Small.TopDone
import Small.TopHash
/-! Steps against Call.run. -/
namespace Small
open Threshold Threshold.Processor
open Lang

variable (c : Call) (O : Oracle)
def Call.runs (n : Nat) (s : State) : Events := c.run (m := Id) O n s
/-- One step of the machine under the oracle O, as in Call.run. -/
def Call.next (s : State) : Option (Events × State) :=
  match (c.P.caller.drop 1).idxOf? s.ip, c.I.hooks.lookup (s.ip - c.P.code) with
  | some k, _ => c.out (k + 1) s
  | none, some (d, k) => if c.ideal ∧ c.P.code ≤ s.ip then Id.run (c.hash (m := Id) O d k s).run else c.step s
  | none, none => c.step s
def Call.commits (s : State) : Prop := ∃ k, (c.P.caller.drop 1).idxOf? s.ip = some k ∧ k ≠ 1 ∧ k ≠ 2
def Call.failing (s : State) : Prop := c.commits s ∧ c.durable s.done = false
/-- A step other than a commit that fails. -/
def sure : Next := fun s n l s' => n = 1 ∧ s.ip ≠ c.P.back ∧ c.next O s = some (l, s') ∧ ¬c.failing s
/-- A commit that fails, and then steps of N that show G of the last value of sp. -/
def fails (N : Next) (G : Nat → List (List Nat)) : Next := fun s n l s' =>
  s.ip ≠ c.P.back ∧ c.failing s ∧ ∃ x t k, c.next O s = some ([.leak x], t) ∧ Steps N k t ((G (s'.reg c.T.sp)).map .leak) s' ∧
    n = k + 1 ∧ l = .leak x :: (G (s'.reg c.T.sp)).map .leak
/-- N has the calls of the calling program but for a commit that fails; F has this, with what follows. -/
structure Calls (N F : Next) (G : Nat → List (List Nat)) : Prop where
  out : ∀ s k l s', 1 ≤ k ∧ k ≤ 3 → s.ip = c.P.caller.getD k 0 → c.out k s = some (l, s') → (k = 1 → c.durable s.done = true) → N s 1 l s'
  fail : ∀ s x t n s', s.ip = c.P.caller.getD 1 0 → c.durable s.done = false → c.out 1 s = some ([.leak x], t) →
    Steps N n t ((G (s'.reg c.T.sp)).map .leak) s' → F s (n + 1) (.leak x :: (G (s'.reg c.T.sp)).map .leak) s'
/-- The steps of the real code c, with a call of a hash function as one step that has the events of the oracle. -/
def lumped (G : Dom → List Nat → List (List Nat)) : Next := fun s n l s' =>
  sure c O s n l s' ∨ ∃ w d p o, l = [.leak w, .hash d p o] ∧ Steps (sure c O) n s ((G d w).map .leak) s'
variable {c O} {s0 s s' : State} {ins : List Bytes} {n : Nat} {u l : Events}
theorem runs_succ (k : Nat) (s : State) : c.runs O (k + 1) s =
    if s.ip = c.P.back then c.last s else match c.next O s with | some (l, t) => l ++ c.runs O k t | none => [.fault] := by
  unfold Call.runs Call.next
  rw [Call.run]
  split
  · rfl
  · split
    · rename_i e; simp only [e]; rfl
    · rename_i e e'; simp only [e, e']; split <;> rfl
    · rename_i e e'; simp only [e, e']; rfl
theorem caller_at (h : c.Ready s0 ins) {k : Nat} (hk : 1 ≤ k ∧ k ≤ 3) :
    (c.P.caller.drop 1).idxOf? (c.P.caller.getD k 0) = some (k - 1) ∧ c.P.caller.getD k 0 ≠ c.P.back := by
  have n := h.outside.1
  match e : c.P.caller, h.lens.2.2 with
  | [a, b, x, y], _ =>
    rw [e] at n
    simp only [List.drop_one, List.tail_cons, List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil] at n
    have : k = 1 ∨ k = 2 ∨ k = 3 := by omega
    obtain ⟨⟨h1, h2, h3, -⟩, ⟨h5, h6, -⟩, ⟨h8, -⟩, -⟩ := n
    rcases this with rfl | rfl | rfl <;> simp [List.idxOf?_cons, h5, h6, h8, Ne.symm h1, Ne.symm h2, Ne.symm h3]
theorem in_code (h : c.Ready s0 ins) {pc : Nat} (ip : s.ip = c.P.code + pc) (hp : pc < c.I.bytes.length) :
    s.ip ≠ c.P.back ∧ (c.P.caller.drop 1).idxOf? s.ip = none := by
  have out : ∀ a ∈ c.P.back :: c.P.caller.drop 1, s.ip ≠ a := fun a ha e => by
    rcases h.outside.2 a ha with k | k | k | k <;> simp only at k <;> omega
  exact ⟨out _ List.mem_cons_self, List.idxOf?_eq_none_iff.2 fun k => out _ (List.mem_cons_of_mem _ k) rfl⟩
theorem covers_sure (h : c.Ready s0 ins) : Covers c (sure c O) := fun s pc l s' ip hp hk e => by
  obtain ⟨a, b⟩ := in_code h ip hp
  refine ⟨rfl, a, ?_, fun ⟨⟨_, f, _⟩, _⟩ => by rw [f] at b; cases b⟩
  unfold Call.next
  rw [b]
  split
  · contradiction
  · rename_i e'
    split
    · rename_i k; rw [ip, Nat.add_sub_cancel_left, hk k.1] at e'; cases e'
    · exact e
  · exact e
theorem calls_of (h : c.Ready s0 ins) {N : Next} (hN : ∀ s l s', sure c O s 1 l s' → N s 1 l s') (G) :
    Calls c N (fails c O N G) G := by
  refine ⟨fun s k l s' hk ip e d => hN _ _ _ ?_, fun s x t n s' ip d e st => ?_⟩
  · obtain ⟨a, b⟩ := caller_at h hk
    rw [← ip] at a b
    refine ⟨rfl, b, by unfold Call.next; rw [a]; simpa [Nat.sub_add_cancel hk.1] using e, fun ⟨⟨j, f, g⟩, f'⟩ => ?_⟩
    have : k = 1 := by have := a.symm.trans f; simp at this; omega
    rw [d this] at f'; cases f'
  · obtain ⟨a, b⟩ := caller_at h (k := 1) (by omega)
    rw [← ip] at a b
    exact ⟨b, ⟨⟨0, a, by omega⟩, d⟩, x, t, n, by unfold Call.next; rw [a]; exact e, st, rfl, rfl⟩
/-- At a hook of an ideal run. -/
theorem hash_sure (h : c.Ready s0 ins) (hi : c.ideal = true) {pc k : Nat} {d : Dom} (ip : s.ip = c.P.code + pc)
    (hp : pc < c.I.bytes.length) (hk : c.I.hooks.lookup pc = some (d, k)) (e : Id.run (c.hash (m := Id) O d k s).run = some (l, s')) :
    sure c O s 1 l s' := by
  obtain ⟨a, b⟩ := in_code h ip hp
  refine ⟨rfl, a, ?_, fun ⟨⟨_, f, _⟩, _⟩ => by rw [f] at b; cases b⟩
  unfold Call.next
  rw [b, show s.ip - c.P.code = pc by omega, hk]
  simp only [hi, true_and, show c.P.code ≤ s.ip by omega, if_true, e]
theorem runs_steps (h : Steps (sure c O) n s u s') (k : Nat) : c.runs O (n + k) s = u ++ c.runs O k s' := by
  induction h with
  | refl => simp
  | step a _ ih =>
    obtain ⟨rfl, a1, a2, -⟩ := a
    rw [Nat.add_assoc, Nat.add_comm 1, runs_succ, if_neg a1, a2]
    simp only [ih, List.append_assoc]

/-- The events of one step: a leak, then at most one other event; a commit counts. -/
def Shaped (c : Call) (s : State) (l : Events) (s' : State) : Prop :=
  ∃ w, ((l = [.leak w] ∨ (∃ x, l = [.leak w, .reveal x]) ∨ (∃ a b, l = [.leak w, .reply a b]) ∨
      c.ideal = true ∧ ∃ d p o, l = [.leak w, .hash d p o]) ∧ s'.done = s.done ∧ ¬c.commits s) ∨
    c.commits s ∧ s'.done = s.done + 1 ∧
      if c.durable s.done then ∃ x, l = [.leak w, .commit x] else l = [.leak w]
theorem step_shaped (e : c.step s = some (l, s')) : (∃ w, l = [.leak w]) ∧ s'.done = s.done := by
  simp only [Call.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at e
  obtain ⟨_, -, _, -, ⟨_, _⟩, e', _, -, e⟩ := e
  rw [← (both e).1, ← (both e).2]; exact ⟨⟨_, rfl⟩, (run_done e' :)⟩
theorem hash_shaped {d : Dom} {k : Nat} (e : Id.run (c.hash (m := Id) O d k s).run = some (l, s')) :
    ∃ w p o, l = [.leak w, .hash d p o] ∧ s'.done = s.done := by
  simp only [hash_eq, Option.bind_eq_bind, Option.bind_eq_some_iff] at e
  obtain ⟨_, -, _, -, t, e', e⟩ := e
  rw [← (both e).1, ← (both e).2]; exact ⟨_, _, _, rfl, (leave_done e' :)⟩
theorem next_shaped (e : c.next O s = some (l, s')) : Shaped c s l s' := by
  unfold Call.next at e
  split at e
  · rename_i k hk
    have no : k = 1 ∨ k = 2 → ¬c.commits s := fun h ⟨j, a, b⟩ => by rw [hk] at a; cases a; omega
    simp only [Call.out, Option.bind_eq_bind, Option.bind_eq_some_iff] at e
    obtain ⟨_, -, a, -, t, e1, ⟨u, v⟩, -, e⟩ := e
    have d := leave_done e1
    split at e
    · rw [← (both e).1, ← (both e).2]; exact ⟨_, .inl ⟨.inr (.inl ⟨_, rfl⟩), d, no (by omega)⟩⟩
    obtain ⟨b, -, e⟩ := Option.bind_eq_some_iff.1 e
    split at e <;> rw [← (both e).1, ← (both e).2]
    · exact ⟨_, .inl ⟨.inr (.inr (.inl ⟨_, _, rfl⟩)), d, no (by omega)⟩⟩
    · refine ⟨s.ip :: u :: v :: s.r.toList, .inr ⟨⟨k, hk, by omega⟩, rfl, ?_⟩⟩
      split
      · exact ⟨_, rfl⟩
      · rfl
  all_goals rename_i hk _; have no : ¬c.commits s := fun ⟨j, a, b⟩ => by rw [hk] at a; cases a
  · split at e
    · rename_i hi
      obtain ⟨w, p, o, rfl, d⟩ := hash_shaped e
      exact ⟨w, .inl ⟨.inr (.inr (.inr ⟨hi.1, _, _, _, rfl⟩)), d, no⟩⟩
    · obtain ⟨⟨w, rfl⟩, d⟩ := step_shaped e; exact ⟨w, .inl ⟨.inl rfl, d, no⟩⟩
  · obtain ⟨⟨w, rfl⟩, d⟩ := step_shaped e; exact ⟨w, .inl ⟨.inl rfl, d, no⟩⟩
theorem replace_cons (G) (x : Ev Store) (t : Events) (ht : ∀ d p o, t.head? ≠ some (.hash d p o)) :
    replace G (x :: t) = x :: replace G t := by
  rw [replace]
  rintro l d p o t' - rfl
  exact ht d p o rfl
theorem runs_lumped (hi : c.ideal = false) {G} (h : Steps (lumped c O G) n s u s') (k : Nat) (t : Events)
    (ht : ∀ d p o, t.head? ≠ some (.hash d p o)) :
    (∀ d p o, (u ++ t).head? ≠ some (.hash d p o)) ∧
    ∃ v, c.runs O (n + k) s = v ++ c.runs O k s' ∧ replace G (u ++ t) = v ++ replace G t := by
  induction h with
  | refl => exact ⟨ht, [], by simp, rfl⟩
  | @step _ _ _ l _ _ _ a _ ih =>
    obtain ⟨i1, v, i2, i3⟩ := ih
    rcases a with a | ⟨w, d, p, o, rfl, a⟩
    · have r := runs_steps (Steps.step a (.refl _))
      obtain ⟨rfl, -, a2, -⟩ := a
      have : ∃ w, l = [.leak w] ∨ ∃ x, l = [.leak w, x] ∧ ∀ d p o, x ≠ .hash d p o := by
        obtain ⟨w, ⟨rfl | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨e, -⟩, -⟩ | ⟨-, -, e⟩⟩ := next_shaped a2
        · exact ⟨w, .inl rfl⟩
        · exact ⟨w, .inr ⟨_, rfl, nofun⟩⟩
        · exact ⟨w, .inr ⟨_, rfl, nofun⟩⟩
        · rw [hi] at e; cases e
        · split at e
          · obtain ⟨_, rfl⟩ := e; exact ⟨w, .inr ⟨_, rfl, nofun⟩⟩
          · exact ⟨w, .inl e⟩
      refine ⟨by obtain ⟨w, rfl | ⟨_, rfl, -⟩⟩ := this <;> nofun, l ++ v, by rw [Nat.add_assoc, r, i2]; simp, ?_⟩
      obtain ⟨w, rfl | ⟨x, rfl, e⟩⟩ := this <;> simp only [List.append_assoc, List.cons_append, List.nil_append]
      · rw [replace_cons _ _ _ i1, i3]
      · rw [replace_cons _ _ (x :: _) fun d p o k => e d p o (Option.some.inj k), replace_cons _ _ _ i1, i3]
    · refine ⟨nofun, (G d w).map .leak ++ v, by rw [Nat.add_assoc, runs_steps a, i2, List.append_assoc], ?_⟩
      simp only [List.append_assoc, List.cons_append, List.nil_append, replace, i3]

end Small
