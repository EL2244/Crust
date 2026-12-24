import Small.TopHash
/-! Steps against Call.run. -/
open MlDsa MlDsa.Processor
namespace Small
open Lang

variable (c : Call) (O : Oracle)
def Call.runs (n : Nat) (s : State) : Events := c.run (m := Id) O n s
/-- One step of the machine under the oracle O, as in Call.run. -/
def Call.next (s : State) : Option (Events × State) :=
  match (c.P.shell.drop 1).idxOf? s.ip, c.I.hooks.lookup (s.ip - c.P.code) with
  | some k, _ => c.out (k + 1) s
  | none, some (d, k) => if c.ideal ∧ c.P.code ≤ s.ip then Id.run (c.hash (m := Id) O d k s).run else c.step s
  | none, none => c.step s
def sure : Next := fun s n l s' => n = 1 ∧ s.ip ≠ c.P.back ∧ c.next O s = some (l, s')
/-- N has the calls of the shell. -/
def Calls (N : Next) : Prop :=
  ∀ s k l s', 1 ≤ k ∧ k ≤ 2 → s.ip = c.P.shell.getD k 0 → c.out k s = some (l, s') → N s 1 l s'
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
theorem shell_at (h : c.Ready s0 ins) {k : Nat} (hk : 1 ≤ k ∧ k ≤ 2) :
    (c.P.shell.drop 1).idxOf? (c.P.shell.getD k 0) = some (k - 1) ∧ c.P.shell.getD k 0 ≠ c.P.back := by
  have n := h.outside.1
  match e : c.P.shell, h.lens.2.2 with
  | [a, x, y], _ =>
    rw [e] at n
    simp only [List.drop_one, List.tail_cons, List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil] at n
    have : k = 1 ∨ k = 2 := by omega
    obtain ⟨⟨h1, h2, -⟩, ⟨h3, -⟩, -⟩ := n
    rcases this with rfl | rfl <;> simp [List.idxOf?_cons, h3, Ne.symm h1, Ne.symm h2]
theorem in_code (h : c.Ready s0 ins) {pc : Nat} (ip : s.ip = c.P.code + pc) (hp : pc < c.I.bytes.length) :
    s.ip ≠ c.P.back ∧ (c.P.shell.drop 1).idxOf? s.ip = none := by
  have out : ∀ a ∈ c.P.back :: c.P.shell.drop 1, s.ip ≠ a := fun a ha e => by
    rcases h.outside.2 a ha with k | k | k | k <;> simp only at k <;> omega
  exact ⟨out _ List.mem_cons_self, List.idxOf?_eq_none_iff.2 fun k => out _ (List.mem_cons_of_mem _ k) rfl⟩
theorem covers_sure (h : c.Ready s0 ins) : Covers c (sure c O) := fun s pc l s' ip hp hk e => by
  obtain ⟨a, b⟩ := in_code h ip hp
  refine ⟨rfl, a, ?_⟩
  unfold Call.next
  rw [b]
  split
  · contradiction
  · rename_i e'
    split
    · rename_i k; rw [ip, Nat.add_sub_cancel_left, hk k.1] at e'; cases e'
    · exact e
  · exact e
theorem calls_of (h : c.Ready s0 ins) {N : Next} (hN : ∀ s l s', sure c O s 1 l s' → N s 1 l s') : Calls c N := fun s k l s' hk ip e => by
  obtain ⟨a, b⟩ := shell_at h hk
  rw [← ip] at a b
  exact hN _ _ _ ⟨rfl, b, by unfold Call.next; rw [a]; simpa [Nat.sub_add_cancel hk.1] using e⟩
/-- At a hook of an ideal run. -/
theorem hash_sure (h : c.Ready s0 ins) (hi : c.ideal = true) {pc k : Nat} {d : Dom} (ip : s.ip = c.P.code + pc)
    (hp : pc < c.I.bytes.length) (hk : c.I.hooks.lookup pc = some (d, k)) (e : Id.run (c.hash (m := Id) O d k s).run = some (l, s')) :
    sure c O s 1 l s' := by
  obtain ⟨a, b⟩ := in_code h ip hp
  refine ⟨rfl, a, ?_⟩
  unfold Call.next
  rw [b, show s.ip - c.P.code = pc by omega, hk]
  simp only [hi, true_and, show c.P.code ≤ s.ip by omega, if_true, e]
theorem runs_steps (h : Steps (sure c O) n s u s') (k : Nat) : c.runs O (n + k) s = u ++ c.runs O k s' := by
  induction h with
  | refl => simp
  | step a _ ih =>
    obtain ⟨rfl, a1, a2⟩ := a
    rw [Nat.add_assoc, Nat.add_comm 1, runs_succ, if_neg a1, a2]
    simp only [ih, List.append_assoc]

theorem both {α β : Type} {a x : α} {b y : β} (e : some (a, b) = some (x, y)) : a = x ∧ b = y := Prod.mk.inj (Option.some.inj e)
theorem guard_gives {p : Prop} [Decidable p] {u : Unit} (h : (guard p : Option Unit) = some u) : p :=
  Decidable.byContradiction fun n => by rw [show guard (f := Option) p = none from if_neg n] at h; cases h
theorem step_shaped (e : c.step s = some (l, s')) : ∃ w, l = [.leak w] := by
  simp only [Call.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at e
  obtain ⟨_, -, _, -, ⟨_, _⟩, -, _, -, e⟩ := e
  exact ⟨_, (both e).1.symm⟩
/-- The events of a call of the shell: a leak, then a reveal or a reply. -/
theorem out_shaped {k : Nat} (e : c.out k s = some (l, s')) : ∃ w x, l = [.leak w, x] ∧ ∀ d p o, x ≠ .hash d p o := by
  simp only [Call.out, Option.bind_eq_bind, Option.bind_eq_some_iff] at e
  obtain ⟨_, -, a, -, t, -, ⟨u, v⟩, -, e⟩ := e
  split at e
  · exact ⟨_, _, (both e).1.symm, nofun⟩
  · obtain ⟨b, -, e⟩ := Option.bind_eq_some_iff.1 e
    exact ⟨_, _, (both e).1.symm, nofun⟩
/-- The events of one step of the real code: a leak, then at most one event that is no hash. -/
theorem next_shaped (hi : c.ideal = false) (e : c.next O s = some (l, s')) :
    ∃ w, l = [.leak w] ∨ ∃ x, l = [.leak w, x] ∧ ∀ d p o, x ≠ .hash d p o := by
  unfold Call.next at e
  split at e
  · exact (out_shaped e).imp fun _ => .inr
  · rw [if_neg (by simp [hi])] at e; exact (step_shaped e).imp fun _ => .inl
  · exact (step_shaped e).imp fun _ => .inl
theorem replace_cons (G) (x : Ev) (t : Events) (ht : ∀ d p o, t.head? ≠ some (.hash d p o)) :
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
      obtain ⟨rfl, -, a2⟩ := a
      have := next_shaped hi a2
      refine ⟨by obtain ⟨w, rfl | ⟨_, rfl, -⟩⟩ := this <;> nofun, l ++ v, by rw [Nat.add_assoc, r, i2]; simp, ?_⟩
      obtain ⟨w, rfl | ⟨x, rfl, e⟩⟩ := this <;> simp only [List.append_assoc, List.cons_append, List.nil_append]
      · rw [replace_cons _ _ _ i1, i3]
      · rw [replace_cons _ _ (x :: _) fun d p o k => e d p o (Option.some.inj k), replace_cons _ _ _ i1, i3]
    · refine ⟨nofun, (G d w).map .leak ++ v, by rw [Nat.add_assoc, runs_steps a, i2, List.append_assoc], ?_⟩
      simp only [List.append_assoc, List.cons_append, List.nil_append, replace, i3]

end Small
