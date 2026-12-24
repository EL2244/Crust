import Aggregate.Circuit.Statement.Fidelity.Walk

open Classical Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot

namespace Aggregate.Iop.Fidelity.Walk

open Aggregate.Iop.Fidelity.Transcript

variable {K R : Type}

section
variable [Fintype K] [Nonempty K] {S T' Row : Type}

theorem Follows.bind {p : Prot S} {f : S → Prot T'} {ss ts : List (Step K)} (h : Follows p ss)
    (hf : ∀ s, Follows (f s) ts) : Follows (p.bind f) (ss ++ ts) := by
  induction h with
  | refuse => exact .refuse _
  | ret s => exact hf s
  | skip ops _ ih => exact .skip ops ih
  | more n _ ih => exact .more n ih
  | msg ops dec _ ih => exact .msg ops dec ih
  | draw now later dec hl _ ih => exact .draw now later dec hl ih

theorem Follows.map {p : Prot S} {ss : List (Step K)} (f : S → T') (h : Follows p ss) :
    Follows (p.map f) ss := by
  have := h.bind (f := fun s => Prot.ret (f s)) (ts := []) fun s => .ret _
  simpa [Prot.map] using this

theorem Follows.check {p : Prot S} {ss : List (Step K)} (b : Prop) [Decidable b]
    (h : b → Follows p ss) : Follows (Prot.check b p) ss := by
  unfold Prot.check; split
  · exact h ‹_›
  · exact .refuse _

theorem Follows.congr {p p' : Prot S} {ss ss' : List (Step K)} (h : Follows p ss) (hp : p = p')
    (hs : ss = ss') : Follows p' ss' := hp ▸ hs ▸ h

theorem Follows.after {p : Prot S} {f : S → Iop Row T'} {ss ts : List (Step K)} (h : Follows p ss)
    (hf : ∀ s, FollowsQ (f s) ts) : FollowsQ (Iop.after p f) (ss ++ ts) := by
  induction h with
  | refuse => exact .refuse _
  | ret s => exact hf s
  | skip ops _ ih => exact .skip ops ih
  | more n _ ih => exact .more n ih
  | msg ops dec _ ih => exact .msg ops dec ih
  | draw now later dec hl _ ih => exact .draw now later dec hl ih

end

variable [Field K] [Field R] [Algebra K R] {X : Model K R} {S T' Row : Type}

theorem Runs.bind {p : Prot S} {f : S → Prot T'} {ss ts m a m₁ b m₂}
    (h : Runs X p ss m a m₁) (h' : Runs X (f a) ts m₁ b m₂) : Runs X (p.bind f) (ss ++ ts) m b m₂ := by
  induction h with
  | ret => exact h'
  | skip ws hl _ ih => exact .skip ws hl (ih h')
  | more hs _ ih => exact .more hs (ih h')
  | msg ws hl _ ih => exact .msg ws hl (ih h')
  | draw hs _ ih => exact .draw hs (ih h')

theorem Runs.map {p : Prot S} {ss m a m'} (f : S → T') (h : Runs X p ss m a m') :
    Runs X (p.map f) ss m (f a) m' := by
  have := h.bind (f := fun s => Prot.ret (f s)) (ts := []) (.ret _ _)
  simpa [Prot.map] using this

theorem Runs.after {e : Trees K Row} {p : Prot S} {f : S → Iop Row T'} {ss ts m a m₁ b m₂}
    (h : Runs X p ss m a m₁) (h' : RunsQ X e (f a) ts m₁ b m₂) :
    RunsQ X e (Iop.after p f) (ss ++ ts) m b m₂ := by
  induction h with
  | ret => exact h'
  | skip ws hl _ ih => exact .skip ws hl (ih h')
  | more hs _ ih => exact .more hs (ih h')
  | msg ws hl _ ih => exact .msg ws hl (ih h')
  | draw hs _ ih => exact .draw hs (ih h')

theorem Runs.check {b : Prop} [Decidable b] {p : Prot S} {ss m s m'} (hb : b)
    (h : Runs X p ss m s m') : Runs X (Prot.check b p) ss m s m' := by
  rwa [Prot.check, if_pos hb]

theorem RunsQ.congr {e : Trees K Row} {p p' : Iop Row S} {ss ss' m m₀ s s' m' m₁}
    (h : RunsQ X e p ss m s m') (hp : p = p') (hs : ss = ss') (hm : m = m₀) (ho : s = s')
    (hm' : m' = m₁) : RunsQ X e p' ss' m₀ s' m₁ := by
  subst hp hs hm ho hm'; exact h

theorem RunsQ.boundary {e : Trees K Row} {p : Iop Row S} {ss m s m'}
    (h : RunsQ X e p ss (m.boundary X) s m') : RunsQ X e p (.skip [.boundary] :: ss) m s m' :=
  .skip [] rfl h

@[simp] theorem ahead_nil (m : Mach K) : ahead X [] m = [] := rfl

theorem squeezes_cons {n l m ws m₁ vs m₂} (h : Mach.squeeze X m n = some (ws, m₁))
    (h' : squeezes X l m₁ = some (vs, m₂)) : squeezes X (n :: l) m = some (ws ++ vs, m₂) := by
  simp [squeezes, h, h']

theorem squeezes_one {n m ws m₁} (h : Mach.squeeze X m n = some (ws, m₁)) :
    squeezes X [n] m = some (ws, m₁) := by simp [squeezes, h]

theorem squeezes_append {l l' m ws m₁ vs m₂} (h : squeezes X l m = some (ws, m₁))
    (h' : squeezes X l' m₁ = some (vs, m₂)) : squeezes X (l ++ l') m = some (ws ++ vs, m₂) := by
  induction l generalizing m ws with
  | nil => simp only [squeezes, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; simpa using h'
  | cons n l ih =>
    simp only [squeezes, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨a, ha, b, hb, rfl, rfl⟩ := h
    rw [List.cons_append, List.append_assoc]
    exact squeezes_cons ha (ih hb)

theorem ahead_eq {l m ws m₁} (h : squeezes X l m = some (ws, m₁)) : ahead X l m = ws := by
  simp [ahead, h]

theorem ahead_one {n m ws m₁} (h : Mach.squeeze X m n = some (ws, m₁)) : ahead X [n] m = ws :=
  ahead_eq (squeezes_one h)

@[simp] theorem lens_nil : lens [] = 0 := rfl
@[simp] theorem lens_cons (o : Op) (os : List Op) : lens (o :: os) = o.len + lens os := by simp [lens]

@[simp] theorem absorbs_nil (m : Mach K) (ws : List K) : absorbs X [] m ws = m := rfl

theorem absorbs_cons {o : Op} {os m ws vs} (h : ws.length = o.len) :
    absorbs X (o :: os) m (ws ++ vs) = absorbs X os (o.run X m ws) vs := by
  rw [absorbs, ← h, List.take_left, List.drop_left]

theorem absorbs_one {o : Op} {m ws} (h : ws.length = o.len) : absorbs X [o] m ws = o.run X m ws := by
  simpa using absorbs_cons (X := X) (os := []) (m := m) (vs := []) h

@[simp] theorem absorbs_boundary (os : List Op) (m : Mach K) (ws : List K) :
    absorbs X (.boundary :: os) m ws = absorbs X os (m.boundary X) ws := rfl

theorem absorbs_word (m : Mach K) (w : K) : absorbs X [.k 1] m [w] = m.absorb X w := rfl

def limbMajor (n : ℕ) (w : ℕ → ℕ → K) : List K := (List.range (4 * n)).map fun p => w (p / n) (p % n)

omit [Field K] in
@[simp] theorem length_limbMajor (n : ℕ) (w : ℕ → ℕ → K) : (limbMajor n w).length = 4 * n := by
  simp [limbMajor]

theorem limbMajor_getD {n l i : ℕ} (w : ℕ → ℕ → K) (hl : l < 4) (hi : i < n) :
    (limbMajor n w).getD (n * l + i) 0 = w l i := by
  have h : n * l + i < 4 * n := by nlinarith
  have hn : 0 < n := by omega
  rw [List.getD_eq_getElem _ _ (by simpa using h)]
  simp [limbMajor, Nat.mul_add_div hn, Nat.div_eq_of_lt hi, Nat.mod_eq_of_lt hi]

theorem absorbs_list (m : Mach K) (n : ℕ) (w : ℕ → ℕ → K) :
    absorbs X [.list n] m (limbMajor n w) = m.list X n w := by
  rw [absorbs_one (by simp [Op.len])]
  simp only [Op.run, Mach.list]
  refine List.foldl_ext _ _ _ fun m l hl => List.foldl_ext _ _ _ fun m b _ => ?_
  congr 2
  refine List.map_congr_left fun i hi => limbMajor_getD w (List.mem_range.1 hl) ?_
  have := List.mem_range'_1.1 hi
  omega

end Aggregate.Iop.Fidelity.Walk
