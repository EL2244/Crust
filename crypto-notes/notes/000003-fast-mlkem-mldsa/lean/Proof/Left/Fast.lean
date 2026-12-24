import Proof.Left.Check
/-! # The checker in a form that the kernel runs faster, and in pieces -/
namespace PQ.Left
open NistP.Edge

/-- The value of an operation that does not change the state. -/
def valued (E : Env) (c : Code) (l : List V) (s : S) : Option V :=
  match act E c l s with
  | some (.ok [v], _) => some v
  | _ => none

/-- Expressions without calls, assignments and branches. -/
def value (E : Env) (s : S) (c : Code) : Option V :=
  match c with
  | .num n => some (.k n)
  | .get x => s.vars[x]?
  | .fn f => some (.fn f)
  | .glob _ => valued E c [] s
  | .cast _ _ a | .load _ a => (value E s a).bind fun x => valued E c [x] s
  | .bin _ _ a b | .step _ _ a b | .narrow a b => (value E s a).bind fun x => (value E s b).bind fun y => valued E c [x, y] s
  | _ => none

def quick (E : Env) (c : Code) (slow : Step) : Step := fun s =>
  match value E s c with
  | some v => some [(.ok [v], s)]
  | none => slow s

mutual
def fast (E : Env) (call : Calls) (c : Code) : Step :=
  match c with
  | .num _ | .fn _ | .glob _ | .get _ => quick E c (operate E c [])
  | .unset | .brk | .cont => operate E c []
  | .cast _ _ a | .load _ a => quick E c (operate E c [fast E call a])
  | .set _ a | .alloca a | .ret a => fun s => match value E s a with
    | some v => (act E c [v] s).map ([·])
    | none => operate E c [fast E call a] s
  | .bin _ _ a b | .step _ _ a b | .narrow a b => quick E c (operate E c [fast E call a, fast E call b])
  | .store _ a b => operate E c [fast E call a, fast E call b]
  | .copy _ a b d | .fill a b d => operate E c [fast E call a, fast E call b, fast E call d]
  | .apart a b d e => operate E c [fast E call a, fast E call b, fast E call d, fast E call e]
  | .seq a b => fun s => (fast E call a s).bind (andThen fun _ => fast E call b)
  | .ite x a b => fun s => match value E s x with
    | some v => branch v (fast E call a) (fast E call b) s
    | none => (fast E call x s).bind (andThen (one fun v => branch v (fast E call a) (fast E call b)))
  | .scope x n _ body => fun s => (fast E call n s).bind (andThen (one fun v s => match v with
      | .k n => let b := s.locs.length
        (fast E call body ⟨s.vars.set x (.ptr (.loc b) (some 0)), s.args, s.locs ++ [{ size := n, high := 0 }], s.facts.filter (Fact.older b)⟩).bind (close b)
      | _ => fail 19))
  | .loop body next => fun s =>
    (iterate E (fun s => (fast E call body s).bind (afterBody (fast E call next))) E.trips [s] [] []).map (·.2)
  | .call f a => fun s => (fast E call f s).bind (andThen (one fun f s => match f with
      | .fn f => (many (fasts E call a) s).bind (andThen (call f))
      | _ => fail 20))
  | .nil | .arg .. | .stop => fun _ => some []

def fasts (E : Env) (call : Calls) (c : Code) : List Step :=
  match c with
  | .arg a r => fast E call a :: fasts E call r
  | _ => []
end

variable {E : Env} {call : Calls}

theorem valued_eq {c l s v} (h : valued E c l s = some v) (k : ∀ r t, act E c l s = some (r, t) → t = s) : act E c l s = some (.ok [v], s) := by
  unfold valued at h
  split at h
  · rename_i e; cases h; rw [e, k _ _ e]
  · cases h

theorem value_exec {s} : ∀ {c v}, value E s c = some v → exec E call c s = some [(.ok [v], s)]
  | .num _, _, h | .fn _, _, h => by cases h; rfl
  | .get x, _, h => by simp only [value] at h; simp [exec, operate, many, andThen, act, h]
  | .glob g, _, h => by
    have := valued_eq h fun r t e => by simp only [act] at e; cases z : Nat.blt g E.data <;> rw [z] at e <;> cases e; rfl
    simp [exec, operate, many, andThen, this]
  | .cast f t a, _, h | .load _ a, _, h => by
    obtain ⟨x, p, h⟩ := Option.bind_eq_some_iff.1 h
    have := valued_eq h fun r t e => by cases e; rfl
    simp [exec, operate, many, andThen, one, value_exec p, this]
  | .bin o t a b, _, h => by
    obtain ⟨x, p, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨y, q, h⟩ := Option.bind_eq_some_iff.1 h
    have := valued_eq h fun r t e => by
      simp only [act] at e; split at e
      · obtain ⟨_, -, e⟩ := Option.map_eq_some_iff.1 e; cases e; rfl
      · cases e; rfl
    simp [exec, operate, many, andThen, one, value_exec p, value_exec q, this]
  | .step _ _ a b, _, h | .narrow a b, _, h => by
    obtain ⟨x, p, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨y, q, h⟩ := Option.bind_eq_some_iff.1 h
    have := valued_eq h fun r t e => by cases e; rfl
    simp [exec, operate, many, andThen, one, value_exec p, value_exec q, this]

theorem quick_eq {c} : quick E c (exec E call c) = exec E call c := funext fun s => by
  unfold quick; split
  · exact (value_exec ‹_›).symm
  · rfl

theorem fast_both (c : Code) : fast E call c = exec E call c ∧ fasts E call c = execs E call c := by
  induction c with
  | num | fn | glob | get => exact ⟨quick_eq (call := call), rfl⟩
  | unset | brk | cont | nil | stop => exact ⟨rfl, rfl⟩
  | arg a r i j => exact ⟨rfl, by simp only [fasts, execs, i.1, j.2]⟩
  | cast _ _ a i | load _ a i => exact ⟨by simp only [fast, i.1]; exact quick_eq, rfl⟩
  | set _ a i | alloca a i | ret a i =>
    refine ⟨funext fun s => ?_, rfl⟩
    simp only [fast, i.1]; split
    · simp only [exec, operate, many, andThen, one, value_exec (call := call) ‹_›, Option.bind_some, Option.map_some, List.append_nil]
      cases act .. <;> rfl
    · simp only [exec]
  | bin _ _ a b i j | step _ _ a b i j | narrow a b i j => exact ⟨by simp only [fast, i.1, j.1]; exact quick_eq, rfl⟩
  | store _ a b i j | seq a b i j | loop a b i j => exact ⟨by simp only [fast, exec, i.1, j.1], rfl⟩
  | scope _ a _ b i j => exact ⟨by simp only [fast, exec, i.1, j.1]; rfl, rfl⟩
  | copy _ a b d i j k | fill a b d i j k => exact ⟨by simp only [fast, exec, i.1, j.1, k.1], rfl⟩
  | apart a b d e i j k l => exact ⟨by simp only [fast, exec, i.1, j.1, k.1, l.1], rfl⟩
  | ite x a b i j k =>
    refine ⟨funext fun s => ?_, rfl⟩
    simp only [fast, i.1, j.1, k.1]; split
    · simp only [exec, andThen, one, value_exec (call := call) ‹_›, Option.bind_some, Option.map_some, List.append_nil]
      cases branch .. <;> simp
    · simp only [exec]
  | call f a i j => exact ⟨by simp only [fast, exec, i.1, j.2]; rfl, rfl⟩

theorem fast_eq (c : Code) : fast E call c = exec E call c := (fast_both c).1

deriving instance DecidableEq for S

/-- A call whose results have been computed separately. -/
structure Piece where
  g : Nat
  a : List V
  s : S
  outs : Outs

def recall (g : Nat) (a : List V) (s : S) : List Piece → Option Outs
  | [] => none
  | d :: l => bif Nat.beq d.g g && decide (d.a = a) && decide (d.s = s) then some d.outs else recall g a s l

def body (E : Env) (call : Calls) (g : Nat) (F : Func) (a : List V) (s : S) : Option Outs :=
  (each (fun a => fast E call F.body { s with vars := a ++ List.replicate (F.vars - F.params) .low })
    (bif E.readers.elem g then variants a a else [a])).map fun l => merge (back s.vars s.locs.length l)

def callsWith (E : Env) (done : List Piece) : List (Nat × Func) → Calls
  | [], f, a, s => calls E [] f a s
  | (g, F) :: r, f, a, s => bif Nat.beq (key f) g then
      match recall g a s done with
      | some o => some o
      | none => body E (callsWith E done r) g F a s
    else callsWith E done r f a s

/-- The results of the call are those of the checker. -/
def Piece.check (E : Env) (d : Piece) : List (Nat × Func) → Bool
  | [] => true
  | (g, F) :: r => (!Nat.beq d.g g || decide (body E (callsWith E [] r) g F d.a d.s = some d.outs)) && d.check E r

theorem body_eq {g F r f a s} (h : Nat.beq (key f) g = true) : body E (calls E r) g F a s = calls E ((g, F) :: r) f a s := by
  simp only [body, calls, h, Bool.cond_true, fast_eq]

theorem recall_mem {g a s o} : ∀ {l}, recall g a s l = some o → ∃ d ∈ l, d.g = g ∧ d.a = a ∧ d.s = s ∧ d.outs = o
  | d :: l, h => by
    rw [recall] at h
    cases z : Nat.beq d.g g && decide (d.a = a) && decide (d.s = s) <;> rw [z] at h
    · exact let ⟨x, m, k⟩ := recall_mem h; ⟨x, List.mem_cons_of_mem _ m, k⟩
    · simp only [Bool.and_eq_true, Nat.beq_eq, decide_eq_true_eq] at z
      exact ⟨d, List.mem_cons_self .., z.1.1, z.1.2, z.2, Option.some.inj h⟩

theorem callsWith_eq {done : List Piece} : ∀ {fs}, (∀ d ∈ done, d.check E fs = true) → callsWith E done fs = calls E fs := by
  suffices ∀ {done : List Piece} {fs}, (∀ d ∈ done, d.check E fs = true) → (done ≠ [] → ∀ r, callsWith E [] r = calls E r) → callsWith E done fs = calls E fs from
    fun {_} h => this h fun _ _ => this nofun fun n => absurd rfl n
  intro done fs h base
  induction fs with
  | nil => rfl
  | cons e r ih =>
    obtain ⟨g, F⟩ := e
    have ih := ih fun d m => (Bool.and_eq_true_iff.1 (h d m)).2
    funext f a s
    rw [callsWith, ih]
    cases z : Nat.beq (key f) g
    · simp only [calls, z, Bool.cond_false]
    · rw [Bool.cond_true, ← body_eq z]
      split
      · obtain ⟨d, m, rfl, rfl, rfl, rfl⟩ := recall_mem ‹_›
        have := (Bool.and_eq_true_iff.1 (h d m)).1
        simp only [Nat.beq_refl, Bool.not_true, Bool.false_or, decide_eq_true_eq, base (List.ne_nil_of_mem m)] at this
        exact this.symm
      · rfl

end PQ.Left
