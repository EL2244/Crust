import NistP.Edge.Core
/-!
# Runs with more fuel and with a longer trace
-/
namespace NistP.Edge

theorem bind_run {α β : Type} (x : M α) (f : α → M β) (s : State) :
    (x >>= f) s = match x s with
      | none => none
      | some (.ok a, s') => f a s'
      | some (.error e, s') => some (.error e, s') := by
  show (ExceptT.bind x f) s = _
  simp only [ExceptT.bind, ExceptT.mk, bind, StateT.bind, Option.bind]
  rcases x s with _ | ⟨_ | _, _⟩ <;> simp [ExceptT.bindCont, pure, StateT.pure]

theorem pure_run {α : Type} (a : α) (s : State) : (pure a : M α) s = some (.ok a, s) := rfl
theorem throw_run {α : Type} (j : Jump) (s : State) : (throw j : M α) s = some (.error j, s) := rfl
theorem act_run {α : Type} (f : State → Option (α × State)) (s : State) :
    act f s = (f s).map fun r => (.ok r.1, r.2) := rfl
theorem tryCatch_run {α : Type} (x : M α) (h : Jump → M α) (s : State) :
    tryCatch x h s = match x s with
      | none => none
      | some (.ok a, s') => some (.ok a, s')
      | some (.error e, s') => h e s' := by
  show ExceptT.tryCatch x h s = _
  simp only [ExceptT.tryCatch, ExceptT.mk, bind, StateT.bind, Option.bind]
  rcases x s with _ | ⟨_ | _, _⟩ <;> simp [pure, StateT.pure]

/-- `y` does what `x` does, also from a state whose trace has `t` at its end. -/
def Sim {α : Type} (t : List Event) (x y : M α) : Prop :=
  ∀ v m s r v' m' s', x ⟨v, m, s⟩ = some (r, ⟨v', m', s'⟩) → y ⟨v, m, s ++ t⟩ = some (r, ⟨v', m', s' ++ t⟩)

namespace Sim
variable {t : List Event}

theorem pure' {α : Type} (a : α) : Sim t (pure a : M α) (pure a) := by
  intro v m s r v' m' s' h; simp only [pure_run, Option.some.injEq, Prod.mk.injEq, State.mk.injEq] at h ⊢
  obtain ⟨rfl, rfl, rfl, rfl⟩ := h; exact ⟨rfl, rfl, rfl, rfl⟩

theorem throw' {α : Type} (j : Jump) : Sim t (throw j : M α) (throw j) := by
  intro v m s r v' m' s' h; simp only [throw_run, Option.some.injEq, Prod.mk.injEq, State.mk.injEq] at h ⊢
  obtain ⟨rfl, rfl, rfl, rfl⟩ := h; exact ⟨rfl, rfl, rfl, rfl⟩

theorem bind' {α β : Type} {x y : M α} {f g : α → M β} (hx : Sim t x y) (hf : ∀ a, Sim t (f a) (g a)) :
    Sim t (x >>= f) (y >>= g) := by
  intro v m s r v' m' s' h
  rw [bind_run] at h ⊢
  rcases e : x ⟨v, m, s⟩ with _ | ⟨j | a, ⟨v1, m1, s1⟩⟩ <;> rw [e] at h
  · cases h
  · rw [hx _ _ _ _ _ _ _ e]
    simp only [Option.some.injEq, Prod.mk.injEq, State.mk.injEq] at h ⊢
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h; exact ⟨rfl, rfl, rfl, rfl⟩
  · rw [hx _ _ _ _ _ _ _ e]; exact hf a _ _ _ _ _ _ _ h

theorem tryCatch' {α : Type} {x y : M α} {f g : Jump → M α} (hx : Sim t x y) (hf : ∀ a, Sim t (f a) (g a)) :
    Sim t (tryCatch x f) (tryCatch y g) := by
  intro v m s r v' m' s' h
  rw [tryCatch_run] at h ⊢
  rcases e : x ⟨v, m, s⟩ with _ | ⟨j | a, ⟨v1, m1, s1⟩⟩ <;> rw [e] at h
  · cases h
  · rw [hx _ _ _ _ _ _ _ e]; exact hf j _ _ _ _ _ _ _ h
  · rw [hx _ _ _ _ _ _ _ e]
    simp only [Option.some.injEq, Prod.mk.injEq, State.mk.injEq] at h ⊢
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h; exact ⟨rfl, rfl, rfl, rfl⟩

/-- A step that adds to the trace what it adds whatever was there before. -/
def Local {α : Type} (f : State → Option (α × State)) : Prop :=
  ∀ v m s, f ⟨v, m, s⟩ = (f ⟨v, m, []⟩).map fun r => (r.1, ⟨r.2.vars, r.2.mem, r.2.seen ++ s⟩)

theorem act' {α : Type} {f : State → Option (α × State)} (hf : Local f) : Sim t (act f) (act f) := by
  intro v m s r v' m' s' h
  simp only [act_run] at h ⊢
  rw [hf] at h ⊢
  rcases e : f ⟨v, m, []⟩ with _ | ⟨a, ⟨v1, m1, s1⟩⟩ <;> rw [e] at h <;> simp only [Option.map] at h ⊢
  · cases h
  · simp only [Option.some.injEq, Prod.mk.injEq, State.mk.injEq] at h ⊢
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h; exact ⟨rfl, rfl, rfl, (List.append_assoc _ _ _).symm⟩

theorem stuck' {α : Type} : Sim t (stuck : M α) stuck := act' fun _ _ _ => rfl
theorem must' {α : Type} (o : Option α) : Sim t (must o) (must o) := act' fun _ _ _ => by cases o <;> rfl
theorem need' (c : Mem → Bool) : Sim t (need c) (need c) := act' fun _ m _ => by
  by_cases h : c m <;> simp [h]
theorem look' {α : Type} (f : Mem → α) : Sim t (look f) (look f) := act' fun _ _ _ => rfl
theorem see' (l : List Event) : Sim t (see l) (see l) := act' fun _ _ _ => by simp
theorem change' (f : Mem → Mem) : Sim t (change f) (change f) := act' fun _ _ _ => rfl
theorem assign' (x : Nat) (w : Val) : Sim t (assign x w) (assign x w) := act' fun v _ _ => by
  by_cases h : x < v.size <;> simp [h]
theorem birth' (n a : Nat) : Sim t (birth n a) (birth n a) := act' fun _ _ _ => rfl

theorem closing' {b : Nat} {w : Array Val → Array Val} {x y : M Val} (h : Sim t x y) :
    Sim t (closing b w x) (closing b w y) := by
  intro v m s r v' m' s' e
  simp only [closing] at e ⊢
  rcases ex : x ⟨v, m, s⟩ with _ | ⟨a, ⟨v1, m1, s1⟩⟩ <;> rw [ex] at e
  · cases e
  · rw [h _ _ _ _ _ _ _ ex]
    simp only [Option.map, Option.some.injEq, Prod.mk.injEq, State.mk.injEq] at e ⊢
    obtain ⟨rfl, rfl, rfl, rfl⟩ := e; exact ⟨rfl, rfl, rfl, rfl⟩

theorem turns' {x y : M Val} (h : Sim t x y) : ∀ {n k : Nat}, n ≤ k → Sim t (turns x n) (turns y k)
  | 0, _, _ => fun _ _ _ _ _ _ _ e => by cases e
  | n + 1, k + 1, hk => by
    simp only [turns]
    exact bind' (tryCatch' (bind' h fun _ => pure' _) fun j => by
        by_cases e : j = .brk <;> simp only [e, ite_true, ite_false] <;> first | exact pure' _ | exact throw' _)
      fun go => by cases go <;> simp only [Bool.false_eq_true, ite_true, ite_false] <;>
        first | exact pure' _ | exact turns' h (by omega)


theorem catching' {x y : M Val} {h : Jump → Option Val} (hx : Sim t x y) : Sim t (catching x h) (catching y h) :=
  tryCatch' hx fun j => by cases h j <;> first | exact throw' _ | exact pure' _

theorem ite' {α : Type} {P : Prop} [Decidable P] {x x' y y' : M α} (h1 : P → Sim t x x') (h2 : ¬P → Sim t y y') :
    Sim t (if P then x else y) (if P then x' else y') := by
  by_cases h : P
  · simp only [h, ite_true]; exact h1 h
  · simp only [h, ite_false]; exact h2 h

section
variable {c1 c2 : String → List Val → M Val} {n1 n2 : Nat}

/-- The steps of the proof below. -/
syntax "sim_step" : tactic
set_option hygiene false in
macro_rules
  | `(tactic| sim_step) => `(tactic| first
    | exact pure' _ | exact throw' _ | exact stuck' | exact must' _ | exact look' _ | exact see' _ | exact change' _
    | exact assign' _ _ | exact birth' _ _ | exact need' _ | exact hc _ _
    | apply bind' | apply tryCatch' | apply closing' | apply catching' | apply ite'
    | (show ∀ _, Sim _ _ _; intro x) | (cases x <;> (try dsimp only)))

mutual
theorem eval' (hc : ∀ f a, Sim t (c1 f a) (c2 f a)) (hn : n1 ≤ n2) : ∀ c : Code, Sim t (eval c1 n1 c) (eval c2 n2 c)
  | .unset | .num _ | .fn _ | .brk | .cont | .nil | .arg .. | .stop | .glob _ => by
    simp only [eval]; repeat (first | exact eval' hc hn _ | sim_step)
  | .get x => by simp only [eval]; exact act' fun v _ _ => by cases (v[x]?.filter (· != .unset)) <;> rfl
  | .set _ e => by simp only [eval]; repeat (first | exact eval' hc hn e | sim_step)
  | .bin _ _ a b => by simp only [eval]; repeat (first | exact eval' hc hn a | exact eval' hc hn b | sim_step)
  | .cast _ _ a | .load _ a | .alloca a | .ret a => by
    simp only [eval]; repeat (first | exact eval' hc hn a | sim_step)
  | .loop a b => by simp only [eval]; exact turns' (bind' (catching' (eval' hc hn a)) fun _ => eval' hc hn b) hn
  | .step _ _ a b | .narrow a b | .store _ a b | .seq a b => by
    simp only [eval]; repeat (first | exact eval' hc hn a | exact eval' hc hn b | sim_step)
  | .copy _ a b d | .fill a b d | .ite a b d => by
    simp only [eval]; repeat (first | exact eval' hc hn a | exact eval' hc hn b | exact eval' hc hn d | sim_step)
  | .apart a b d e => by
    simp only [eval]; repeat (first | exact eval' hc hn a | exact eval' hc hn b | exact eval' hc hn d | exact eval' hc hn e | sim_step)
  | .scope _ a _ b => by simp only [eval]; repeat (first | exact eval' hc hn a | exact eval' hc hn b | sim_step)
  | .call f a => by simp only [eval]; repeat (first | exact eval' hc hn f | exact evals' hc hn a | sim_step)

theorem evals' (hc : ∀ f a, Sim t (c1 f a) (c2 f a)) (hn : n1 ≤ n2) : ∀ c : Code, Sim t (evals c1 n1 c) (evals c2 n2 c)
  | .arg a r => by simp only [evals]; repeat (first | exact eval' hc hn a | exact evals' hc hn r | sim_step)
  | .nil => by simp only [evals]; exact pure' _
  | .unset | .num _ | .fn _ | .glob _ | .get _ | .set .. | .bin .. | .cast .. | .step .. | .narrow ..
  | .load .. | .store .. | .copy .. | .fill .. | .apart .. | .alloca _ | .scope .. | .seq .. | .ite ..
  | .loop .. | .brk | .cont | .ret _ | .call .. | .stop => by simp only [evals]; exact stuck'
end
end


theorem stuck_left {α : Type} (y : M α) : Sim t stuck y := by
  intro _ _ _ _ _ _ _ h; simp [stuck, act_run] at h

theorem run' {P : Program} {X : Outside} : ∀ {n k : Nat}, n ≤ k → ∀ f a, Sim t (run P X n f a) (run P X k f a)
  | 0, _, _, _, _ => by simp only [run]; exact stuck_left _
  | n + 1, k + 1, h, f, a => by
    simp only [run]
    cases e : P.funcs.lookup f with
    | none =>
      exact bind' (see' _) fun _ => act' fun _ m _ => by cases X f a m <;> rfl
    | some F =>
      refine bind' (see' _) fun _ => bind' (need' _) fun _ => bind' (act' fun _ _ _ => rfl) fun x => ?_
      obtain ⟨b, old⟩ := x
      exact closing' (tryCatch' (bind' (eval' (run' (by omega)) (by omega) _) fun _ => pure' _)
        fun j => by cases j <;> first | exact pure' _ | exact stuck')
  | _ + 1, 0, h, _, _ => absurd h (by omega)

end Sim

/-- The body of a function as it is run. -/
def body (P : Program) (X : Outside) (n : Nat) (F : Func) : M Val :=
  tryCatch (do let _ ← eval (run P X n) n F.body; pure Val.unset) fun
    | .ret v => pure v
    | _ => stuck

theorem run_none {P : Program} {X : Outside} {n : Nat} {f : String} {a : List Val} (e : P.funcs.lookup f = none)
    (v : Array Val) (m : Mem) (s : List Event) :
    run P X (n + 1) f a ⟨v, m, s⟩ = (X f a m).map fun r => (.ok r.1, ⟨v, r.2, .call f a :: s⟩) := by
  simp only [run, e, bind_run, see, act_run, Option.map]
  cases X f a m <;> rfl

theorem run_some {P : Program} {X : Outside} {n : Nat} {f : String} {a : List Val} {F : Func} (e : P.funcs.lookup f = some F)
    (v : Array Val) (m : Mem) (s : List Event) :
    run P X (n + 1) f a ⟨v, m, s⟩ =
      if a.length = F.params ∧ F.params ≤ F.vars then
        (body P X n F ⟨a.toArray ++ Array.replicate (F.vars - F.params) .unset, m, .call f [] :: s⟩).map fun r =>
          ((match r.1 with
            | .ok w => .ok (w.outlive m.size)
            | .error (.ret w) => .error (.ret (w.outlive m.size))
            | j => j), ⟨v, r.2.mem.shrink m.size, r.2.seen⟩)
      else none := by
  simp only [run, e, bind_run, see, need, act_run, Option.map, body]
  by_cases h : a.length = F.params ∧ F.params ≤ F.vars
  · simp only [h, beq_self_eq_true, decide_true, Bool.and_self, ite_true, closing, List.reverse_singleton,
      List.singleton_append, and_self]
    rfl
  · have : ¬ ((a.length == F.params && decide (F.params ≤ F.vars)) = true) := by simpa using h
    simp only [this, Bool.false_eq_true, ite_false, h]

end NistP.Edge
