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
  | .cast _ _ a | .span a | .toInt a | .toPtr a | .load _ a | .probe _ a | .alloca a | .ret a => by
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
  | .unset | .num _ | .fn _ | .glob _ | .get _ | .set .. | .bin .. | .cast .. | .step .. | .narrow .. | .span _ | .toInt _
  | .toPtr _ | .load .. | .store .. | .probe .. | .copy .. | .fill .. | .apart .. | .alloca _ | .scope .. | .seq .. | .ite ..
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

/-! ## The bounded runs and the meaning agree -/

namespace Sim
variable {P : Program} {X : Outside} {c : String → List Val → M Val} {n : Nat}

theorem turns_means {a b : Code} {x : M Val}
    (h : Sim [] x (do let _ ← catching (means P X a) (fun j => if j = .cont then some .unset else none); means P X b)) :
    ∀ k, Sim [] (turns x k) (means P X (.loop a b))
  | 0 => stuck_left _
  | k + 1 => by
    rw [means]; simp only [turns]
    exact bind' (tryCatch' (bind' h fun _ => pure' _) fun j => by
        by_cases e : j = .brk <;> simp only [e, ite_true, ite_false] <;> first | exact pure' _ | exact throw' _)
      fun go => by cases go <;> simp only [Bool.false_eq_true, ite_true, ite_false] <;>
        first | exact pure' _ | exact turns_means h k

mutual
theorem eval_means (hc : ∀ f a, Sim [] (c f a) (means.call P X f a)) : ∀ e : Code, Sim [] (eval c n e) (means P X e)
  | .unset | .num _ | .fn _ | .brk | .cont | .nil | .arg .. | .stop | .glob _ => by
    rw [means]; simp only [eval]; repeat sim_step
  | .get x => by rw [means]; simp only [eval]; exact act' fun v _ _ => by cases (v[x]?.filter (· != .unset)) <;> rfl
  | .set _ a | .cast _ _ a | .span a | .toInt a | .toPtr a | .load _ a | .probe _ a | .alloca a | .ret a => by
    rw [means]; simp only [eval]; repeat (first | exact eval_means hc a | sim_step)
  | .loop a b => by simp only [eval]; exact turns_means (bind' (catching' (eval_means hc a)) fun _ => eval_means hc b) n
  | .bin _ _ a b | .step _ _ a b | .narrow a b | .store _ a b | .seq a b | .scope _ a _ b => by
    rw [means]; simp only [eval]; repeat (first | exact eval_means hc a | exact eval_means hc b | sim_step)
  | .copy _ a b d | .fill a b d | .ite a b d => by
    rw [means]; simp only [eval]; repeat (first | exact eval_means hc a | exact eval_means hc b | exact eval_means hc d | sim_step)
  | .apart a b d e => by
    rw [means]; simp only [eval]
    repeat (first | exact eval_means hc a | exact eval_means hc b | exact eval_means hc d | exact eval_means hc e | sim_step)
  | .call f a => by rw [means]; simp only [eval]; repeat (first | exact eval_means hc f | exact evals_means hc a | sim_step)

theorem evals_means (hc : ∀ f a, Sim [] (c f a) (means.call P X f a)) : ∀ e : Code, Sim [] (evals c n e) (means.args P X e)
  | .arg a r => by rw [means.args]; simp only [evals]; repeat (first | exact eval_means hc a | exact evals_means hc r | sim_step)
  | .nil => by rw [means.args]; simp only [evals]; exact pure' _
  | .unset | .num _ | .fn _ | .glob _ | .get _ | .set .. | .bin .. | .cast .. | .step .. | .narrow .. | .span _ | .toInt _
  | .toPtr _ | .load .. | .store .. | .probe .. | .copy .. | .fill .. | .apart .. | .alloca _ | .scope .. | .seq .. | .ite ..
  | .loop .. | .brk | .cont | .ret _ | .call .. | .stop => by simp only [evals]; exact stuck_left _
end

theorem run_means : ∀ n f a, Sim [] (run P X n f a) (means.call P X f a)
  | 0, _, _ => by simp only [run]; exact stuck_left _
  | n + 1, f, a => by
    rw [means.call]; simp only [run]
    cases e : P.funcs.lookup f with
    | none => exact bind' (see' _) fun _ => act' fun _ m _ => by cases X f a m <;> rfl
    | some F =>
      refine bind' (see' _) fun _ => bind' (need' _) fun _ => bind' (act' fun _ _ _ => rfl) fun x => ?_
      obtain ⟨b, old⟩ := x
      exact closing' (tryCatch' (bind' (eval_means (run_means n) _) fun _ => pure' _)
        fun j => by cases j <;> first | exact pure' _ | exact stuck')
end Sim

/-- What `x` does, `y n` does for all `n` from some bound on. -/
def Lim {α : Type} (x : M α) (y : Nat → M α) : Prop := ∀ s r, x s = some r → ∃ n0, ∀ n, n0 ≤ n → y n s = some r

namespace Lim
variable {α β : Type}

theorem same (x : M α) : Lim x fun _ => x := fun _ _ h => ⟨0, fun _ _ => h⟩

theorem shift {x : M α} {y : Nat → M α} (h : Lim x fun n => y (n + 1)) : Lim x y := fun s r e =>
  let ⟨n0, k⟩ := h s r e
  ⟨n0 + 1, fun n hn => by obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩; exact k n (by omega)⟩

theorem more {x : M α} {y z : Nat → M α} (h : Lim x y) (hz : ∀ n, Sim [] (y n) (z n)) : Lim x z := fun ⟨v, m, s⟩ ⟨r, v', m', s'⟩ e =>
  let ⟨n0, k⟩ := h _ _ e
  ⟨n0, fun n hn => by simpa using hz n _ _ _ _ _ _ _ (k n hn)⟩

theorem bind' {x : M α} {y : Nat → M α} {f : α → M β} {g : Nat → α → M β} (hx : Lim x y) (hf : ∀ a, Lim (f a) fun n => g n a) :
    Lim (x >>= f) fun n => y n >>= g n := by
  intro s r h
  rw [bind_run] at h
  rcases e : x s with _ | ⟨j | a, s1⟩ <;> rw [e] at h
  · cases h
  · obtain ⟨n0, k⟩ := hx _ _ e; exact ⟨n0, fun n hn => by dsimp only; rw [bind_run, k n hn]; exact h⟩
  · obtain ⟨n0, k⟩ := hx _ _ e; obtain ⟨n1, k1⟩ := hf a _ _ h
    exact ⟨max n0 n1, fun n hn => by dsimp only; rw [bind_run, k n (by omega)]; exact k1 n (by omega)⟩

theorem tryCatch' {x : M α} {y : Nat → M α} {f : Jump → M α} (hx : Lim x y) : Lim (tryCatch x f) fun n => tryCatch (y n) f := by
  intro s r h
  rw [tryCatch_run] at h
  rcases e : x s with _ | u <;> rw [e] at h
  · cases h
  · obtain ⟨n0, k⟩ := hx _ _ e; exact ⟨n0, fun n hn => by dsimp only; rw [tryCatch_run, k n hn]; exact h⟩

theorem catching' {x : M Val} {y : Nat → M Val} {h : Jump → Option Val} (hx : Lim x y) : Lim (catching x h) fun n => catching (y n) h :=
  tryCatch' hx

theorem closing' {b : Nat} {w : Array Val → Array Val} {x : M Val} {y : Nat → M Val} (hx : Lim x y) :
    Lim (closing b w x) fun n => closing b w (y n) := by
  intro s r h
  simp only [closing] at h ⊢
  rcases e : x s with _ | u <;> rw [e] at h
  · cases h
  · obtain ⟨n0, k⟩ := hx _ _ e; exact ⟨n0, fun n hn => by rw [k n hn]; exact h⟩

theorem ite' {P : Prop} [Decidable P] {x y : M α} {x' y' : Nat → M α} (h1 : Lim x x') (h2 : Lim y y') :
    Lim (if P then x else y) fun n => if P then x' n else y' n := by
  by_cases h : P <;> simp only [h, ite_true, ite_false] <;> assumption

open Lean.Order in
theorem admissible' (y : Nat → M α) : admissible fun x : M α => Lim x y :=
  admissible_pi_apply (fun s (o : Option (Except Jump α × State)) => ∀ r, o = some r → ∃ n0, ∀ n, n0 ≤ n → y n s = some r)
    fun _ => admissible_pi _ fun _ => Option.admissible_eq_some _ _

open Lean.Order in
theorem means_run (P : Program) (X : Outside) :
    (∀ e, Lim (means P X e) fun n => eval (run P X n) n e) ∧ (∀ f a, Lim (means.call P X f a) fun n => run P X n f a) ∧
      ∀ e, Lim (means.args P X e) fun n => evals (run P X n) n e := by
  refine means.mutual_fixpoint_induct P X (fun x => ∀ e, Lim (x e) fun n => eval (run P X n) n e)
    (fun x => ∀ f a, Lim (x f a) fun n => run P X n f a) (fun x => ∀ e, Lim (x e) fun n => evals (run P X n) n e)
    (admissible_pi_apply _ fun _ => admissible' _) (admissible_pi_apply _ fun _ => admissible_pi_apply _ fun _ => admissible' _)
    (admissible_pi_apply _ fun _ => admissible' _) ?_ ?_ ?_
  · intro ev call evs h1 h2 h3 e
    cases e
    case loop a b =>
      have up : ∀ c, Lim (ev c) fun n => eval (run P X (n + 1)) (n + 1) c := fun c =>
        (h1 c).more fun n => Sim.eval' (Sim.run' (by omega)) (by omega) c
      apply shift
      simp only [eval, turns]
      refine bind' (tryCatch' (bind' (bind' (catching' (up a)) fun _ => up b) fun _ => same _)) fun go => ite' ?_ (same _)
      refine (h1 (.loop a b)).more fun n => ?_
      simp only [eval]
      exact Sim.turns' (Sim.bind' (Sim.catching' (Sim.eval' (Sim.run' (by omega)) (by omega) a)) fun _ =>
        Sim.eval' (Sim.run' (by omega)) (by omega) b) (Nat.le_refl _)
    all_goals
      simp only [eval]
      repeat (first
        | exact same _ | exact h1 _ | exact h2 _ _ | exact h3 _ | apply bind' | apply closing' | apply ite'
        | (show ∀ _, Lim _ _; intro x) | (cases x <;> (try dsimp only)))
  · intro ev h1 f a
    apply shift
    simp only [run]
    cases P.funcs.lookup f with
    | none => exact same _
    | some F =>
      refine bind' (same _) fun _ => bind' (same _) fun _ => bind' (same _) fun x => ?_
      obtain ⟨b, old⟩ := x
      exact closing' (tryCatch' (bind' (h1 _) fun _ => same _))
  · intro ev evs h1 h3 e
    cases e <;> simp only [evals] <;>
      repeat (first | exact same _ | exact h1 _ | exact h3 _ | apply bind' | apply ite' | (show ∀ _, Lim _ _; intro x))
end Lim

/-- STATUS: a call ends in the meaning of the language exactly if it ends so under some bound on the depth of calls and the turns of loops. -/
theorem runs_iff {P : Program} {X : Outside} {f : String} {args : List Val} {m m' : Mem} {v : Val} {seen : List Event} :
    Runs P X f args m v m' seen ↔ ∃ n, run P X n f args ⟨#[], m, []⟩ = some (.ok v, State.mk #[] m' seen) :=
  ⟨fun h => let ⟨n, k⟩ := (Lim.means_run P X).2.1 f args _ _ h; ⟨n, k n (Nat.le_refl _)⟩,
   fun ⟨n, h⟩ => by simpa [Runs] using Sim.run_means n f args _ _ _ _ _ _ _ h⟩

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

/-- A call does not depend on the variables of its caller, and gives them back. -/
theorem run_vars {P : Program} {X : Outside} {n : Nat} {f : String} {a : List Val} {v : Array Val} {m : Mem}
    {s : List Event} {r : Except Jump Val} {v' : Array Val} {m' : Mem} {s' : List Event}
    (h : run P X n f a ⟨v, m, s⟩ = some (r, ⟨v', m', s'⟩)) :
    v' = v ∧ ∀ w, run P X n f a ⟨w, m, s⟩ = some (r, ⟨w, m', s'⟩) := by
  cases n with
  | zero => simp [run, stuck, act_run] at h
  | succ n =>
    cases e : P.funcs.lookup f with
    | none =>
      rw [run_none e] at h
      simp only [run_none e]
      cases ex : X f a m with
      | none => simp [ex] at h
      | some y =>
        simp only [ex, Option.map, Option.some.injEq, Prod.mk.injEq, State.mk.injEq] at h ⊢
        obtain ⟨rfl, rfl, rfl, rfl⟩ := h; exact ⟨rfl, fun _ => by simp⟩
    | some F =>
      rw [run_some e] at h
      simp only [run_some e]
      split at h
      · rename_i hc
        simp only [hc, and_self, ite_true]
        cases eb : body P X n F ⟨a.toArray ++ Array.replicate (F.vars - F.params) .unset, m, .call f [] :: s⟩ with
        | none => simp [eb] at h
        | some y =>
          simp only [eb, Option.map, Option.some.injEq, Prod.mk.injEq, State.mk.injEq] at h ⊢
          obtain ⟨rfl, rfl, rfl, rfl⟩ := h; exact ⟨rfl, fun _ => by simp⟩
      · cases h

end NistP.Edge
