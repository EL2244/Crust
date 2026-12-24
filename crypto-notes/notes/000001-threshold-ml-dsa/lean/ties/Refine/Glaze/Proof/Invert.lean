import Refine.Glaze.Statement.Steps
/-! # What a step that gives a value has passed

Rules that turn a successful computation into the facts that it checked. -/
noncomputable section
namespace Refine.Glaze
open Rust Classical
open Common (Bytes Fq q)
open Fips204 (R)
open Mldsa (read intProduct)
variable {α β σ : Type}

/-! ## Refusals -/
theorem ex_bind {x : Except Abort α} {f : α → Except Abort β} {b : β} :
    (x >>= f) = .ok b ↔ ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x <;> simp [bind, Except.bind]
theorem ex_map {x : Except Abort α} {f : α → β} {b : β} : (f <$> x) = .ok b ↔ ∃ a, x = .ok a ∧ f a = b := by
  cases x <;> simp [Functor.map, Except.map]
theorem ex_pure {a b : α} : (pure a : Except Abort α) = .ok b ↔ a = b := by simp [pure, Except.pure]
theorem ex_throw {e : Abort} {b : α} : (throw e : Except Abort α) = .ok b ↔ False := by
  simp [throw, throwThe, MonadExceptOf.throw]
theorem need_ok {p : Prop} {e : Abort} {u : Unit} : need p e = .ok u ↔ p := by
  unfold need; split <;> simp [*]
theorem orElse_ok {x : Option α} {e : Abort} {a : α} : orElse x e = .ok a ↔ x = some a := by
  cases x <;> simp [orElse]
theorem names_ok {p : Pool} {id b} {u : Unit} : p.names id b = .ok u ↔ id = p.id ∧ b < p.blocks := need_ok

/-! ## Runs -/
/-- The run x gives the value a. -/
def Run.Gives (x : Run α) (a : α) : Prop := x.run = some (.ok a)
theorem run_bind {x : Run α} {f : α → Run β} {b : β} : (x >>= f).Gives b ↔ ∃ a, x.Gives a ∧ (f a).Gives b := by
  unfold Run.Gives
  rw [ExceptT.run_bind]
  rcases x.run with _ | _ | a <;> simp [bind, Option.bind, pure]
theorem run_pure {a b : α} : (pure a : Run α).Gives b ↔ a = b := by
  simp [Run.Gives, pure, ExceptT.pure, ExceptT.run, ExceptT.mk]
theorem run_map {x : Run α} {f : α → β} {b : β} : (f <$> x).Gives b ↔ ∃ a, x.Gives a ∧ f a = b := by
  rw [map_eq_pure_bind, run_bind]; simp only [run_pure]
theorem run_throw {e : Abort} {b : α} : (throw e : Run α).Gives b ↔ False := by
  simp [Run.Gives, throw, throwThe, MonadExceptOf.throw, ExceptT.run, ExceptT.mk, pure]
theorem run_except {x : Except Abort α} {a : α} : (liftM x : Run α).Gives a ↔ x = .ok a := by
  simp [Run.Gives, liftM, monadLift, MonadLift.monadLift, ExceptT.run, ExceptT.mk, pure]
theorem run_option {x : Option α} {a : α} : (liftM x : Run α).Gives a ↔ x = some a := by
  cases x <;> simp [Run.Gives, liftM, monadLift, MonadLift.monadLift, ExceptT.lift, ExceptT.run, ExceptT.mk, Functor.map]
theorem run_call {x : Option (Option α)} {e : Abort} {a : α} : (Run.call x e).Gives a ↔ x = some (some a) := by
  rcases x with _ | _ | _ <;> simp [Run.Gives, Run.call, ExceptT.run, ExceptT.mk, orElse]
/-- A step that keeps its state on a refusal either refused, or its run gave the reply and the state. -/
theorem keep_cases {s s' : σ} {x : Run (α × σ)} {r} (h : Run.keep s x = some (r, s')) :
    ((∃ e, r = .error e) ∧ s' = s) ∨ ∃ a, r = .ok a ∧ x.Gives (a, s') := by
  unfold Run.keep at h
  unfold Run.Gives
  rcases hx : x.run with _ | e | ⟨a, t⟩ <;> simp [hx] at h
  · exact .inl ⟨⟨e, h.1.symm⟩, h.2.symm⟩
  · exact .inr ⟨a, h.1.symm, by rw [h.2]⟩
theorem mapM_length {f : α → Run β} : ∀ {l : List α} {y : List β}, (l.mapM f).Gives y → y.length = l.length
  | [], y, h => by rw [List.mapM_nil, run_pure] at h; simp [← h]
  | a :: l, y, h => by
    rw [List.mapM_cons] at h
    simp only [run_bind, run_pure] at h
    obtain ⟨b, -, bs, h, rfl⟩ := h
    simp [mapM_length h]
/-- A fold over the numbers below n keeps an invariant. -/
theorem foldlM_run {f : σ → ℕ → Run σ} (I : ℕ → σ → Prop) {s t : σ} {n : ℕ} (h : ((List.range n).foldlM f s).Gives t)
    (h0 : I 0 s) (hs : ∀ k < n, ∀ a b, I k a → (f a k).Gives b → I (k + 1) b) : I n t := by
  induction n generalizing t with
  | zero => rw [List.range_zero, List.foldlM_nil, run_pure] at h; exact h ▸ h0
  | succ n ih =>
    rw [List.range_succ, List.foldlM_append, run_bind] at h
    obtain ⟨a, ha, h⟩ := h
    rw [List.foldlM_cons, run_bind] at h
    obtain ⟨b, hb, h⟩ := h
    rw [List.foldlM_nil, run_pure] at h
    exact h ▸ hs n (by omega) a b (ih ha fun k hk => hs k (by omega)) hb
theorem foldlM_option {f : σ → ℕ → Option σ} (I : ℕ → σ → Prop) {s t : σ} {n : ℕ} (h : (List.range n).foldlM f s = some t)
    (h0 : I 0 s) (hs : ∀ k < n, ∀ a b, I k a → f a k = some b → I (k + 1) b) : I n t := by
  induction n generalizing t with
  | zero => simp at h; exact h ▸ h0
  | succ n ih =>
    rw [List.range_succ, List.foldlM_append] at h
    obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.1 h
    simp only [List.foldlM_cons, List.foldlM_nil, bind_pure] at h
    exact hs n (by omega) a t (ih ha fun k hk => hs k (by omega)) h

/-! ## Readers -/
namespace Parse
theorem all_ok {p : Parse α} {msg : Bytes} {x : α} : p.all msg = .ok x ↔ p msg = some (x, []) := by
  unfold all
  show (match p msg with | some (x, []) => _ | _ => _) = _ ↔ _
  split
  · rename_i h; simp [h]
  · rename_i h
    simp only [reduceCtorEq, false_iff]
    exact fun e => h x e
theorem bind_some {p : Parse α} {f : α → Parse β} {s t : Bytes} {y : β} :
    (p >>= f) s = some (y, t) ↔ ∃ a u, p s = some (a, u) ∧ f a u = some (y, t) := by
  show (p s >>= fun x => f x.1 x.2) = _ ↔ _
  rcases p s with _ | ⟨a, u⟩ <;> simp
theorem pure_some {a y : α} {s t : Bytes} : (pure a : Parse α) s = some (y, t) ↔ a = y ∧ s = t := by
  show some (a, s) = _ ↔ _
  simp
theorem map_some {p : Parse α} {f : α → β} {s t : Bytes} {y : β} :
    (f <$> p) s = some (y, t) ↔ ∃ a, p s = some (a, t) ∧ f a = y := by
  rw [map_eq_pure_bind, bind_some]
  simp only [pure_some]
  exact ⟨fun ⟨a, u, h, e, e'⟩ => ⟨a, e' ▸ h, e⟩, fun ⟨a, h, e⟩ => ⟨a, t, h, e, rfl⟩⟩
theorem take_some {n : ℕ} {s t x : Bytes} : take n s = some (x, t) ↔ n ≤ s.length ∧ s.take n = x ∧ s.drop n = t := by
  unfold take; split <;> simp [*]
theorem num_some {n y : ℕ} {s t : Bytes} : num n s = some (y, t) ↔ n ≤ s.length ∧ number (s.take n) = y ∧ s.drop n = t := by
  unfold num; rw [map_some]; simp only [take_some]
  exact ⟨fun ⟨_, ⟨a, b, c⟩, e⟩ => ⟨a, b ▸ e, c⟩, fun ⟨a, b, c⟩ => ⟨_, ⟨a, rfl, c⟩, b⟩⟩
theorem num_lt {n y : ℕ} {s t : Bytes} (h : num n s = some (y, t)) : y < 256 ^ n := by
  obtain ⟨h1, rfl, -⟩ := num_some.1 h
  have := number_lt (s.take n)
  rwa [List.length_take, min_eq_left h1] at this
theorem guard_some {p : Prop} [Decidable p] {u : Unit} {s t : Bytes} : (guard p : Parse Unit) s = some (u, t) ↔ p ∧ s = t := by
  unfold guard
  split
  · simp [pure_some, *]
  · rename_i h
    simp only [h, false_and, iff_false]
    show ¬ (none : Option _) = _
    simp
theorem many_shape {w n : ℕ} {s t : Bytes} {x} (h : many w n s = some (x, t)) :
    x.length = n ∧ (∀ b ∈ x, b.length = w) ∧ t.length ≤ s.length := by
  unfold many at h
  obtain ⟨b, hb, rfl⟩ := map_some.1 h
  obtain ⟨h1, rfl, rfl⟩ := take_some.1 hb
  refine ⟨by simp, fun b hb => ?_, by simp⟩
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hb
  have hi : i < n := List.mem_range.1 hi
  have : w * i + w ≤ n * w := by nlinarith
  simp only [List.length_take, List.length_drop]
  omega
theorem elements_shape {n : ℕ} {s t : Bytes} {x} (h : elements n s = some (x, t)) : x.length = n := by
  unfold elements at h
  obtain ⟨a, u, ha, h⟩ := bind_some.1 h
  split at h
  · obtain ⟨rfl, -⟩ := pure_some.1 h
    simp [(many_shape ha).1]
  · cases (show (none : Option _) = _ from h)
theorem take_le {n : ℕ} {s t x : Bytes} (h : take n s = some (x, t)) : x.length = n ∧ n ≤ s.length ∧ t.length ≤ s.length := by
  obtain ⟨h1, rfl, rfl⟩ := take_some.1 h
  simp [h1]
theorem num_le {n y : ℕ} {s t : Bytes} (h : num n s = some (y, t)) : t.length ≤ s.length := by
  obtain ⟨-, -, rfl⟩ := num_some.1 h
  simp
theorem string_le {s t x : Bytes} (h : string s = some (x, t)) : t.length ≤ s.length := by
  unfold string at h
  obtain ⟨a, u, ha, h⟩ := bind_some.1 h
  exact (take_le h).2.2.trans (num_le ha)
end Parse

theorem draws_all {draw : ℕ → Option (α × ℕ)} {P : α → Prop} (hP : ∀ i, ∀ x ∈ draw i, P x.1) :
    ∀ {n i : ℕ} {p}, draws draw n i = some p → p.1.length = n ∧ ∀ x ∈ p.1, P x
  | 0, i, p, h => by cases h; simp
  | n + 1, i, p, h => by
    unfold draws at h
    obtain ⟨⟨xs, j⟩, h1, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨⟨x, k⟩, h2, h⟩ := Option.bind_eq_some_iff.1 h
    cases h
    obtain ⟨l, a⟩ := draws_all hP h1
    refine ⟨by simpa using l, fun y hy => ?_⟩
    rcases List.mem_append.1 hy with hy | hy
    · exact a y hy
    · obtain rfl := List.mem_singleton.1 hy
      exact hP j _ h2

theorem up_length (H : Hash) (l : List Bytes) : (up H l).length = l.length / 2 := by simp [up]
theorem iterate_up_length (H : Hash) (j d : ℕ) (l : List Bytes) (h : l.length = 2 ^ d) (hj : j ≤ d) :
    ((up H)^[j] l).length = 2 ^ (d - j) := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    rw [Function.iterate_succ_apply', up_length, ih (by omega), show d - j = d - (j + 1) + 1 by omega, pow_succ]
    omega
theorem levels_lengths (H : Hash) (leaves : List Bytes) : (levels H leaves).length = depth leaves.length + 1 ∧
    ∀ j < (levels H leaves).length, ((levels H leaves)[j]!).length = 2 ^ (depth leaves.length - j) := by
  have hl : (levels H leaves).length = depth leaves.length + 1 := by simp [levels]
  refine ⟨hl, fun j hj => ?_⟩
  rw [getElem!_pos _ j hj]
  simp only [levels, List.getElem_map, List.getElem_range]
  refine iterate_up_length H j _ _ ?_ (by omega)
  have : leaves.length ≤ 2 ^ depth leaves.length := Nat.le_pow_clog (by norm_num) _
  simp only [List.length_append, List.length_replicate]
  omega

end Refine.Glaze
