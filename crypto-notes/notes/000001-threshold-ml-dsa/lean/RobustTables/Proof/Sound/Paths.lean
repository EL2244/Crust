import RobustTables.Proof.Sound.Steps
import Common.Tools.Law

/-! # Progress: rules for paths -/
noncomputable section
namespace RobustTables
open Common Finset Function Classical
variable {Q Q' α β σ τ ε : Type} {R : Q → Type} {R' : Q' → Type} {step : (x : Q) → σ → R x → σ → Prop} {s t : σ}

@[simp] theorem path_pure {a b : α} : Path step (pure a) s b t ↔ b = a ∧ t = s := Iff.rfl
@[simp] theorem path_bind {x : Prog Q R α} {f : α → Prog Q R β} {b : β} :
    Path step (x >>= f) s b t ↔ ∃ a u, Path step x s a u ∧ Path step (f a) u b t := by
  induction x generalizing s with
  | ret a => exact ⟨fun h => ⟨a, s, ⟨rfl, rfl⟩, h⟩, fun ⟨_, _, ⟨e, e'⟩, h⟩ => by subst e e'; exact h⟩
  | draw l k ih =>
    show (∃ x ∈ l.support, Path step (k x >>= f) s b t) ↔ _
    simp only [ih, Path]
    exact ⟨fun ⟨x, h, a, u, h1, h2⟩ => ⟨a, u, ⟨x, h, h1⟩, h2⟩, fun ⟨a, u, ⟨x, h, h1⟩, h2⟩ => ⟨x, h, a, u, h1, h2⟩⟩
  | ask x k ih =>
    show (∃ r u, step x s r u ∧ Path step (k r >>= f) u b t) ↔ _
    simp only [ih, Path]
    exact ⟨fun ⟨r, w, h, a, u, h1, h2⟩ => ⟨a, u, ⟨r, w, h, h1⟩, h2⟩, fun ⟨a, u, ⟨r, w, h, h1⟩, h2⟩ => ⟨r, w, h, a, u, h1, h2⟩⟩
@[simp] theorem path_map {x : Prog Q R α} {f : α → β} {b : β} : Path step (f <$> x) s b t ↔ ∃ a, Path step x s a t ∧ b = f a := by
  rw [← bind_pure_comp, path_bind]
  exact ⟨fun ⟨a, _, h, e, e'⟩ => ⟨a, e' ▸ h, e⟩, fun ⟨a, h, e⟩ => ⟨a, t, h, e, rfl⟩⟩
@[simp] theorem path_call {x : Q} {r : R x} : Path step (call x) s r t ↔ step x s r t :=
  ⟨fun ⟨_, _, h, e, e'⟩ => e ▸ e' ▸ h, fun h => ⟨r, t, h, rfl, rfl⟩⟩
@[simp] theorem path_sample {l : PMF α} {a : α} : Path step (sample l) s a t ↔ a ∈ l.support ∧ t = s :=
  ⟨fun ⟨_, h, e, e'⟩ => ⟨e ▸ h, e'⟩, fun ⟨h, e⟩ => ⟨a, h, rfl, e⟩⟩
theorem path_ite {c : Prop} [Decidable c] {x y : Prog Q R α} {a : α} :
    Path step (if c then x else y) s a t ↔ (c ∧ Path step x s a t) ∨ ¬ c ∧ Path step y s a t := by split <;> simp [*]
theorem Path.mono {step' : (x : Q) → σ → R x → σ → Prop} (h : ∀ x s r t, step x s r t → step' x s r t) {x : Prog Q R α} {a : α}
    (hx : Path step x s a t) : Path step' x s a t := by
  induction x generalizing s with
  | ret _ => exact hx
  | draw l k ih => obtain ⟨b, hb, hx⟩ := hx; exact ⟨b, hb, ih b hx⟩
  | ask x k ih => obtain ⟨r, u, hb, hx⟩ := hx; exact ⟨r, u, h _ _ _ _ hb, ih r hx⟩
/-- A property that each call keeps, and a preorder that each call respects. -/
theorem Path.keeps {I : σ → Prop} {L : σ → σ → Prop} (refl : ∀ s, L s s) (trans : ∀ s t u, L s t → L t u → L s u)
    (h : ∀ x s r t, step x s r t → I s → I t ∧ L s t) {x : Prog Q R α} {a : α} (hx : Path step x s a t) (i : I s) : I t ∧ L s t := by
  induction x generalizing s with
  | ret _ => obtain ⟨-, rfl⟩ := hx; exact ⟨i, refl _⟩
  | draw l k ih => obtain ⟨b, -, hx⟩ := hx; exact ih b hx i
  | ask x k ih => obtain ⟨r, u, hb, hx⟩ := hx; have := h _ _ _ _ hb i; have e := ih r hx this.1; exact ⟨e.1, trans _ _ _ this.2 e.2⟩
theorem path_via {step' : (x : Q') → σ → R' x → σ → Prop} {h : (x : Q) → Prog Q' R' (R x)} {x : Prog Q R α} {a : α} :
    Path step' (x.via h) s a t ↔ Path (fun y s r t => Path step' (h y) s r t) x s a t := by
  induction x using Prog.induction_do generalizing s with
  | hp a => rfl
  | hs β l k ih => simp only [via_bind, via_sample, path_bind, path_sample, ih]
  | hc x k ih => simp only [via_bind, via_call, path_bind, path_call, ih]
theorem path_serve {step' : (x : Q') → τ → R' x → τ → Prop} {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {x : Prog Q R α} {r : α × σ} {u u' : τ} :
    Path step' (x.serve h s) u r u' ↔ Path (fun y (w : σ × τ) r w' => Path step' (h y w.1) w.2 (r, w'.1) w'.2) x (s, u) r.1 (r.2, u') := by
  induction x using Prog.induction_do generalizing s u with
  | hp a => obtain ⟨a', s'⟩ := r; simp only [serve_pure, path_pure, Prod.mk.injEq]; tauto
  | hs β l k ih =>
    simp only [serve_seq, serve_sample, path_bind, path_map, path_sample, ih]
    exact ⟨fun ⟨_, _, ⟨a, ⟨h1, e⟩, e'⟩, h2⟩ => by subst e e'; exact ⟨a, _, ⟨h1, rfl⟩, h2⟩,
      fun ⟨a, _, ⟨h1, e⟩, h2⟩ => by subst e; exact ⟨_, _, ⟨a, ⟨h1, rfl⟩, rfl⟩, h2⟩⟩
  | hc x k ih =>
    simp only [serve_seq, serve_call, path_bind, path_call, ih]
    exact ⟨fun ⟨a, w, h1, h2⟩ => ⟨a.1, (a.2, w), h1, h2⟩, fun ⟨a, w, h1, h2⟩ => ⟨(a, w.1), w.2, h1, h2⟩⟩

/-! ## Fixed functions -/
section Fixed
variable {Z : Type} {V : Z → Type} {g : (z : Z) → V z}
theorem fixed_bind (x : Prog Z V α) (f : α → Prog Z V β) : fixed g (x >>= f) = (fixed g x).bind fun a => fixed g (f a) := by
  induction x with
  | ret a => exact (PMF.pure_bind a fun a => fixed g (f a)).symm
  | draw l k ih => show l.bind _ = (l.bind _).bind _; rw [PMF.bind_bind]; exact congrArg _ (funext ih)
  | ask x k ih => exact ih _
@[simp] theorem mem_fixed_pure {a b : α} : b ∈ (fixed g (pure a)).support ↔ b = a := PMF.mem_support_pure_iff _ _
@[simp] theorem mem_fixed_bind {x : Prog Z V α} {f : α → Prog Z V β} {b : β} :
    b ∈ (fixed g (x >>= f)).support ↔ ∃ a ∈ (fixed g x).support, b ∈ (fixed g (f a)).support := by rw [fixed_bind, PMF.mem_support_bind_iff]
@[simp] theorem mem_fixed_map {x : Prog Z V α} {f : α → β} {b : β} : b ∈ (fixed g (f <$> x)).support ↔ ∃ a ∈ (fixed g x).support, b = f a := by
  rw [← bind_pure_comp, mem_fixed_bind]; simp only [mem_fixed_pure]
@[simp] theorem mem_fixed_call {z : Z} {b : V z} : b ∈ (fixed g (call z)).support ↔ b = g z := PMF.mem_support_pure_iff _ _
@[simp] theorem mem_fixed_sample {l : PMF α} {b : α} : b ∈ (fixed g (sample l)).support ↔ b ∈ l.support := by
  show b ∈ (l.bind PMF.pure).support ↔ _; rw [PMF.bind_pure]
/-- Code for the first family of calls reads the first part of the functions. -/
theorem fixed_lift {Z' : Type} {V' : Z' → Type} (g : (z : Z ⊕ Z') → Two V V' z) (x : Prog Z V α) :
    fixed g (lift x) = fixed (fun z => g (.inl z)) x := by
  induction x with
  | ret a => rfl
  | draw l k ih => exact congrArg l.bind (funext ih)
  | ask x k ih => exact ih _
@[simp] theorem mem_fixed_own {Z' : Type} {V' : Z' → Type} {g : (z : Z ⊕ Z') → Two V V' z} {z : Z'} {b : V' z} :
    b ∈ (fixed g (own z)).support ↔ b = g (.inr z) := PMF.mem_support_pure_iff _ _
theorem mem_fixed_each {n : ℕ} {f : Fin n → Prog Z V α} {v : Fin n → α} : v ∈ (fixed g (each n f)).support ↔ ∀ i, v i ∈ (fixed g (f i)).support := by
  induction n with
  | zero => simp only [each_zero, mem_fixed_pure, IsEmpty.forall_iff, iff_true]; exact Subsingleton.elim _ _
  | succ n ih =>
    simp only [each_succ, mem_fixed_bind, mem_fixed_pure, ih, Fin.forall_fin_succ]
    exact ⟨fun ⟨a, h, w, hw, e⟩ => by subst e; simpa using ⟨h, hw⟩, fun ⟨h, hw⟩ => ⟨_, h, _, hw, (Fin.cons_self_tail v).symm⟩⟩
theorem mem_fixed_mapM {f : β → Prog Z V α} {l : List β} {v : List α} :
    v ∈ (fixed g (l.mapM f)).support ↔ List.Forall₂ (fun b a => a ∈ (fixed g (f b)).support) l v := by
  induction l generalizing v with
  | nil => simp only [List.mapM_nil, mem_fixed_pure, List.forall₂_nil_left_iff]
  | cons b l ih =>
    simp only [List.mapM_cons, mem_fixed_bind, mem_fixed_pure, ih, List.forall₂_cons_left_iff]
    exact ⟨fun ⟨a, h, w, hw, e⟩ => ⟨a, w, h, hw, e⟩, fun ⟨a, w, h, hw, e⟩ => ⟨a, h, w, hw, e⟩⟩
theorem mem_fixed_serve {h : (x : Q) → σ → Prog Z V (R x × σ)} {x : Prog Q R α} {r : α × σ} :
    r ∈ (fixed g (x.serve h s)).support ↔ Path (fun y s r t => (r, t) ∈ (fixed g (h y s)).support) x s r.1 r.2 := by
  induction x using Prog.induction_do generalizing s with
  | hp a => obtain ⟨a', s'⟩ := r; simp only [serve_pure, mem_fixed_pure, path_pure, Prod.mk.injEq]
  | hs β l k ih =>
    simp only [serve_seq, serve_sample, path_bind, mem_fixed_bind, mem_fixed_map, mem_fixed_sample, path_sample, ih]
    exact ⟨fun ⟨_, ⟨a, h1, e⟩, h2⟩ => by subst e; exact ⟨a, _, ⟨h1, rfl⟩, h2⟩, fun ⟨a, _, ⟨h1, e⟩, h2⟩ => by subst e; exact ⟨_, ⟨a, h1, rfl⟩, h2⟩⟩
  | hc x k ih =>
    simp only [serve_seq, serve_call, path_bind, path_call, mem_fixed_bind, ih]
    exact ⟨fun ⟨a, h1, h2⟩ => ⟨a.1, a.2, h1, h2⟩, fun ⟨a, w, h1, h2⟩ => ⟨(a, w), h1, h2⟩⟩
end Fixed

/-! ## Loops -/
/-- A loop over all parties, with a property of the state after the first `i` steps and of the values so far. -/
theorem path_each {n : ℕ} {f : Fin n → Prog Q R α} {v : Fin n → α} {I : ℕ → σ → Prop} {P : Fin n → α → Prop}
    (h : ∀ (i : Fin n) s a t, I i s → Path step (f i) s a t → I (i + 1) t ∧ P i a) (hx : Path step (each n f) s v t) (i : I 0 s) : I n t ∧ ∀ i, P i (v i) := by
  induction n generalizing s I with
  | zero => obtain ⟨-, rfl⟩ := hx; exact ⟨i, fun i => i.elim0⟩
  | succ n ih =>
    simp only [each_succ, path_bind, path_pure] at hx
    obtain ⟨a, u, h1, w, u', h2, rfl, rfl⟩ := hx
    have e := h 0 s a u i h1
    have e' := ih (I := fun k => I (k + 1)) (P := fun i => P i.succ) (fun i s a t hi hp => h i.succ s a t hi hp) h2 e.1
    exact ⟨e'.1, Fin.cases e.2 e'.2⟩
/-- A loop whose steps keep the state. -/
theorem path_each_still {n : ℕ} {f : Fin n → Prog Q R α} {v : Fin n → α} {P : Fin n → α → Prop}
    (h : ∀ i a t, Path step (f i) s a t → t = s ∧ P i a) (hx : Path step (each n f) s v t) : t = s ∧ ∀ i, P i (v i) :=
  path_each (I := fun _ t => t = s) (fun i _ a t e hp => h i a t (e ▸ hp)) hx rfl
/-- A loop over a list, with a property of the state and the entries that are left. -/
theorem path_mapM {f : β → Prog Q R α} {l : List β} {v : List α} {I : List β → σ → Prop} {P : β → α → Prop}
    (h : ∀ b l s a t, I (b :: l) s → Path step (f b) s a t → I l t ∧ P b a) (hx : Path step (l.mapM f) s v t) (i : I l s) : I [] t ∧ List.Forall₂ P l v := by
  induction l generalizing s v with
  | nil => obtain ⟨rfl, rfl⟩ := hx; exact ⟨i, .nil⟩
  | cons b l ih =>
    simp only [List.mapM_cons, path_bind, path_pure] at hx
    obtain ⟨a, u, h1, w, u', h2, rfl, rfl⟩ := hx
    have e := h b l s a u i h1
    have e' := ih h2 e.1
    exact ⟨e'.1, .cons e.2 e'.2⟩
theorem path_forM {f : β → Prog Q R Unit} {l : List β} {v : Unit} {I : List β → σ → Prop}
    (h : ∀ b l s t, I (b :: l) s → Path step (f b) s () t → I l t) (hx : Path step (l.forM f) s v t) (i : I l s) : I [] t := by
  induction l generalizing s with
  | nil => obtain ⟨-, rfl⟩ := hx; exact i
  | cons b l ih =>
    obtain ⟨a, u, h1, h2⟩ := path_bind.1 hx
    exact ih h2 (h b l s u i h1)

/-! ## Code that may end with an event -/
@[simp] theorem path_run_pure {a : α} {r : Except ε α} : Path step (pure a : ExceptT ε (Prog Q R) α).run s r t ↔ r = .ok a ∧ t = s := Iff.rfl
@[simp] theorem path_run_throw {e : ε} {r : Except ε α} : Path step (throw e : ExceptT ε (Prog Q R) α).run s r t ↔ r = .error e ∧ t = s := Iff.rfl
@[simp] theorem path_run_lift {x : Prog Q R α} {r : Except ε α} :
    Path step (ExceptT.lift x : ExceptT ε (Prog Q R) α).run s r t ↔ ∃ a, Path step x s a t ∧ r = .ok a := path_map
theorem path_run_bind {x : ExceptT ε (Prog Q R) α} {f : α → ExceptT ε (Prog Q R) β} {r : Except ε β} :
    Path step (x >>= f).run s r t ↔ (∃ e, Path step x.run s (.error e) t ∧ r = .error e) ∨ ∃ a u, Path step x.run s (.ok a) u ∧ Path step (f a).run u r t := by
  refine path_bind.trans ⟨fun ⟨a, u, h1, h2⟩ => ?_, ?_⟩
  · cases a with
    | error e => obtain ⟨rfl, rfl⟩ := h2; exact .inl ⟨e, h1, rfl⟩
    | ok a => exact .inr ⟨a, u, h1, h2⟩
  · rintro (⟨e, h, rfl⟩ | ⟨a, u, h1, h2⟩)
    exacts [⟨_, _, h, rfl, rfl⟩, ⟨_, _, h1, h2⟩]
/-- A step that cannot end with an event. -/
theorem path_run_lift_bind {x : Prog Q R α} {f : α → ExceptT ε (Prog Q R) β} {r : Except ε β} :
    Path step (ExceptT.lift x >>= f).run s r t ↔ ∃ a u, Path step x s a u ∧ Path step (f a).run u r t := by
  simp only [path_run_bind, path_run_lift, reduceCtorEq, and_false, exists_false, false_and, false_or, Except.ok.injEq, exists_eq_right']
theorem path_run_ite {c : Prop} [Decidable c] {x y : ExceptT ε (Prog Q R) α} {a : Except ε α} :
    Path step (if c then x else y).run s a t ↔ (c ∧ Path step x.run s a t) ∨ ¬ c ∧ Path step y.run s a t := by split <;> simp [*]

end RobustTables
