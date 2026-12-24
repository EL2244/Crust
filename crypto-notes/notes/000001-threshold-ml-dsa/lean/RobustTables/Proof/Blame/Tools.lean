import RobustTables.Proof.Blame.Plan

/-! # Blame with accounts as messages: general rules -/
noncomputable section
namespace RobustTables.Blame
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Ledger
open MoulinCores (Chal bits)
open RobustTools (Checks Accounting Lies Fit holding only veil)
open RobustTables.After (byFun Gives)
open RobustTables.Pairs (All wiresOf latesOf)
open RobustTables.Sworn
open SeedEngine.Proof.Chain (Tb Leads)
open Adaptive.Records (Scheme)
open scoped ENNReal
variable {p : Profile} {X : Firm p} {Y : X.Ledger} {C : Finset p.Party}
open MoulinCores (coupled_seq coupled_binds)

section General
variable {Z Z' σ τ α β γ δ : Type} {V : Z → Type} {V' : Z' → Type}
/-- A coupling may use that both values can occur. -/
theorem coupled_supp {R : α → β → Prop} {μ : PMF α} {μ' : PMF β} (c : Coupled R 1 0 μ μ') :
    Coupled (fun a b => R a b ∧ a ∈ μ.support ∧ b ∈ μ'.support) 1 0 μ μ' := fun F F' h1 h => by
  have := c (fun a => if a ∈ μ.support then F a else 0) (fun b => if b ∈ μ'.support then F' b else 1)
    (fun a => by split_ifs; exacts [h1 a, zero_le]) fun a b r => by
      split_ifs with x y
      exacts [h a b ⟨r, x, y⟩, h1 a, zero_le, zero_le]
  rwa [mean_congr μ (g' := F) fun a ha => if_pos ha, mean_congr μ' (g' := F') fun b hb => if_pos hb] at this
/-- A value on the left side that is related to every value. -/
theorem coupled_left {R : α → β → Prop} {μ : PMF α} (μ' : PMF β) (h : ∀ a ∈ μ.support, ∀ b, R a b) : Coupled R 1 0 μ μ' := fun F F' _ hF => by
  rw [one_mul, add_zero]
  exact mean_le μ fun a ha => le_mean μ' fun b _ => hF a b (h a ha b)
/-- Each value that can occur on the left side has a partner. -/
theorem coupled_exists {R : α → β → Prop} {μ : PMF α} {μ' : PMF β} (c : Coupled R 1 0 μ μ') {a : α} (ha : a ∈ μ.support) : ∃ b, R a b := by
  by_contra n
  have := c (fun x => ind (x = a)) (fun _ => 0) (fun _ => ind_le_one _) fun x y r => (ind_neg fun e : x = a => n ⟨y, e ▸ r⟩).le
  rw [mean_const, mul_zero, add_zero, mean_ind_eq] at this
  exact ha (le_zero_iff.1 this)
theorem mem_path {h : (x : Z) → σ → PMF (V x × σ)} {c : Prog Z V α} {s : σ} {r : α × σ} :
    r ∈ (lawWith h c s).support ↔ Path (fun x s a t => (a, t) ∈ (h x s).support) c s r.1 r.2 := by
  induction c generalizing s with
  | ret a => obtain ⟨a', s'⟩ := r; simp only [lawWith, PMF.mem_support_pure_iff, Path, Prod.mk.injEq]
  | draw l k ih => simp only [lawWith, PMF.mem_support_bind_iff, Path, ih]
  | ask x k ih =>
    simp only [lawWith, PMF.mem_support_bind_iff, Path, ih]
    exact ⟨fun ⟨y, a, b⟩ => ⟨y.1, y.2, a, b⟩, fun ⟨_, _, a, b⟩ => ⟨_, a, b⟩⟩
/-- Two steps, until a bad event on the left side, which stays. -/
theorem until_bind {h : (x : Z) → σ → PMF (V x × σ)} {h' : (x : Z') → τ → PMF (V' x × τ)} {B : σ → Prop}
    (stays : ∀ x s, B s → ∀ r ∈ (h x s).support, B r.2) {c : Prog Z V α} {c' : Prog Z' V' β} {f : α → Prog Z V γ} {f' : β → Prog Z' V' δ} {s t}
    {R : α × σ → β × τ → Prop} {R' : γ × σ → δ × τ → Prop} (a : Coupled (fun r r' => B r.2 ∨ R r r') 1 0 (lawWith h c s) (lawWith h' c' t))
    (b : ∀ r r', R r r' → Coupled (fun y y' => B y.2 ∨ R' y y') 1 0 (lawWith h (f r.1) r.2) (lawWith h' (f' r'.1) r'.2)) :
    Coupled (fun y y' => B y.2 ∨ R' y y') 1 0 (lawWith h (c >>= f) s) (lawWith h' (c' >>= f') t) := by
  rw [lawWith_seq, lawWith_seq]
  refine coupled_seq a ?_
  rintro r r' (e | e)
  · exact coupled_left _ fun y hy _ => .inl (lawWith_inv stays _ e y hy)
  · exact b r r' e
variable {ok : Z → Prop} {P : α → Prop} {P' : β → Prop}
theorem Safely.pure {a : α} (h : P a) : Safely (V := V) ok P (pure a) := h
theorem Safely.call {x : Z} (h : ok x) : Safely (V := V) ok (fun _ => True) (call x) := ⟨h, fun _ => trivial⟩
theorem Safely.sample (l : PMF α) : Safely (V := V) ok (fun _ => True) (sample l) := fun _ => trivial
theorem Safely.bind {c : Prog Z V α} {f : α → Prog Z V β} (h : Safely ok P c) (k : ∀ a, P a → Safely ok P' (f a)) : Safely ok P' (c >>= f) := by
  induction c with
  | ret a => exact k a h
  | draw l c ih => exact fun b => ih b (h b)
  | ask x c ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem Safely.mono {ok' : Z → Prop} {P₁ : α → Prop} {c : Prog Z V α} (h : Safely ok P c) (a : ∀ x, ok x → ok' x) (b : ∀ a, P a → P₁ a) : Safely ok' P₁ c := by
  induction c with
  | ret _ => exact b _ h
  | draw l c ih => exact fun x => ih x (h x)
  | ask x c ih => exact ⟨a _ h.1, fun r => ih r (h.2 r)⟩
theorem Safely.map {c : Prog Z V α} {f : α → β} (h : Safely ok P c) (k : ∀ a, P a → P' (f a)) : Safely ok P' (f <$> c) := by
  rw [← bind_pure_comp]; exact h.bind k
theorem Safely.ite {q : Prop} [Decidable q] {c c' : Prog Z V α} (h : q → Safely ok P c) (h' : ¬ q → Safely ok P c') : Safely ok P (if q then c else c') := by
  split; exacts [h ‹_›, h' ‹_›]
theorem Safely.each {n : ℕ} {f : Fin n → Prog Z V α} (h : ∀ i, Safely ok (fun _ => True) (f i)) : Safely ok (fun _ => True) (each n f) := by
  induction n with
  | zero => trivial
  | succ n ih => rw [each_succ]; exact (h 0).bind fun _ _ => (ih fun i => h i.succ).bind fun _ _ => trivial
theorem Safely.mapM {f : β → Prog Z V α} {l : List β} (h : ∀ b ∈ l, Safely ok (fun _ => True) (f b)) : Safely ok (fun _ => True) (l.mapM f) := by
  induction l with
  | nil => trivial
  | cons b l ih => rw [List.mapM_cons]; exact (h b (by simp)).bind fun _ _ => (ih fun c hc => h c (by simp [hc])).bind fun _ _ => trivial
theorem Safely.forM {f : β → Prog Z V Unit} {l : List β} (h : ∀ b ∈ l, Safely ok (fun _ => True) (f b)) : Safely ok (fun _ => True) (l.forM f) := by
  induction l with
  | nil => trivial
  | cons b l ih => exact (h b (by simp)).bind fun _ _ => ih fun c hc => h c (by simp [hc])
theorem Safely.foldlM {f : α → β → Prog Z V α} {l : List β} (h : ∀ a, P a → ∀ b ∈ l, Safely ok P (f a b)) {a : α} (i : P a) : Safely ok P (l.foldlM f a) := by
  induction l generalizing a with
  | nil => exact i
  | cons b l ih => rw [List.foldlM_cons]; exact (h a i b (by simp)).bind fun a' i' => ih (fun x y c hc => h x y c (by simp [hc])) i'
theorem Safely.serve {I : σ → Prop} {ok' : Z' → Prop} {k : (x : Z) → σ → Prog Z' V' (V x × σ)} (h : ∀ x s, I s → Safely ok' (fun r => I r.2) (k x s))
    (c : Prog Z V α) {s : σ} (i : I s) : Safely ok' (fun r => I r.2) (c.serve k s) := by
  induction c generalizing s with
  | ret a => exact i
  | draw l c ih => exact fun b => ih b i
  | ask x c ih => exact (h x s i).bind fun r e => ih r.1 e
end General

variable {C' : Finset p.Party} {Q : ℕ} {key : Key} {g : Fns Y C} {u u' u'' : Sim Y C}
theorem keeps_of (a : KeepsProve) (b : KeepsAnswer) (c : KeepsRest) : Keeps := fun p X Y C C' Q ε key g fine ok x u r u' _ => by
  by_cases h : ∃ j c, x = .inr (.prove j c)
  · exact a p X Y C C' Q ε key g fine ok x u r u' h
  by_cases h' : ∃ l s σ, x = .inr (.answer l s σ)
  · exact b p X Y C C' Q ε key g fine ok x u r u' h'
  · exact c p X Y C C' Q ε key g fine ok x u r u' ⟨fun j c e => h ⟨j, c, e⟩, fun l s σ e => h' ⟨l, s, σ, e⟩⟩
theorem Grows.refl (u : Sim Y C) : Grows u u :=
  ⟨le_rfl, ⟨fun _ => id, subset_rfl, fun _ _ => id, fun _ _ => rfl, fun _ _ => id, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => id, fun _ => subset_rfl,
    fun _ _ o h => ⟨o, h, rfl, List.prefix_refl _⟩⟩, fun _ _ => id, List.Subset.refl _, fun _ _ => id, fun _ _ => id, rfl, List.Subset.refl _, subset_rfl, fun _ => id,
    fun _ _ _ _ => id⟩
theorem Calm.refl (s : X.State) : Calm s s := ⟨s.2.2.shifts, rfl⟩
/-- Code whose calls fit keeps the invariant. -/
theorem along_of (inside : Inside) : Along := fun p X Y C C' Q ε key g fine ok α c post M s told u a u' safe up calm named acts => by
  obtain ⟨r, h⟩ := coupled_exists (inside p X Y C C' Q ε key g fine ok α c post M s told 0 u (fun _ => none) (0, u.state) safe up
    ⟨rfl, Nat.zero_le _, Nat.zero_le _, by simp; positivity⟩ calm named) (a := (a, u')) (mem_path.2 acts)
  exact h.imp_right fun h => ⟨h.2.1, h.2.2.2.1, h.2.2.2.2.2⟩

end RobustTables.Blame
