import Ogive.Proof.Plan.PairsSteps
import Ogive.Proof.Shared.EvalBase
/-! # Simulations that hold until the left side has lost -/
noncomputable section
namespace Ogive.Pairs.Sym
open Classical Function Common Common.Hop
open scoped ENNReal
section
variable {Q Z Z' α β α' β' σ τ : Type} {R : Q → Type} {V : Z → Type} {V' : Z' → Type}
/-- Each mean under μ is at most the mean under μ' of a function that is larger along Rel. -/
def Under₂ (μ : PMF α) (μ' : PMF β) (Rel : α → β → Prop) : Prop :=
  ∀ F F' : _ → ℝ≥0∞, (∀ a b, Rel a b → F a ≤ F' b) → avg μ F ≤ avg μ' F'
namespace Under₂
variable {μ : PMF α} {μ' : PMF β} {Rel Rel' : α → β → Prop}
theorem pure {a : α} {b : β} (h : Rel a b) : Under₂ (.pure a) (.pure b) Rel := fun F F' e => by rw [avg_pure, avg_pure]; exact e a b h
theorem mono (h : Under₂ μ μ' Rel) (i : ∀ a b, Rel a b → Rel' a b) : Under₂ μ μ' Rel' := fun F F' e => h F F' fun a b r => e a b (i a b r)
theorem refl (μ : PMF α) : Under₂ μ μ Eq := fun _ _ e => avg_le_avg fun a _ => e a a rfl
theorem bind {f : α → PMF α'} {f' : β → PMF β'} {S : α' → β' → Prop} (h : Under₂ μ μ' Rel) (k : ∀ a b, Rel a b → Under₂ (f a) (f' b) S) :
    Under₂ (μ.bind f) (μ'.bind f') S := fun F F' e => by
  rw [avg_bind, avg_bind]; exact h _ _ fun a b r => k a b r F F' e
theorem map {f : α → α'} {f' : β → β'} {S : α' → β' → Prop} (h : Under₂ μ μ' fun a b => S (f a) (f' b)) : Under₂ (μ.map f) (μ'.map f') S :=
  fun F F' e => by rw [avg_map, avg_map]; exact h _ _ fun a b r => e _ _ r
theorem same (μ : PMF α) {f : α → PMF α'} {f' : α → PMF β'} {S : α' → β' → Prop} (k : ∀ a, Under₂ (f a) (f' a) S) :
    Under₂ (μ.bind f) (μ.bind f') S := (refl μ).bind fun a _ e => e ▸ k a
end Under₂
/-- Each call of the program meets ok. -/
def Tame (ok : Q → Prop) : Prog Q R α → Prop
  | .ret _ => True | .draw _ k => ∀ b, Tame ok (k b) | .ask x k => ok x ∧ ∀ r, Tame ok (k r)
theorem tame_true (p : Prog Q R α) : Tame (fun _ => True) p := by
  induction p with
  | ret a => trivial
  | draw q k ih => exact ih
  | ask x k ih => exact ⟨trivial, ih⟩
variable {ok : Q → Prop}
theorem Tame.bind {p : Prog Q R α} {f : α → Prog Q R β} (h : Tame ok p) (h' : ∀ a, Tame ok (f a)) : Tame ok (p >>= f) := by
  show Tame ok (p.bind f)
  induction p with
  | ret a => exact h' a
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem Tame.map {p : Prog Q R α} (f : α → β) (h : Tame ok p) : Tame ok (f <$> p) := h.bind fun _ => trivial
theorem tame_call {x : Q} (h : ok x) : Tame ok (Common.call x : Prog Q R _) := ⟨h, fun _ => trivial⟩
theorem tame_each {n : ℕ} {f : Fin n → Prog Q R α} (h : ∀ i, Tame ok (f i)) : Tame ok (each n f) := by
  induction n with
  | zero => trivial
  | succ n ih => exact (h 0).bind fun _ => (ih fun i => h i.succ).bind fun _ => trivial
theorem Tame.serve {Q' : Type} {R' : Q' → Type} {ok' : Q' → Prop} {h : (x : Q) → σ → Prog Q' R' (R x × σ)} (e : ∀ x s, Tame ok' (h x s))
    (p : Prog Q R α) (s : σ) : Tame ok' (p.serve h s) := by
  induction p generalizing s with
  | ret a => trivial
  | draw q k ih => exact fun b => ih b s
  | ask x k ih => exact (e x s).bind fun r => ih r.1 r.2
variable {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)} {fin : α → σ → ℝ≥0∞} {fin' : α → τ → ℝ≥0∞}
theorem val_le_until (Lost : σ → Prop) (Rel : σ → τ → Prop) (stay : ∀ x s, Lost s → ∀ r ∈ (h x s).support, Lost r.2)
    (lost : ∀ a s, Lost s → fin a s = 0) (last : ∀ a s t, Rel s t → fin a s ≤ fin' a t)
    (step : ∀ x s t, ok x → Rel s t → (∀ r ∈ (h x s).support, Lost r.2) ∨ Under₂ (h x s) (h' x t) fun r r' => r.1 = r'.1 ∧ Rel r.2 r'.2)
    {p : Prog Q R α} (tame : Tame ok p) : ∀ s t, Rel s t → val h fin p s ≤ val h' fin' p t := by
  have zero (p : Prog Q R α) : ∀ s, Lost s → val h fin p s ≤ 0 := by
    induction p with
    | ret a => exact fun s b => ((val_ret ..).trans (lost a s b)).le
    | draw q k ih => exact fun s b => by rw [val_draw]; exact (avg_le_avg fun c _ => ih c s b).trans (avg_const ..).le
    | ask x k ih => exact fun s b => by rw [val_ask]; exact (avg_le_avg fun r hr => ih r.1 r.2 (stay x s b r hr)).trans (avg_const ..).le
  induction p with
  | ret a => intro s t e; rw [val_ret, val_ret]; exact last a s t e
  | draw q k ih => intro s t e; rw [val_draw, val_draw]; exact avg_le_avg fun b _ => ih b (tame b) s t e
  | ask x k ih =>
    intro s t e; rw [val_ask, val_ask]
    rcases step x s t tame.1 e with c | c
    · exact ((avg_le_avg fun r hr => zero _ _ (c r hr)).trans (avg_const ..).le).trans zero_le
    · exact c _ _ fun r r' e => e.1 ▸ ih r.1 (tame.2 r.1) _ _ e.2
/-- A game with no input, as a mean on tables that are drawn as they are read. -/
theorem chance_val (ν : (z : Z) → PMF (V z)) (s : σ) (k : (x : Q) → σ → Prog Z V (R x × σ)) (l : α → σ → Prog Z V Bool) (p : Prog Q R α) :
    (Game.on ν (pure ((), s)) k l).chance (fun _ => p) = (val (fun x (s : σ × Tab V) => (lazyT ν (k x s.1) s.2).map fun r => (r.1.1, r.1.2, r.2))
      (fun a s => lazy ν (l a s.1) s.2 true) p (s, fun _ => none)).toReal := by
  rw [chance_on, ← lazy_run]; rfl
theorem val_ne_top (ν : (z : Z) → PMF (V z)) (k : (x : Q) → σ → Prog Z V (R x × σ)) (l : α → σ → Prog Z V Bool) (p : Prog Q R α) (s : σ) (T : Tab V) :
    val (fun x (s : σ × Tab V) => (lazyT ν (k x s.1) s.2).map fun r => (r.1.1, r.1.2, r.2)) (fun a s => lazy ν (l a s.1) s.2 true) p (s, T) ≠ ⊤ := by
  rw [← lazy_run]; exact PMF.apply_ne_top _ _
/-- A simulation on tables that are drawn as they are read. -/
theorem chance_le_until {ν : (z : Z) → PMF (V z)} {ν' : (z : Z') → PMF (V' z)} {s : σ} {t : τ} {k : (x : Q) → σ → Prog Z V (R x × σ)}
    {k' : (x : Q) → τ → Prog Z' V' (R x × τ)} {l : α → σ → Prog Z V Bool} {l' : α → τ → Prog Z' V' Bool} {p : Prog Q R α}
    (Lost : σ → Prop) (Rel : σ → Tab V → τ → Tab V' → Prop) (stay : ∀ x s, Lost s → Leaves (Lost ·.2) (k x s))
    (lost : ∀ a s T, Lost s → lazy ν (l a s) T true = 0) (last : ∀ a s T t T', Rel s T t T' → lazy ν (l a s) T true ≤ lazy ν' (l' a t) T' true)
    (step : ∀ x s T t T', ok x → Rel s T t T' → Leaves (Lost ·.2) (k x s) ∨
      Under₂ (lazyT ν (k x s) T) (lazyT ν' (k' x t) T') fun r r' => r.1.1 = r'.1.1 ∧ Rel r.1.2 r.2 r'.1.2 r'.2)
    (tame : Tame ok p) (start : Rel s (fun _ => none) t fun _ => none) :
    (Game.on ν (pure ((), s)) k l).chance (fun _ => p) ≤ (Game.on ν' (pure ((), t)) k' l').chance fun _ => p := by
  have gone {x s T} (e : Leaves (Lost ·.2) (k x s)) : ∀ r ∈ ((lazyT ν (k x s) T).map fun r => (r.1.1, r.1.2, r.2)).support, Lost r.2.1 := fun r m => by
    obtain ⟨y, my, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
    exact leaves_of_path e y my
  rw [chance_val, chance_val]
  exact ENNReal.toReal_mono (val_ne_top _ _ _ _ _ _) (val_le_until (fun u => Lost u.1) (fun u t => Rel u.1 u.2 t.1 t.2)
    (fun x u e => gone (stay x u.1 e)) (fun a u => lost a u.1 u.2) (fun a u t => last a u.1 u.2 t.1 t.2)
    (fun x u t o r => (step x u.1 u.2 t.1 t.2 o r).imp gone .map) tame _ _ start)
/-- A bound at each fixed table. -/
theorem chance_le_fixed [∀ z, Countable (V z)] (ν : (z : Z) → PMF (V z)) (s : σ) (t : τ) (k : (x : Q) → σ → Prog Z V (R x × σ))
    (k' : (x : Q) → τ → Prog Z V (R x × τ)) (l : α → σ → Prog Z V Bool) (l' : α → τ → Prog Z V Bool) (p : Prog Q R α)
    (e : ∀ g, val (fun x s => fixed g (k x s)) (fun a s => fixed g (l a s) true) p s ≤ val (fun x s => fixed g (k' x s)) (fun a s => fixed g (l' a s) true) p t) :
    (Game.on ν (pure ((), s)) k l).chance (fun _ => p) ≤ (Game.on ν (pure ((), t)) k' l').chance fun _ => p := by
  rw [chance_on, chance_on]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  have := lazy_le ν (play (pure ((), s)) k l fun _ => p) (play (pure ((), t)) k' l' fun _ => p) (pure false) 1 0 fun g => by
    simp only [play, pure_bind, fixed_run, one_mul, add_zero]
    exact (e g).trans le_self_add
  simpa [lazy_pure] using this
end
variable {slots : Bool} {Γ : Setting} {Z σ : Type} {V : Z → Type}
/-- The trace moves into the state of the game. -/
theorem chance_logged (ν : (z : Z) → PMF (V z)) (s : σ) (k : (x : Op slots Γ) → σ → Prog Z V (x.Reply × σ)) (l : Bool → σ → Prog Z V Bool)
    (B : Below slots Γ Bool) : (Game.on ν (pure ((), s)) k l).chance (fun _ => logged B) =
      (Game.on ν (pure ((), ([] : Trace slots Γ), s)) (fun x u => (fun r => (r.1, x :: u.1, r.2)) <$> k x u.2)
        fun (b : Bool) u => l (decide (b ∧ Sound u.1)) u.2).chance fun _ => B := by
  rw [chance_on, chance_on]
  congr 3
  simp only [play, logged, pure_bind, serve_map, serve_serve_pair, serve_call, bind_map_left, Functor.map_map]
end Ogive.Pairs.Sym
