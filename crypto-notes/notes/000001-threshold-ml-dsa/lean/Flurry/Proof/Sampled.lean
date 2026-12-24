import Flurry.Statement.Samplers
import Flurry.Proof.QuantumGrow
import Common.Tools.StatDistBind
import Common.Ladder.Proof.Law
/-! # Programs whose draws come from samplers: distance, counts and layers -/
noncomputable section
open Common
namespace Flurry.Sampled
open Classical Finset Function Hop Setup
variable {Q Q' α β σ τ : Type} {R : Q → Type} {R' : Q' → Type} {f : Sampler} {ε δ δ' : ℝ}

/-! ## Distance under every host -/
/-- The two programs lie within `δ` under every host. -/
def Close (δ : ℝ) (X X' : Prog Q R α) : Prop :=
  ∀ (σ : Type) (h : (x : Q) → σ → PMF (R x × σ)) s, statDist (lawWith h X s) (lawWith h X' s) ≤ δ
theorem Close.refl (X : Prog Q R α) : Close 0 X X := fun _ _ _ => (statDist_self _).le
theorem Close.mono {X X' : Prog Q R α} (h : Close δ X X') (l : δ ≤ δ') : Close δ' X X' := fun _ e s => (h _ e s).trans l
theorem Close.bind {X X' : Prog Q R α} {K K' : α → Prog Q R β} (h : Close δ X X') (h' : ∀ a, Close δ' (K a) (K' a)) :
    Close (δ + δ') (X >>= K) (X' >>= K') := fun _ e s => by
  rw [Ladder.lawWith_bind, Ladder.lawWith_bind]
  have k := statDist_bind_le_add (lawWith e X s) (lawWith e X' s) (f := fun r => lawWith e (K r.1) r.2)
    (f' := fun r => lawWith e (K' r.1) r.2) fun r _ => h' r.1 _ e r.2
  linarith [h _ e s]
theorem Close.after {X : Prog Q R α} {K K' : α → Prog Q R β} (h' : ∀ a, Close δ (K a) (K' a)) : Close δ (X >>= K) (X >>= K') :=
  zero_add δ ▸ (Close.refl X).bind h'
theorem Close.before {X X' : Prog Q R α} (h : Close δ X X') (K : α → Prog Q R β) : Close δ (X >>= K) (X' >>= K) :=
  add_zero δ ▸ h.bind fun _ => .refl _
theorem Close.map {X X' : Prog Q R α} (h : Close δ X X') (g : α → β) : Close δ (g <$> X) (g <$> X') := by
  rw [map_eq_pure_bind, map_eq_pure_bind]; exact h.before _
theorem Close.serve {X X' : Prog Q R α} (h : Close δ X X') (k : (x : Q) → σ → Prog Q' R' (R x × σ)) (s : σ) :
    Close δ (X.serve k s) (X'.serve k s) := fun _ e t => by
  rw [Ladder.lawWith_serve, Ladder.lawWith_serve]; exact (statDist_map _ _ _).trans (h _ _ _)
theorem Close.pr {X X' : Prog Q R Prop} (h : Close δ X X') (E : Env Q R) : |E.Pr X - E.Pr X'| ≤ δ :=
  (abs_apply_sub_le _ _ _).trans (statDist_bind_right _ fun s _ => (statDist_map _ _ _).trans (h _ _ s))
theorem close_sample (n : f.Near ε) (χ : PMF α) : Close ε (sample χ : Prog Q R α) (sample (f _ χ)) :=
  fun _ _ _ => (statDist_map _ _ _).trans (n _ χ).1

/-! ## Draws -/
/-- At most `n` draws on each path. -/
def Draws : Prog Q R α → ℕ → Prop
  | .ret _, _ => True
  | .draw _ k, n => 1 ≤ n ∧ ∀ b, Draws (k b) (n - 1)
  | .ask _ k, n => ∀ r, Draws (k r) n
theorem Draws.mono {p : Prog Q R α} : ∀ {a b}, Draws p a → a ≤ b → Draws p b := by
  induction p with
  | ret a => exact fun _ _ => trivial
  | draw q k ih => exact fun h l => ⟨h.1.trans l, fun x => ih x (h.2 x) (Nat.sub_le_sub_right l 1)⟩
  | ask x k ih => exact fun h l r => ih r (h r) l
theorem Draws.bind {p : Prog Q R α} {k : α → Prog Q R β} {b : ℕ} (h' : ∀ x, Draws (k x) b) :
    ∀ {a}, Draws p a → Draws (p >>= k) (a + b) := by
  induction p with
  | ret x => exact fun _ => (h' x).mono (Nat.le_add_left ..)
  | draw q g ih => exact fun {a} h => ⟨h.1.trans (Nat.le_add_right ..), fun x => (ih x (h.2 x)).mono (by have := h.1; omega)⟩
  | ask x g ih => exact fun h r => ih r (h r)
theorem Draws.map {p : Prog Q R α} {a : ℕ} (h : Draws p a) (g : α → β) : Draws (g <$> p) a :=
  Draws.bind (k := fun x => .ret (g x)) (b := 0) (fun _ => trivial) h
theorem close_redraw (n : f.Near ε) {p : Prog Q R α} : ∀ {a}, Draws p a → Close (a * ε) p (redraw f p) := by
  have e : 0 ≤ ε := (statDist_nonneg _ _).trans (n _ (PMF.pure ())).1
  induction p with
  | ret x => exact fun _ => (Close.refl _).mono (by positivity)
  | draw q k ih =>
    intro a h
    obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' h.1
    exact ((close_sample n q).bind fun x => ih x (h.2 x)).mono (by simp only [Nat.add_sub_cancel]; push_cast; linarith)
  | ask x k ih => exact fun h => Close.after (X := call x) fun r => ih r (h r)
theorem close_host (n : f.Near ε) {o : Q → Bool} {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {d : ℕ}
    (hd : ∀ x s, Draws (h x s) (d * (o x).toNat)) {p : Prog Q R α} : ∀ {N}, p.Calls o N → ∀ s,
    Close ((d * N : ℕ) * ε) (p.serve h s) (p.serve (fun x s => redraw f (h x s)) s) := by
  have e : 0 ≤ ε := (statDist_nonneg _ _).trans (n _ (PMF.pure ())).1
  induction p with
  | ret x => exact fun _ _ => (Close.refl _).mono (by positivity)
  | draw q k ih => exact fun c s => Close.after (X := sample q) fun b => ih b (c b) s
  | ask x k ih =>
    intro N c s
    refine ((close_redraw n (hd x s)).bind fun r => ih r.1 (c.2 r.1) r.2).mono (le_of_eq ?_)
    rw [← add_mul, ← Nat.cast_add, ← Nat.mul_add, Nat.add_sub_cancel' c.1]

/-! ## What a redrawn program keeps -/
theorem redraw_bind (p : Prog Q R α) (k : α → Prog Q R β) : redraw f (p >>= k) = redraw f p >>= fun a => redraw f (k a) := by
  induction p with
  | ret a => rfl
  | draw q g ih => exact congrArg (Prog.draw _) (funext ih)
  | ask x g ih => exact congrArg (Prog.ask x) (funext ih)
theorem redraw_map (g : α → β) (p : Prog Q R α) : redraw f (g <$> p) = g <$> redraw f p := redraw_bind p _
theorem redraw_spends (n : f.Near ε) {o : Q → Bool} {P : α → ℕ → Prop} {p : Prog Q R α} :
    ∀ {m}, Law.Spends o p m P → Law.Spends o (redraw f p) m P := by
  induction p with
  | ret a => exact id
  | draw q k ih => exact fun h b hb => ih b (h b ((n _ q).2 hb))
  | ask x k ih => exact fun h => ⟨h.1, fun r => ih r (h.2 r)⟩
theorem redraw_leaves {P : α → Prop} {p : Prog Q R α} (h : Leaves P p) : Leaves P (redraw f p) := by
  induction p with
  | ret a => exact h
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => exact fun r => ih r (h r)
theorem redraw_weigh {Z : Type} {V : Z → Type} {o : Q → Bool} {k : ℕ} {p : Prog (Q ⊕ Z) (Two R V) α} :
    ∀ {m}, Weigh o k p m → redraw f p = p := by
  induction p with
  | ret a => exact fun _ => rfl
  | draw q g ih => exact fun h => h.elim
  | ask x g ih => cases x <;> exact fun h => congrArg (Prog.ask _) (funext fun r => ih r (by first | exact h.2.2 r | exact h.2 r))

/-! ## Layers -/
variable {I I' α' T : Type}
/-- The layer with the draws of its first step and of its answers made by the samplers. -/
def redrawn (f : Sampler) (L : Layer I R α I' R' α') : Layer I R α I' R' α' :=
  { L with first := fun i => redraw f (L.first i), host := fun x s => redraw f (L.host x s) }
variable {L : Layer I R α I' R' α'} {o : Q → Bool} {o' : Q' → Bool}
theorem steps_redrawn (n : f.Near ε) {c Inv w} (h : L.Steps o c Inv w) : (redrawn f L).Steps o c Inv w :=
  ⟨fun i => redraw_spends n (h.first i), fun x s hx i => redraw_spends n (h.host x s hx i), h.last⟩
theorem above_redrawn (n : f.Near ε) {data : L.σ → T} {fits c w m j} (h : ShapedAbove L o o' data fits c w m j False) :
    ShapedAbove (redrawn f L) o o' data fits c w m j False := by
  obtain ⟨ans, Inv, r, s, t, k, -⟩ := h
  exact ⟨ans, Inv, ⟨fun s x hx => (congrArg (redraw f) (r.host s x hx)).trans
    ((redraw_map _ _).trans (congrArg _ (redraw_weigh (r.weigh _ x 1 hx)))), r.weigh⟩, steps_redrawn n s, steps_redrawn n t, k, False.elim⟩
theorem fills_redrawn {size : L.σ → ℕ∞} {g} (h : Fills L o size g) : Fills (redrawn f L) o size g :=
  ⟨fun i => redraw_leaves (h.first i), fun x s => redraw_leaves (h.host x s)⟩
theorem local_redrawn {data : L.σ → T} {same} (h : Local L o data same) : Local (redrawn f L) o data same := fun x s s' hx e =>
  let ⟨u, a, b⟩ := h x s s' hx e
  ⟨u, a, (redraw_map _ _).symm.trans ((congrArg (redraw f) b).trans (redraw_map _ _))⟩
end Flurry.Sampled
