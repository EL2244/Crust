import Common.Channels.Proof.Bound
import Common.OracleGames.Proof.WholeTop
/-! # Programs of one shape, and private tables that are fixed or drawn as they are read -/
noncomputable section
namespace Common.Channels.Fixed
open Classical Function Prog
open scoped ENNReal
variable {Q Q' Z α β γ α' β' σ σ' : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type}

/-- Two programs with the same draws and calls, whose results are related. -/
inductive Leafwise (Rel : α → β → Prop) : Prog Q R α → Prog Q R β → Prop
  | ret {a b} : Rel a b → Leafwise Rel (.ret a) (.ret b)
  | draw {γ : Type} (p : PMF γ) {k k'} : (∀ c, Leafwise Rel (k c) (k' c)) → Leafwise Rel (.draw p k) (.draw p k')
  | ask (x : Q) {k k'} : (∀ r, Leafwise Rel (k r) (k' r)) → Leafwise Rel (.ask x k) (.ask x k')
namespace Leafwise
variable {Rel : α → β → Prop} {Rel' : α' → β' → Prop} {p : Prog Q R α} {p' : Prog Q R β}
theorem pure {a b} (h : Rel a b) : Leafwise Rel (Pure.pure a : Prog Q R α) (Pure.pure b) := .ret h
theorem bind (h : Leafwise Rel p p') {f : α → Prog Q R α'} {f' : β → Prog Q R β'}
    (k : ∀ a b, Rel a b → Leafwise Rel' (f a) (f' b)) : Leafwise Rel' (p >>= f) (p' >>= f') := by
  induction h with
  | ret h => exact k _ _ h
  | draw p _ ih => exact .draw p ih
  | ask x _ ih => exact .ask x ih
theorem same (p : Prog Q R α) : Leafwise Eq p p := by
  induction p with
  | ret a => exact .ret rfl
  | draw p _ ih => exact .draw p ih
  | ask x _ ih => exact .ask x ih
theorem both (p : Prog Q R γ) {f : γ → Prog Q R α'} {f' : γ → Prog Q R β'} (k : ∀ c, Leafwise Rel' (f c) (f' c)) :
    Leafwise Rel' (p >>= f) (p >>= f') := (same p).bind fun a _ e => e ▸ k a
theorem map (h : Leafwise Rel p p') {f : α → α'} {f' : β → β'} (k : ∀ a b, Rel a b → Rel' (f a) (f' b)) :
    Leafwise Rel' (f <$> p) (f' <$> p') := h.bind fun a b r => .ret (k a b r)
theorem maps (p : Prog Q R γ) {f : γ → α'} {f' : γ → β'} (k : ∀ c, Rel' (f c) (f' c)) : Leafwise Rel' (f <$> p) (f' <$> p) :=
  (same p).map fun a _ e => e ▸ k a
theorem imp {Rel₂ : α → β → Prop} (h : Leafwise Rel p p') (k : ∀ a b, Rel a b → Rel₂ a b) : Leafwise Rel₂ p p' := by
  induction h with
  | ret h => exact .ret (k _ _ h)
  | draw p _ ih => exact .draw p ih
  | ask x _ ih => exact .ask x ih
theorem symm (h : Leafwise Rel p p') : Leafwise (fun b a => Rel a b) p' p := by
  induction h with
  | ret h => exact .ret h
  | draw p _ ih => exact .draw p ih
  | ask x _ ih => exact .ask x ih
theorem via (h : Leafwise Rel p p') (k : (x : Q) → Prog Q' R' (R x)) : Leafwise Rel (p.via k) (p'.via k) := by
  induction h with
  | ret h => exact .ret h
  | draw p _ ih => exact .draw p ih
  | ask x _ ih => exact both (k x) ih
theorem serve {I : σ → σ' → Prop} {G : Q' → Prop} {k : (x : Q') → σ → Prog Q R (R' x × σ)} {k' : (x : Q') → σ' → Prog Q R (R' x × σ')}
    (hk : ∀ x s t, G x → I s t → Leafwise (fun r r' => r.1 = r'.1 ∧ I r.2 r'.2) (k x s) (k' x t)) {p : Prog Q' R' α}
    (hp : Only G p) {s t} (i : I s t) : Leafwise (fun r r' => r.1 = r'.1 ∧ I r.2 r'.2) (p.serve k s) (p.serve k' t) := by
  induction p generalizing s t with
  | ret a => exact .ret ⟨rfl, i⟩
  | draw p _ ih => exact .draw p fun b => ih b (hp b) i
  | ask x f ih => exact (hk x s t hp.1 i).bind fun r r' e => e.1 ▸ ih r.1 (hp.2 r.1) e.2
theorem cp (h : Leafwise Rel p p') (g : (x : Q) → σ → PMF (R x × σ)) (s : σ) :
    Cp (fun r r' => Rel r.1 r'.1 ∧ r.2 = r'.2) (lawWith g p s) (lawWith g p' s) := by
  induction h generalizing s with
  | ret h => exact Coupled.pure ⟨h, rfl⟩
  | draw p _ ih => exact Cp.same p fun c => ih c s
  | ask x _ ih => exact Cp.same _ fun r => ih r.1 r.2
theorem draws {p : Draws α} {p' : Draws β} (h : Leafwise Rel p p') : Cp Rel p.law p'.law :=
  Coupled.map ((h.cp _ ()).imp fun _ _ e => e.1)
end Leafwise
theorem win_le_of_leafwise {k : (x : Q) → σ → Draws (R x × σ)} {k' : (x : Q) → σ' → Draws (R x × σ')} {I : σ → σ' → Prop}
    (hk : ∀ x s t, I s t → Leafwise (fun r r' => r.1 = r'.1 ∧ I r.2 r'.2) (k x s) (k' x t)) (A : Prog Q R Prop) {s t} (i : I s t) :
    win (lawOf k) A s = win (lawOf k') A t :=
  le_antisymm (win_le_of_cp (fun x s t i => (hk x s t i).draws) A i)
    (win_le_of_cp (I := fun t s => I s t) (fun x t s i => ((hk x s t i).symm.imp fun _ _ e => ⟨e.1.symm, e.2⟩).draws) A i)

/-! ## Private tables -/
/-- The program at the fixed table `g`. -/
def pin (g : (z : Z) → V z) (p : Prog Z V α) : Draws α := p.via fun z => pure (g z)
theorem law_pin (g : (z : Z) → V z) (p : Prog Z V α) : (pin g p).law = fixed g p := by
  induction p with
  | ret a => exact Draws.law_pure a
  | draw p k ih =>
    show PMF.map _ (p.bind _) = p.bind _
    rw [PMF.map_bind]; exact congrArg _ (funext ih)
  | ask z k ih => exact ih _
/-- Calls of the second family, answered from `g`. -/
def pinH (g : (z : Z) → V z) : (x : Q ⊕ Z) → Prog Q R (Two R V x)
  | .inl x => call x
  | .inr z => pure (g z)
/-- A table drawn as it is read. -/
def tabD (ν : (z : Z) → PMF (V z)) (z : Z) (T : Tab V) : Draws (V z × Tab V) :=
  match T z with
  | some v => pure (v, T)
  | none => (fun v => (v, update T z (some v))) <$> sample (ν z)
theorem law_tabD (ν : (z : Z) → PMF (V z)) : lawOf (tabD ν) = (Env.random ν).answer := by
  funext z T
  simp only [lawOf, tabD, Env.random]
  cases T z with
  | some v => exact Draws.law_pure _
  | none => rw [Draws.law_map, Draws.law, lawWith_sample, PMF.map_comp, PMF.map_comp]; rfl
/-- A host whose code reads such a table. -/
def lz (ν : (z : Z) → PMF (V z)) (k : (x : Q) → σ → Prog Z V (R x × σ)) (x : Q) (u : σ × Tab V) : Draws (R x × σ × Tab V) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> (k x u.1).serve (tabD ν) u.2
theorem win_lz (ν : (z : Z) → PMF (V z)) (k : (x : Q) → σ → Prog Z V (R x × σ)) (A : Prog Q R Prop) (s : σ) (T : Tab V) :
    win (lawOf (lz ν k)) A (s, T) = mean (lazy ν (A.serve k s) T) fun r => ind r.1 := by
  have : lawOf (lz ν k) = under (Env.random ν).answer k := by
    funext x u
    rw [lawOf, lz, Draws.law_map, Draws.law_serve, law_tabD]; rfl
  rw [this, lazy_eq_lawWith, mean_map]
  exact (mean_lawWith_serve (Env.random ν).answer k A s T fun r => ind r.1.1).symm
theorem win_pin (g : (z : Z) → V z) (k : (x : Q) → σ → Prog Z V (R x × σ)) (A : Prog Q R Prop) (s : σ) :
    win (lawOf fun x s => pin g (k x s)) A s = mean (fixed g (A.serve k s)) fun r => ind r.1 := by
  rw [fixed_serve, win]
  congr 2
  funext x s
  exact law_pin g _
/-- A bound at each whole table holds for tables drawn as they are read. -/
theorem lazy_le_of_fixed [∀ z, Countable (V z)] (ν : (z : Z) → PMF (V z)) (c : Prog Z V α) (c' : Prog Z V β)
    (F : α → ℝ≥0∞) (F' : β → ℝ≥0∞) (ε : ℝ≥0∞) (h : ∀ g, mean (fixed g c) F ≤ mean (fixed g c') F' + ε) :
    mean (lazy ν c fun _ => none) F ≤ mean (lazy ν c' fun _ => none) F' + ε := by
  let _ : ∀ z, MeasurableSpace (V z) := fun _ => ⊤
  have _ : ∀ z, DiscreteMeasurableSpace (V z) := fun _ => ⟨fun _ => trivial⟩
  unfold mean at *
  rw [Common.drawn _ _ _ ν c F, Common.drawn _ _ _ ν c' F']
  refine (MeasureTheory.lintegral_mono h).trans_eq ?_
  rw [MeasureTheory.lintegral_add_right _ measurable_const, MeasureTheory.lintegral_const, MeasureTheory.measure_univ, mul_one]
/-- The program with the calls of the first family answered by `h`. -/
def inline (h : (x : Q) → σ → PMF (R x × σ)) (p : Prog (Q ⊕ Z) (Two R V) α) (s : σ) : Prog Z V (α × σ) :=
  p.serve (fun x s => match x with
    | .inl x => sample (h x s)
    | .inr z => (·, s) <$> call z) s
theorem lazy_inline (ν : (z : Z) → PMF (V z)) (h : (x : Q) → σ → PMF (R x × σ)) (p : Prog (Q ⊕ Z) (Two R V) α) (s : σ)
    (T : Tab V) : lazy ν (inline h p s) T = (lawWith h (p.serve (keeps ν) T) s).map fun r => (r.1.1, r.2) := by
  induction p generalizing s T with
  | ret a => exact (PMF.pure_map (fun r : (α × Tab V) × σ => (r.1.1, r.2)) ((a, T), s)).symm
  | draw p k ih =>
    show p.bind _ = PMF.map _ (p.bind _)
    rw [PMF.map_bind]; exact congrArg _ (funext fun b => ih b s T)
  | ask x k ih =>
    cases x with
    | inl x =>
      show (h x s).bind _ = PMF.map _ ((h x s).bind _)
      rw [PMF.map_bind]; exact congrArg _ (funext fun r => ih r.1 r.2 T)
    | inr z =>
      show lazy ν (.ask z fun v => inline h (k v) s) T = PMF.map _ (lawWith h ((keeps ν (.inr z) T).bind _) s)
      simp only [lazy, keeps]
      cases T z with
      | some v => exact ih v s T
      | none =>
        show _ = PMF.map _ ((ν z).bind _)
        rw [PMF.map_bind]; exact congrArg (ν z).bind (funext fun v => ih v s (update T z (some v)))
theorem fixed_inline (g : (z : Z) → V z) (h : (x : Q) → σ → PMF (R x × σ)) (p : Prog (Q ⊕ Z) (Two R V) α) (s : σ) :
    fixed g (inline h p s) = lawWith h (p.via (pinH g)) s := by
  induction p generalizing s with
  | ret a => rfl
  | draw p k ih => exact congrArg p.bind (funext fun b => ih b s)
  | ask x k ih =>
    cases x with
    | inl x => exact congrArg (h x s).bind (funext fun r => ih r.1 r.2)
    | inr z => exact ih _ s
end Common.Channels.Fixed
