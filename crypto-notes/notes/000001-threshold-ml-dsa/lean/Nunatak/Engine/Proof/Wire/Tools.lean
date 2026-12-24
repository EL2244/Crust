import Common.Tools.OracleTable
import Common.Tools.Same
/-! # General tools for the proof of the link as bytes

Two runs coupled until the second is bad, with an error; calls whose answers nothing reads; and random oracles beside a
host, drawn as they are read or all at the start. -/
noncomputable section
namespace Nunatak.Engine.Wire
open Classical Function Common
open scoped ENNReal
variable {Q Q' O Z α β σ τ υ : Type} {R : Q → Type} {R' : Q' → Type} {RO : O → Type} {V : Z → Type}

/-! ## Coupled until bad -/
theorem run_until {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)} {Inv : ℕ → σ → τ → Prop}
    {Bad : τ → Prop} {c : Q → ℕ} {δ : ℝ≥0∞} (stays : ∀ x t, Bad t → ∀ r ∈ (h' x t).support, Bad r.2)
    (hh : ∀ x s t n, c x ≤ n → Inv n s t → ¬ Bad t →
      Coupled (fun r r' => Bad r'.2 ∨ (r.1 = r'.1 ∧ Inv (n - c x) r.2 r'.2)) 1 (c x * δ) (h x s) (h' x t))
    {p : Prog Q R α} {n : ℕ} (hp : p.Spent c n) {s : σ} {t : τ} (hs : Bad t ∨ Inv n s t) :
    Coupled (fun r r' => Bad r'.2 ∨ (r.1 = r'.1 ∧ ∃ m, Inv m r.2 r'.2)) 1 (n * δ) (lawWith h p s) (lawWith h' p t) := by
  have dead : ∀ (p p' : Prog Q R α) s t (ε : ℝ≥0∞), Bad t →
      Coupled (fun r r' => Bad r'.2 ∨ (r.1 = r'.1 ∧ ∃ m, Inv m r.2 r'.2)) 1 ε (lawWith h p s) (lawWith h' p' t) :=
    fun p p' s t ε b => (Coupled.of_forall _ fun r hr _ => .inl (lawWith_inv (Inv := Bad) stays p' b r hr)).mono
      (fun _ _ r => r) le_rfl (by simp)
  induction p generalizing n s t with
  | ret a =>
    rcases hs with b | i
    · exact dead _ _ _ _ _ b
    · exact (Coupled.pure (.inr ⟨rfl, n, i⟩)).mono (fun _ _ r => r) le_rfl (by simp)
  | draw l k ih =>
    have := (Coupled.refl l).bind (Rel₂ := fun r r' => Bad r'.2 ∨ (r.1 = r'.1 ∧ ∃ m, Inv m r.2 r'.2))
      (f := fun b => lawWith h (k b) s) (f' := fun b => lawWith h' (k b) t) fun b b' e => by subst e; exact ih b (hp b) hs
    simpa [lawWith] using this
  | ask x k ih =>
    by_cases b : Bad t
    · exact dead _ _ _ _ _ b
    have := (hh x s t n hp.1 (hs.resolve_left b) b).bind (k₂ := 1) (ε₂ := (n - c x : ℕ) * δ)
      (Rel₂ := fun r r' => Bad r'.2 ∨ (r.1 = r'.1 ∧ ∃ m, Inv m r.2 r'.2))
      (f := fun r => lawWith h (k r.1) r.2) (f' := fun r => lawWith h' (k r.1) r.2) fun r r' e => by
        rcases e with e | ⟨e1, e2⟩
        · exact dead _ _ _ _ _ e
        · have := ih r.1 (hp.2 r.1) (.inr e2); rwa [e1] at this ⊢
    refine this.mono (fun _ _ r => r) (by simp) ?_
    rw [← add_mul, ← Nat.cast_add, Nat.add_sub_cancel' hp.1]

/-! ## The worth of a program under a host -/
/-- The mean of a test of the result of a run. -/
def val (G : (x : Q) → σ → PMF (R x × σ)) (p : Prog Q R α) (s : σ) (φ : α → ℝ≥0∞) : ℝ≥0∞ :=
  mean (lawWith G p s) fun r => φ r.1
variable {G : (x : Q) → σ → PMF (R x × σ)}
theorem val_pure (a : α) (s : σ) (φ : α → ℝ≥0∞) : val G (pure a) s φ = φ a := mean_pure _ _
theorem val_seq (p : Prog Q R α) (f : α → Prog Q R β) (s : σ) (φ : β → ℝ≥0∞) :
    val G (p >>= f) s φ = mean (lawWith G p s) fun r => val G (f r.1) r.2 φ := mean_lawWith_seq _ _ _ _ _
theorem val_map (p : Prog Q R α) (f : α → β) (s : σ) (φ : β → ℝ≥0∞) : val G (f <$> p) s φ = val G p s fun a => φ (f a) :=
  mean_lawWith_map _ _ _ _ _
theorem val_draw (l : PMF α) (f : α → Prog Q R β) (s : σ) (φ : β → ℝ≥0∞) :
    val G (sample l >>= f) s φ = mean l fun a => val G (f a) s φ := mean_lawWith_sample_seq _ _ _ _ _
theorem val_call (x : Q) (f : R x → Prog Q R β) (s : σ) (φ : β → ℝ≥0∞) :
    val G (call x >>= f) s φ = mean (G x s) fun r => val G (f r.1) r.2 φ := mean_lawWith_call_seq _ _ _ _ _
theorem val_le_one (p : Prog Q R α) (s : σ) {φ : α → ℝ≥0∞} (h : ∀ a, φ a ≤ 1) : val G p s φ ≤ 1 := mean_le_one _ fun _ => h _

/-- The two programs have one worth under the host, before any continuation. -/
def Blind (G : (x : Q) → σ → PMF (R x × σ)) (p p' : Prog Q R α) : Prop :=
  ∀ (β : Type) (k : α → Prog Q R β) (s : σ) (φ : β → ℝ≥0∞), val G (p >>= k) s φ = val G (p' >>= k) s φ
/-- A call whose answer nothing reads may be left out. -/
def Idle (G : (x : Q) → σ → PMF (R x × σ)) (x : Q) : Prop :=
  ∀ (β : Type) (p : Prog Q R β) (s : σ) (φ : β → ℝ≥0∞), mean (G x s) (fun r => val G p r.2 φ) = val G p s φ
namespace Blind
@[refl] theorem refl (p : Prog Q R α) : Blind G p p := fun _ _ _ _ => rfl
theorem of_eq {p p' : Prog Q R α} (e : p = p') : Blind G p p' := e ▸ refl p
theorem symm {p p' : Prog Q R α} (e : Blind G p p') : Blind G p' p := fun β k s φ => (e β k s φ).symm
theorem trans {p p' p'' : Prog Q R α} (e : Blind G p p') (e' : Blind G p' p'') : Blind G p p'' :=
  fun β k s φ => (e β k s φ).trans (e' β k s φ)
theorem of_same {p p' : Prog Q R α} (e : p.Same p') : Blind G p p' := fun β k s φ => by
  unfold val; rw [e.left k]
theorem left {p p' : Prog Q R α} (e : Blind G p p') (f : α → Prog Q R β) : Blind G (p >>= f) (p' >>= f) := fun γ k s φ => by
  rw [bind_assoc, bind_assoc]; exact e γ _ s φ
theorem right (p : Prog Q R α) {f f' : α → Prog Q R β} (e : ∀ a, Blind G (f a) (f' a)) : Blind G (p >>= f) (p >>= f') :=
  fun γ k s φ => by
    rw [bind_assoc, bind_assoc, val_seq, val_seq]; exact congrArg _ (funext fun r => e r.1 γ k r.2 φ)
theorem bind {p p' : Prog Q R α} {f f' : α → Prog Q R β} (e : Blind G p p') (e' : ∀ a, Blind G (f a) (f' a)) :
    Blind G (p >>= f) (p' >>= f') := (e.left f).trans (right p' e')
theorem map {p p' : Prog Q R α} (e : Blind G p p') (f : α → β) : Blind G (f <$> p) (f <$> p') := e.left _
theorem drop {x : Q} (i : Idle G x) (p : Prog Q R α) : Blind G (call x >>= fun _ => p) p := fun β k s φ => by
  rw [bind_assoc, val_call]; exact i β _ s φ
theorem val {p p' : Prog Q R α} (e : Blind G p p') (s : σ) (φ : α → ℝ≥0∞) : val G p s φ = val G p' s φ := by
  simpa using e α pure s φ
theorem serve {k k' : (x : Q') → τ → Prog Q R (R' x × τ)} (e : ∀ x t, Blind G (k x t) (k' x t)) (p : Prog Q' R' α) (t : τ) :
    Blind G (p.serve k t) (p.serve k' t) := by
  induction p using Prog.induction_do generalizing t with
  | hp a => rfl
  | hs γ l f ih => simp only [serve_seq, serve_sample, map_eq_pure_bind, bind_assoc, pure_bind]; exact right _ fun a => ih a t
  | hc x f ih => simp only [serve_seq, serve_call]; exact bind (e x t) fun r => ih r.1 r.2
end Blind

/-! ## Random oracles beside a host -/
/-- The host that passes the first family of calls to `g` and answers the second as random oracles. -/
abbrev both (g : (y : O) → υ → PMF (RO y × υ)) (ν : (z : Z) → PMF (V z)) :
    (c : O ⊕ Z) → Tab V × υ → PMF (Two RO V c × Tab V × υ) := under g (keeps ν)
variable {g : (y : O) → υ → PMF (RO y × υ)} {ν : (z : Z) → PMF (V z)}
theorem both_inl (y : O) (T : Tab V) (u : υ) : both g ν (.inl y) (T, u) = (g y u).map fun r => (r.1, T, r.2) := by
  simp only [both, under, keeps, lawWith_map, lawWith_call, PMF.map_comp]; rfl
theorem both_inr (z : Z) (T : Tab V) (u : υ) : both g ν (.inr z) (T, u) = (ro ν z T).map fun r => (r.1, r.2, u) := by
  rcases h : T z with _ | v
  · simp only [both, under, keeps, h, lawWith_map, lawWith_sample, PMF.map_comp, ro_none ν h]; rfl
  · simp only [both, under, keeps, h, lawWith_pure, PMF.pure_map, ro_some ν h]
theorem val_aside (p : Prog (O ⊕ Z) (Two RO V) α) (T : Tab V) (u : υ) (φ : α → ℝ≥0∞) :
    val g (Prod.fst <$> p.serve (keeps ν) T) u φ = val (both g ν) p (T, u) φ := by
  rw [val_map]; exact mean_lawWith_serve _ _ _ _ _ _
theorem lawWith_via_inl (p : Prog O RO α) (T : Tab V) (u : υ) :
    lawWith (both g ν) (p.via fun y => call (R := Two RO V) (Sum.inl y)) (T, u) =
      (lawWith g p u).map fun r => (r.1, T, r.2) := by
  rw [lawWith_via]
  refine (lawWith_abs (fun u => (T, u)) (fun x s => ?_) p u).symm
  rw [lawWith_call, both_inl]
/-- A value that the table lacks may be drawn before the run. -/
theorem val_early (z₀ : Z) (p : Prog (O ⊕ Z) (Two RO V) α) (T : Tab V) (u : υ) (h₀ : T z₀ = none) (φ : α → ℝ≥0∞) :
    val (both g ν) p (T, u) φ = mean (ν z₀) fun v => val (both g ν) p (update T z₀ (some v), u) φ := by
  induction p using Prog.induction_do generalizing T u with
  | hp a => simp only [val_pure, mean_const]
  | hs γ l k ih => simp only [val_draw]; rw [mean_comm]; exact congrArg _ (funext fun b => ih b T u h₀)
  | hc x k ih =>
    simp only [val_call]
    rcases x with y | x
    · simp only [both_inl, mean_map]
      rw [mean_comm]; exact congrArg _ (funext fun b => ih b.1 T b.2 h₀)
    simp only [both_inr, mean_map]
    by_cases hx : x = z₀
    · subst hx
      rw [ro_none ν h₀, mean_map]
      refine congrArg _ (funext fun v => ?_)
      rw [ro_some ν (by simp : update T x (some v) x = some v), mean_pure]
    · have e : ∀ v : V z₀, update T z₀ (some v) x = T x := fun v => update_of_ne hx _ _
      rcases h : T x with _ | w
      · rw [ro_none ν h, mean_map]
        simp only [fun v => ro_none ν ((e v).trans h), mean_map]
        rw [mean_comm]
        refine congrArg _ (funext fun w => ?_)
        rw [ih w (update T x (some w)) u (by rw [update_of_ne (Ne.symm hx)]; exact h₀)]
        refine congrArg _ (funext fun v => ?_)
        rw [update_comm (Ne.symm hx)]
      · rw [ro_some ν h, mean_pure, ih w T u h₀]
        refine congrArg _ (funext fun v => ?_)
        rw [ro_some ν ((e v).trans h), mean_pure]
theorem idle_inr (z : Z) : Idle (both g ν) (.inr z) := fun β p s φ => by
  obtain ⟨T, u⟩ := s
  rw [both_inr, mean_map]
  rcases h : T z with _ | v
  · rw [ro_none ν h, mean_map, val_early z p T u h]
  · rw [ro_some ν h, mean_pure]
theorem idle_inl {y : O} (i : Idle g y) : Idle (both g ν) (.inl y) := fun β p s φ => by
  obtain ⟨T, u⟩ := s
  rw [both_inl, mean_map]
  simp only [← val_aside]; exact i β _ u φ
end Nunatak.Engine.Wire
