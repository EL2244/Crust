import Common.Hops.Proof.LawVal
import Common.Hops.Proof.Eval
import Common.Hops.Proof.ExpandA.Exact
import Common.Tools.Law
import Common.Tools.Prog
/-! General lemmas on hosts, private oracles and fixed tables -/
noncomputable section
namespace Graupel.Outside.Truth
open Classical Function Common Common.Hop
open scoped ENNReal
variable {Q Q' Z Z' α β γ σ τ : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type} {V' : Z' → Type}

theorem keeps_inl (ν : (z : Z) → PMF (V z)) (p : Prog Q R α) (T) :
    (p.via fun c => call (R := Two R V) (.inl c)).serve (keeps ν) T = (·, T) <$> p := by
  induction p with
  | ret a => rfl
  | draw l k ih => exact congrArg (Prog.draw l) (funext fun b => ih b)
  | ask x k ih => exact congrArg (Prog.ask x) (funext fun b => ih b)
/-- A host, beside private oracles that it does not touch. -/
def beside (h : (c : Q) → σ → Prog Q' R' (R c × σ)) : (c : Q ⊕ Z) → σ → Prog (Q' ⊕ Z) (Two R' V) (Two R V c × σ)
  | .inl c, s => (h c s).via fun c => call (R := Two R' V) (.inl c)
  | .inr z, s => (·, s) <$> call (R := Two R' V) (.inr z)
theorem serve_keeps (ν : (z : Z) → PMF (V z)) (h : (c : Q) → σ → Prog Q' R' (R c × σ)) (p : Prog (Q ⊕ Z) (Two R V) α) (T) (s : σ) :
    (p.serve (keeps ν) T).serve h s = (fun r => ((r.1.1, r.2), r.1.2)) <$> (p.serve (beside h) s).serve (keeps ν) T := by
  induction p generalizing T s with
  | ret a => rfl
  | draw l k ih => exact congrArg (Prog.draw l) (funext fun b => ih b T s)
  | ask x k ih =>
    rw [Prog.ask_eq, serve_seq, serve_seq, serve_seq, serve_seq, serve_call, serve_call, _root_.map_bind]
    rcases x with c | z
    · simp only [keeps, beside, keeps_inl, serve_map, serve_call, bind_map_left, ih]
    · simp only [keeps, beside, serve_map, serve_call]
      cases T z <;> simp only [serve_map, serve_pure, serve_sample, bind_map_left, pure_bind, map_pure, Functor.map_map, ih]
theorem serve_aside (ν : (z : Z) → PMF (V z)) (h : (c : Q) → σ → Prog Q' R' (R c × σ)) (p : Prog (Q ⊕ Z) (Two R V) α) (s : σ) :
    (aside ν p).serve h s = aside ν (p.serve (beside h) s) := by
  simp only [aside, serve_map, serve_keeps, Functor.map_map]
theorem aside_bind (ν : (z : Z) → PMF (V z)) (p : Prog Q R α) (f : α → Prog (Q ⊕ Z) (Two R V) β) :
    (p >>= fun a => aside ν (f a)) = aside ν ((p.via fun c => call (R := Two R V) (.inl c)) >>= f) := by
  simp only [aside, serve_seq, keeps_inl, bind_map_left, _root_.map_bind]
theorem aside_map (ν : (z : Z) → PMF (V z)) (p : Prog (Q ⊕ Z) (Two R V) α) (f : α → β) : f <$> aside ν p = aside ν (f <$> p) := by
  simp only [aside, serve_map, Functor.map_map]
/-- The two families of calls in the other order. -/
def swap : (c : Z ⊕ Z') → Prog (Z' ⊕ Z) (Two V' V) (Two V V' c)
  | .inl z => call (R := Two V' V) (.inr z) | .inr z => call (R := Two V' V) (.inl z)
theorem lazy_swap (ν : (z : Z) → PMF (V z)) (ν' : (z : Z') → PMF (V' z)) (μ : (z : Z' ⊕ Z) → PMF (Two V' V z))
    (h : ∀ z, μ (.inr z) = ν z) (h' : ∀ z, μ (.inl z) = ν' z) (p : Prog (Z ⊕ Z') (Two V V') α) (T T') :
    lazy (laws ν ν') p (join T T') = lazy μ (p.via swap) (join T' T) := by
  induction p generalizing T T' with
  | ret a => rfl
  | draw l k ih => exact congrArg l.bind (funext fun b => ih b T T')
  | ask x k ih =>
    rcases x with z | z
    · show _ = lazy μ (.ask (.inr z) fun r => (k r).via swap) _
      simp only [lazy, join]
      cases T z with
      | some v => exact ih v T T'
      | none =>
        simp only [h, laws]
        exact congrArg (ν z).bind (funext fun v => (congrArg _ (join_left T T' z v).symm).trans
          ((ih v _ _).trans (congrArg _ (join_right T' T z v))))
    · show _ = lazy μ (.ask (.inl z) fun r => (k r).via swap) _
      simp only [lazy, join]
      cases T' z with
      | some v => exact ih v T T'
      | none =>
        simp only [h', laws]
        exact congrArg (ν' z).bind (funext fun v => (congrArg _ (join_right T T' z v).symm).trans
          ((ih v _ _).trans (congrArg _ (join_left T' T z v))))
theorem lazy_aside_swap (ν : (z : Z) → PMF (V z)) (ν' : (z : Z') → PMF (V' z)) (μ : (z : Z' ⊕ Z) → PMF (Two V' V z))
    (h : ∀ z, μ (.inr z) = ν z) (h' : ∀ z, μ (.inl z) = ν' z) (p : Prog (Z ⊕ Z') (Two V V') α) :
    lazy ν (aside ν' p) (fun _ => none) = lazy μ (p.via swap) fun _ => none := by
  have e := lazy_swap ν ν' μ h h' p (fun _ => none) fun _ => none
  have e1 : join (V := V) (V' := V') (fun _ => none) (fun _ => none) = fun _ => none := by funext c; cases c <;> rfl
  have e2 : join (V := V') (V' := V) (fun _ => none) (fun _ => none) = fun _ => none := by funext c; cases c <;> rfl
  rw [e1, e2] at e
  rw [ExpandA.Swap.lazy_aside, e]
theorem lawWith_abs_inv {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)} (abs : σ → τ) {Inv : σ → Prop}
    (e : ∀ x s, Inv s → (h x s).map (fun r => (r.1, abs r.2)) = h' x (abs s))
    (keep : ∀ x s, Inv s → ∀ r ∈ (h x s).support, Inv r.2) (p : Prog Q R α) {s : σ} (hs : Inv s) :
    (lawWith h p s).map (fun r => (r.1, abs r.2)) = lawWith h' p (abs s) := by
  induction p generalizing s with
  | ret a => exact PMF.pure_map _ _
  | draw l k ih => simp only [lawWith, PMF.map_bind, ih _ hs]
  | ask x k ih =>
    simp only [lawWith, PMF.map_bind, ← e x s hs, PMF.bind_map]
    exact bind_congr_support _ fun r hr => ih r.1 (keep x s hs r hr)
theorem lazy_decide (ν : (z : Z) → PMF (V z)) (p : Prog Z V Prop) :
    lazy ν ((fun P => decide P) <$> p) (fun _ => none) true = mean (lazy ν p fun _ => none) ind := by
  rw [lazy_map, ← mean_ind_eq, mean_map]
  exact congrArg _ (funext fun P => ind_congr (by simp))
theorem fixed_decide (g : (z : Z) → V z) (p : Prog Z V Prop) :
    fixed g ((fun P => decide P) <$> p) true = mean (fixed g p) ind := by
  rw [fixed_map, ← mean_ind_eq, mean_map]
  exact congrArg _ (funext fun P => ind_congr (by simp))
/-- A bound at each fixed table holds for drawn tables. -/
theorem lazy_le_add [∀ z, Countable (V z)] (ν : (z : Z) → PMF (V z)) (p p' p'' : Prog Z V Prop)
    (h : ∀ g, mean (fixed g p) ind ≤ mean (fixed g p') ind + mean (fixed g p'') ind) :
    (Env.random ν).Pr p ≤ (Env.random ν).Pr p' + (Env.random ν).Pr p'' := by
  have := lazy_le ν ((fun P => decide P) <$> p) ((fun P => decide P) <$> p') ((fun P => decide P) <$> p'') 1 0 fun g => by
    simpa only [fixed_decide, one_mul, add_zero] using h g
  simp only [lazy_decide, one_mul, add_zero, mean_ind_true] at this
  simp only [Env.Pr, Env.law_random]
  exact toReal_le_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _) this
theorem fixed_via (g : (z : Z) → V z) {r : (x : Q) → Prog Z V (R x)} (hr : ∀ x, NoDraw (r x)) (p : Prog Q R α) :
    fixed g (p.via r) = fixed (fun x => eval g (r x)) p := by
  induction p with
  | ret a => rfl
  | draw l k ih => simp only [Prog.via, fixed, ih]
  | ask x k ih =>
    show fixed g (r x >>= _) = _
    rw [fixed_bind, fixed_eval g (hr x), PMF.pure_bind, ih]; rfl
theorem fixed_serve' (g : (z : Z) → V z) (h : (x : Q) → σ → Prog Z V (R x × σ)) (p : Prog Q R α) (s : σ) :
    fixed g (p.serve h s) = lawWith (fun x t => fixed g (h x t)) p s := by
  induction p generalizing s with
  | ret a => rfl
  | draw l k ih => simp only [Prog.serve, fixed, lawWith, ih]
  | ask x k ih =>
    show fixed g (h x s >>= _) = _
    rw [fixed_bind]; simp only [lawWith, ih]
/-- A host that answers by fixed values and keeps its state. -/
theorem lawWith_still (f : (x : Q) → R x) (p : Prog Q R α) (s : σ) :
    lawWith (fun x t => PMF.pure (f x, t)) p s = (fixed f p).map (·, s) := by
  induction p with
  | ret a => exact (PMF.pure_map (·, s) a).symm
  | draw l k ih => simp only [lawWith, fixed, ih, PMF.map_bind]
  | ask x k ih => simp only [lawWith, fixed, PMF.pure_bind, ih]
theorem lawWith_fst (f : (x : Q) → R x) (n : (x : Q) → σ → σ) (p : Prog Q R α) (s : σ) :
    (lawWith (fun x t => PMF.pure (f x, n x t)) p s).map Prod.fst = fixed f p := by
  induction p generalizing s with
  | ret a => exact PMF.pure_map _ _
  | draw l k ih => simp only [lawWith, fixed, ih, PMF.map_bind]
  | ask x k ih => simp only [lawWith, fixed, PMF.pure_bind, ih]
theorem mem_fixed_leaves (g : (z : Z) → V z) {P : α → Prop} {p : Prog Z V α} (h : Leaves P p) : ∀ a ∈ (fixed g p).support, P a := by
  induction p with
  | ret a => intro b hb; rw [fixed, PMF.support_pure] at hb; exact hb ▸ h
  | draw l k ih => intro b hb; rw [fixed, PMF.mem_support_bind_iff] at hb; obtain ⟨c, _, hc⟩ := hb; exact ih c (h c) b hc
  | ask x k ih => exact ih _ (h _)
theorem eval_mapM (g : (z : Z) → V z) (f : α → Prog Z V β) (l : List α) : eval g (l.mapM f) = l.map fun a => eval g (f a) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.mapM_cons, eval_bind, eval_pure, ih, List.map_cons]
theorem noDraw_mapM {f : α → Prog Z V β} (h : ∀ a, NoDraw (f a)) (l : List α) : NoDraw (l.mapM f) := by
  induction l with
  | nil => trivial
  | cons a l ih => rw [List.mapM_cons]; exact noDraw_bind (h a) fun _ => noDraw_bind ih fun _ => trivial
end Graupel.Outside.Truth
