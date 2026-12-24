import Glaze.Game.Proof.Argument.Argues.Tools
import Common.OracleGames.Proof.Move
import Common.OracleGames.Proof.Mean
import Quantum.Extract.Proof.ExactFront
/-! # Means over oracles in root form, private oracles moved out of a game, and a host below a host -/
noncomputable section
namespace Glaze.Game.Quantum.Argument.Reduce
open Common Classical Function _root_.Quantum Game.Argument.Host
open scoped ENNReal
variable {Q Q' Q'' Z Z' α β γ σ τ : Type} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type} {V : Z → Type} {V' : Z' → Type}

theorem random_linear (ν : (z : Z) → PMF (V z)) (p q : Prog Z V Prop) {k c : ℝ} (hk : 0 ≤ k) (hc : 0 ≤ c)
    (h : ∀ g, (∀ z, g z ∈ (ν z).support) → (fixed g p True).toReal ≤ k * (fixed g q True).toReal + c) :
    (Env.random ν).Pr p ≤ k * (Env.random ν).Pr q + c := by
  have (z : Z) : Countable (ν z).support := (ν z).support_countable.to_subtype
  refine Env.pr_le_of_law _ _ hk hc ?_
  have e (p : Prog Z V Prop) := lazy_onSupport ν p fun _ => none
  simp only [Option.map_none] at e
  have lin (l : PMF Prop) : ∑' a, l a * (.ofReal k * ind a + .ofReal c) = .ofReal k * l True + .ofReal c := by
    rw [← mean_ind_true, ← Common.mean_mul, ← mean_add_const]; rfl
  rw [Env.law_random, Env.law_random, e, e, ← lin, ← mean_ind_true]
  refine averaged _ _ _ _ _ _ _ _ _ fun g => ?_
  rw [lin, fixed_onSupport, fixed_onSupport]
  refine (mean_ind_true _).trans_le ?_
  rw [← ENNReal.ofReal_toReal (PMF.apply_ne_top (fixed _ p) True), ← ENNReal.ofReal_toReal (PMF.apply_ne_top (fixed _ q) True),
    ← ENNReal.ofReal_mul hk, ← ENNReal.ofReal_add (by positivity) hc]
  exact ENNReal.ofReal_le_ofReal (h _ fun z => (g z).2)
/-- A bound in root form at each function with values in the supports holds under random oracles. -/
theorem random_near (ν : (z : Z) → PMF (V z)) (p q : Prog Z V Prop) {x e : ℝ} (hx : 0 ≤ x) (he : 0 ≤ e)
    (h : ∀ g, (∀ z, g z ∈ (ν z).support) → Common.Near (fixed g p True).toReal (fixed g q True).toReal x e) :
    Common.Near ((Env.random ν).Pr p) ((Env.random ν).Pr q) x e := by
  rw [Common.Near, ← Real.sqrt_sq hx]
  refine sqrt_le_of_linear (add_nonneg (Env.pr_nonneg _ _) he) (sq_nonneg x) fun t ht => ?_
  rw [mul_add, add_assoc]
  refine random_linear ν p q (by positivity) (by positivity) fun g hg => ?_
  rw [← add_assoc, ← mul_add]
  exact linear_of_sqrt_le (by positivity) (sq_nonneg x) ht (by rw [Real.sqrt_sq hx]; exact h g hg)

/-- The host `h` as code over the second family, whose calls pass. -/
def beyond (h : (x : Q) → σ → PMF (R x × σ)) : (y : Q ⊕ Z) → σ → Prog Z V (Two R V y × σ)
  | .inl x, s => sample (h x s)
  | .inr z, s => (·, s) <$> call z
theorem law_keeps (ν : (z : Z) → PMF (V z)) (h : (x : Q) → σ → PMF (R x × σ)) (p : Prog (Q ⊕ Z) (Two R V) α) (s : σ) (T) :
    lawWith h (Prod.fst <$> p.serve (keeps ν) T) s = lazy ν (p.serve (beyond h) s) T := by
  induction p generalizing s T with
  | ret a => rfl
  | draw l k ih => exact congrArg l.bind (funext fun b => ih b s T)
  | ask y k ih =>
    rcases y with x | z
    · exact congrArg (h x s).bind (funext fun r => ih r.1 r.2 T)
    · show lawWith h (Prod.fst <$> (keeps ν (.inr z) T).bind _) s = lazy ν (.ask z fun v => (k v).serve (beyond h) s) T
      rw [lazy, keeps]
      cases T z with
      | some v => exact ih v s T
      | none => exact congrArg (ν z).bind (funext fun v => ih v s _)
theorem law_aside (ν : (z : Z) → PMF (V z)) (h : (x : Q) → σ → PMF (R x × σ)) (p : Prog (Q ⊕ Z) (Two R V) α) (s : σ) :
    lawWith h (aside ν p) s = (Env.random ν).law (p.serve (beyond h) s) := by rw [Env.law_random]; exact law_keeps ..
/-- The first family of calls, and the second, at fixed values. -/
def leftAt (g : (z : Z) → V z) : (y : Z ⊕ Z') → Prog Z' V' (Two V V' y) | .inl z => pure (g z) | .inr z => call z
def rightAt (g : (z : Z) → V z) : (y : Q ⊕ Z) → Prog Q R (Two R V y) | .inl x => call x | .inr z => pure (g z)
theorem fixed_keeps (ν : (z : Z') → PMF (V' z)) (g : (z : Z) → V z) (p : Prog (Z ⊕ Z') (Two V V') α) (T) :
    fixed g (Prod.fst <$> p.serve (keeps ν) T) = lazy ν (p.via (leftAt g)) T := by
  induction p generalizing T with
  | ret a => rfl
  | draw l k ih => exact congrArg l.bind (funext fun b => ih b T)
  | ask y k ih =>
    rcases y with x | z
    · exact ih (g x) T
    · show fixed g (Prod.fst <$> (keeps ν (.inr z) T).bind _) = lazy ν (.ask z fun v => (k v).via (leftAt g)) T
      rw [lazy, keeps]
      cases T z with
      | some v => exact ih v T
      | none => exact congrArg (ν z).bind (funext fun v => ih v _)
theorem fixed_aside (ν : (z : Z') → PMF (V' z)) (g : (z : Z) → V z) (p : Prog (Z ⊕ Z') (Two V V') α) :
    fixed g (aside ν p) = (Env.random ν).law (p.via (leftAt g)) := by rw [Env.law_random]; exact fixed_keeps ..
theorem fixed_beyond (g : (z : Z) → V z) (h : (x : Q) → σ → PMF (R x × σ)) (p : Prog (Q ⊕ Z) (Two R V) α) (s : σ) :
    fixed g (p.serve (beyond h) s) = lawWith h (p.via (rightAt g)) s := by
  induction p generalizing s with
  | ret a => rfl
  | draw l k ih => exact congrArg l.bind (funext fun b => ih b s)
  | ask y k ih =>
    rcases y with x | z
    · exact congrArg (h x s).bind (funext fun r => ih r.1 r.2)
    · exact ih (g z) s
/-- Code with no call has one law under each host. -/
theorem law_fixed (g : (z : Z) → V z) (H : (x : Q) → τ → PMF (R x × τ)) (p : Prog Z V α) (u : τ) :
    lawWith H (p.via fun z => pure (g z)) u = (fixed g p).map (·, u) := by
  induction p with
  | ret a => exact (PMF.pure_map (·, u) a).symm
  | draw l k ih => exact (congrArg l.bind (funext ih)).trans (PMF.map_bind ..).symm
  | ask z k ih => exact ih (g z)

/-- A tree that is served twice is served by the joined host. -/
theorem serve_twice {S : Regs} (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (fin : α → σ → Prog Q' R' β) (h' : (y : Q') → τ → Prog Q'' R'' (R' y × τ))
    (fin' : β → τ → Prog Q'' R'' γ) (t : Tree S Q R α) (s : σ) (u : τ) : (t.serve h fin s).serve h' fin' u =
      t.serve (Law.nest h h') (fun a v => (fin a v.1).serve h' v.2 >>= fun y => fin' y.1 y.2) (s, u) := by
  induction t generalizing s u with
  | ret r =>
    show (after (fin r s) .ret).serve _ _ u = after (((fin r s).serve h' u).bind _) .ret
    rw [Extract.serve_after, after_bind]; rfl
  | draw p n ih => exact congrArg (Tree.draw p) (funext fun b => ih b s u)
  | ask x n ih =>
    show (after (h x s) _).serve _ _ u = _
    rw [Extract.serve_after]
    refine Eq.trans ?_ (after_bind ((h x s).serve h' u) (fun r => .ret (r.1.1, r.1.2, r.2)) _).symm
    exact congrArg _ (funext fun r => ih r.1.1 r.1.2 r.2)
  | act m op n ih => exact congrArg (Tree.act m op) (funext fun i => ih i s u)
  | layer l f n ih =>
    refine congrArg₂ (Tree.layer l) (funext fun x => ?_) (ih s u)
    show Prod.fst <$> (Prod.fst <$> (f x).serve h s).serve h' u = Prod.fst <$> (f x).serve (Law.nest h h') (s, u)
    rw [Law.serve_serve, Quantum.serve_map, Functor.map_map, Functor.map_map]
end Glaze.Game.Quantum.Argument.Reduce
