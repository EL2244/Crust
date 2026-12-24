import Ml87.Glaze.Game.Proof.Generated.WireServiceDefs
import Ml87.Glaze.Gyre.Links.Proof.ServiceKem
import Ml87.Glaze.Common.Tools.Same
-- A copy of `Glaze.Game.Proof.Generated.WireServiceTools` at the constants of ML-DSA-87.
/-! # General lemmas on hosts that agree on the calls that occur, and on products of draws -/
noncomputable section
namespace Glaze.Game.Generated.WireService
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
open Gyre.Links (Primitives closed Nil)
open Gyre.Links (dist dist_pure dist_bind dist_map dist_sample dist_each closed_self via_closed closed_serve mean_each_cons)
open scoped ENNReal
variable {Q Q' α β γ σ τ : Type} {R : Q → Type} {R' : Q' → Type}

/-! ## Results and calls on all paths -/
theorem leaves_all {P : α → Prop} (p : Prog Q R α) (h : ∀ a, P a) : Leaves P p := by
  induction p with
  | ret a => exact h a
  | draw l k ih => exact ih
  | ask x k ih => exact ih
theorem leaves_bind {P : α → Prop} {P' : β → Prop} {p : Prog Q R α} {f : α → Prog Q R β} (h : Leaves P p)
    (h' : ∀ a, P a → Leaves P' (f a)) : Leaves P' (p >>= f) := by
  induction p with
  | ret a => exact h' a h
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact fun b => ih b (h b)
theorem leaves_map {P : β → Prop} {p : Prog Q R α} {f : α → β} (h : Leaves (fun a => P (f a)) p) : Leaves P (f <$> p) :=
  leaves_bind (f := fun a => pure (f a)) h fun _ e => e
theorem leaves_mono {P P' : α → Prop} {p : Prog Q R α} (h : Leaves P p) (i : ∀ a, P a → P' a) : Leaves P' p := by
  induction p with
  | ret a => exact i a h
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact fun b => ih b (h b)
theorem bind_congr_leaves {P : α → Prop} {p : Prog Q R α} {f f' : α → Prog Q R β} (h : Leaves P p) (e : ∀ a, P a → f a = f' a) :
    p >>= f = p >>= f' := by
  induction p with
  | ret a => exact e a h
  | draw l k ih => exact congrArg (Prog.draw l) (funext fun b => ih b (h b))
  | ask x k ih => exact congrArg (Prog.ask x) (funext fun b => ih b (h b))
/-- Each call of the program meets `P`. -/
def Only (P : Q → Prop) : Prog Q R α → Prop
  | .ret _ => True
  | .draw _ k => ∀ b, Only P (k b)
  | .ask x k => P x ∧ ∀ r, Only P (k r)
namespace Only
variable {P : Q → Prop} {P' : Q' → Prop}
theorem pure (a : α) : Only P (Pure.pure a : Prog Q R α) := trivial
theorem call {x : Q} (h : P x) : Only P (Common.call x : Prog Q R (R x)) := ⟨h, fun _ => trivial⟩
theorem bind {p : Prog Q R α} {f : α → Prog Q R β} (h : Only P p) (h' : ∀ a, Only P (f a)) : Only P (p >>= f) := by
  induction p with
  | ret a => exact h' a
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact ⟨h.1, fun b => ih b (h.2 b)⟩
theorem map {p : Prog Q R α} {f : α → β} (h : Only P p) : Only P (f <$> p) := bind (f := fun a => Pure.pure (f a)) h fun _ => trivial
theorem ite {c : Prop} [Decidable c] {p p' : Prog Q R α} (h : Only P p) (h' : Only P p') : Only P (if c then p else p') := by
  split <;> assumption
theorem each {n : ℕ} {f : Fin n → Prog Q R α} (h : ∀ i, Only P (f i)) : Only P (Common.each n f) := by
  induction n with
  | zero => trivial
  | succ n ih => exact bind (h 0) fun _ => bind (ih fun i => h i.succ) fun _ => trivial
theorem serve {h : (x : Q) → σ → Prog Q' R' (R x × σ)} (hh : ∀ x s, Only P' (h x s)) (p : Prog Q R α) (s : σ) : Only P' (p.serve h s) := by
  induction p generalizing s with
  | ret a => trivial
  | draw l k ih => exact fun b => ih b s
  | ask x k ih => exact bind (hh x s) fun r => ih r.1 r.2
/-- Two hosts that agree on these calls and on the states of an invariant give one run, and the invariant holds at its end. -/
theorem serve_eq {h h' : (x : Q) → σ → Prog Q' R' (R x × σ)} {I : σ → Prop}
    (e : ∀ x s, P x → I s → h x s = h' x s ∧ Leaves (fun r => I r.2) (h' x s)) {p : Prog Q R α} (hp : Only P p) {s : σ} (hs : I s) :
    p.serve h s = p.serve h' s ∧ Leaves (fun r => I r.2) (p.serve h' s) := by
  induction p generalizing s with
  | ret a => exact ⟨rfl, hs⟩
  | draw l k ih => exact ⟨congrArg (Prog.draw l) (funext fun b => (ih b (hp b) hs).1), fun b => (ih b (hp b) hs).2⟩
  | ask x k ih =>
    obtain ⟨e₁, e₂⟩ := e x s hp.1 hs
    refine ⟨?_, leaves_bind e₂ fun r hr => (ih r.1 (hp.2 _) hr).2⟩
    show h x s >>= _ = h' x s >>= _
    rw [e₁]; exact bind_congr_leaves e₂ fun r hr => (ih r.1 (hp.2 _) hr).1
end Only
/-- A host may be read through a map of states that commutes with its answers on the states of an invariant. -/
theorem serve_abs_inv (abs : σ → τ) {I : τ → Prop} {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {h' : (x : Q) → τ → Prog Q' R' (R x × τ)}
    (e : ∀ x s, I (abs s) → (fun r => (r.1, abs r.2)) <$> h x s = h' x (abs s)) (keep : ∀ x t, I t → Leaves (fun r => I r.2) (h' x t))
    {f : α × σ → Prog Q' R' β} {f' : α × τ → Prog Q' R' β} (ef : ∀ a s, I (abs s) → f (a, s) = f' (a, abs s))
    (p : Prog Q R α) {s : σ} (hs : I (abs s)) : p.serve h s >>= f = p.serve h' (abs s) >>= f' := by
  have of_map {δ ε : Type} {P : ε → Prop} {f : δ → ε} {q : Prog Q' R' δ} (l : Leaves P (f <$> q)) : Leaves (fun a => P (f a)) q := by
    induction q with
    | ret a => exact l
    | draw l' k ih => exact fun b => ih b (l b)
    | ask x k ih => exact fun b => ih b (l b)
  induction p using Prog.induction_do generalizing s with
  | hp a => exact ef a s hs
  | hs β l k ih => exact congrArg (Prog.draw l) (funext fun b => ih b hs)
  | hc x k ih =>
    have l := keep x _ hs
    rw [← e x s hs] at l
    simp only [serve_seq, serve_call, ← e x s hs, bind_map_left, bind_assoc]
    exact bind_congr_leaves (of_map l) fun r hr => ih r.1 hr

/-! ## Programs with no calls, and private oracles -/
theorem closed_same (p : Prog Empty Nil α) : (closed p : Prog Q R α).Same (sample (dist p)) := fun σ h s => by
  induction p with
  | ret a => exact (PMF.pure_map (·, s) a).symm
  | draw l k ih =>
    show l.bind (fun b => lawWith h (closed (k b)) s) = (l.bind fun b => dist (k b)).map _
    rw [PMF.map_bind]; exact congrArg _ (funext ih)
  | ask x k ih => exact x.elim
/-- The calls of the first family go to a program with no calls, and the others pass. -/
def down {Z : Type} {V : Z → Type} (h : (x : Q) → Prog Empty Nil (R x)) : (y : Q ⊕ Z) → Prog Z V (Two R V y)
  | .inl x => closed (h x) | .inr z => call z
theorem dist_aside {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (h : (x : Q) → Prog Empty Nil (R x)) (p : Prog (Q ⊕ Z) (Two R V) α) :
    dist ((aside ν p).via h) = (Env.random ν).law (p.via (down h)) := by
  rw [Env.law_random, aside]
  generalize (fun _ => none : (z : Z) → Option (V z)) = T
  induction p using Prog.induction_do generalizing T with
  | hp a => rfl
  | hs β l k ih =>
    simp only [serve_seq, serve_sample, bind_map_left, map_bind, via_bind, via_sample, dist_bind, dist_sample, ih]; rfl
  | hc x k ih =>
    simp only [serve_seq, serve_call, map_bind, via_bind, via_call, dist_bind, ih]
    cases x with
    | inl x =>
      simp only [keeps, down, via_map, via_call, dist_map, PMF.bind_map]
      exact ((((closed_same (h x)).left _).lazy_eq ν T).trans rfl).symm
    | inr z =>
      simp only [keeps, down]
      show _ = lazy ν (.ask z _) T
      rw [lazy]
      cases T z with
      | some v => exact PMF.pure_bind _ _
      | none => simp only [via_map, via_sample, dist_map, dist_sample, PMF.bind_map]; rfl

/-! ## Products of draws -/
theorem mean_each_mix {n : ℕ} (p : Fin n → PMF α) (S : Fin n → Prop) (g : (Fin n → α) → ℝ≥0∞) :
    (mean (each n p) fun u => mean (each n p) fun v => g fun i => if S i then v i else u i) = mean (each n p) g := by
  induction n with
  | zero =>
    have e {δ : Type} (r : Fin 0 → PMF δ) : each 0 r = PMF.pure Fin.elim0 := rfl
    simp only [e, mean_pure]; congr 1; exact Subsingleton.elim _ _
  | succ n ih =>
    simp only [mean_each_cons]
    have e (a b : α) (u v : Fin n → α) : (fun i : Fin (n + 1) => if S i then (Fin.cons b v : Fin (n + 1) → α) i else (Fin.cons a u : Fin (n + 1) → α) i) =
        Fin.cons (if S 0 then b else a) fun i => if S i.succ then v i else u i := by
      funext i; refine Fin.cases ?_ (fun i => ?_) i <;> simp
    simp only [e, mean_comm (each n fun i => p i.succ) (p 0), fun c => ih (fun i => p i.succ) (fun i => S i.succ) fun v => g (Fin.cons c v)]
    by_cases h : S 0 <;> simp only [h, if_true, if_false, mean_const]
/-- One place of a product may be drawn apart. -/
theorem mean_across_update {ι : Type} [Fintype ι] [DecidableEq ι] (p : ι → Prog Empty Nil α) (x : ι) (g : (ι → α) → ℝ≥0∞) :
    mean (dist (across p)) g = mean (dist (p x)) fun a => mean (dist (across p)) fun v => g (update v x a) := by
  simp only [across, dist_map, dist_each, mean_map]
  rw [mean_each_update _ (Fintype.equivFin ι x), Equiv.symm_apply_apply]
  refine congrArg _ (funext fun a => congrArg _ (funext fun v => congrArg g (funext fun y => ?_)))
  by_cases h : y = x
  · subst h; simp
  · simp [h]

end Glaze.Game.Generated.WireService
