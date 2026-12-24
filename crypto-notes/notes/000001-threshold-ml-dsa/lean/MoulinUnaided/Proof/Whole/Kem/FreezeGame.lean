import MoulinUnaided.Proof.Whole.Kem.FreezeBase
open Common Common.Hop
noncomputable section
namespace MoulinUnaided.Whole.Pairwise.KemCode
open Classical Function
open scoped ENNReal
open Common (Two laws lazy aside avg Tab lawWith)
open Common.Hop (val)
open Shared.Gauss.Tool.Hyb (tab nil val_ret val_draw val_ask val_bind val_bind' val_aside avg_map avg_ind lazy_val fixed_val)
variable {Z Y Q Q₁ Q₂ β γ σ τ : Type} {V : Z → Type} {W : Y → Type} {R : Q → Type} {R₁ : Q₁ → Type} {R₂ : Q₂ → Type}

theorem routes {h₁ : (x : Q₁) → σ → PMF (R₁ x × σ)} {h₂ : (x : Q₂) → τ → PMF (R₂ x × τ)}
    {r₁ : (x : Q) → Prog Q₁ R₁ (R x)} {r₂ : (x : Q) → Prog Q₂ R₂ (R x)} (Rel : σ → τ → Prop)
    (step : ∀ x s t F F', Rel s t → (∀ a s' t', Rel s' t' → F a s' = F' a t') → val h₁ F (r₁ x) s = val h₂ F' (r₂ x) t)
    {fin : β → σ → ℝ≥0∞} {fin' : β → τ → ℝ≥0∞} (last : ∀ a s t, Rel s t → fin a s = fin' a t) (p : Prog Q R β) :
    ∀ s t, Rel s t → val h₁ fin (p.via r₁) s = val h₂ fin' (p.via r₂) t := by
  induction p with
  | ret a => intro s t e; exact (val_ret ..).trans ((last a s t e).trans (val_ret ..).symm)
  | draw q k ih => intro s t e; exact (val_draw ..).trans ((congrArg _ (funext fun b => ih b s t e)).trans (val_draw ..).symm)
  | ask x k ih => intro s t e; exact (val_bind' ..).trans ((step x s t _ _ e fun a => ih a).trans (val_bind' ..).symm)
theorem via_call (p : Prog Q R β) : p.via call = p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext ih)
  | ask x k ih => exact congrArg _ (funext ih)
theorem val_call {x} (h : (x : Q) → σ → PMF (R x × σ)) (F : R x → σ → ℝ≥0∞) (s : σ) :
    val h F (call x) s = avg (h x s) fun r => F r.1 r.2 := (val_ask ..).trans (congrArg _ (funext fun _ => val_ret ..))
theorem val_route (h : (x : Q₁) → σ → PMF (R₁ x × σ)) (r : (x : Q) → Prog Q₁ R₁ (R x)) (fin : β → σ → ℝ≥0∞)
    (p : Prog Q R β) (s : σ) : val h fin (p.via r) s = val (fun x s => lawWith h (r x) s) fin p s := by
  refine (routes (r₂ := call) Eq (fun x s t F F' e g => ?_) (fun a _ _ e => congrArg (fin a) e) p s s rfl).trans (by rw [via_call])
  subst e
  rw [val_call, show F = F' from funext₂ fun a s => g a s s rfl]; rfl
theorem tab_eq {X : Type} {ν : PMF X} {o : Option X} {T : σ} {T' : τ} {u : X → σ} {u' : X → τ}
    {F : X → σ → ℝ≥0∞} {F' : X → τ → ℝ≥0∞} (same : ∀ v, F v T = F' v T') (new : ∀ v, F v (u v) = F' v (u' v)) :
    avg (o.elim (ν.map fun v => (v, u v)) fun v => .pure (v, T)) (fun r => F r.1 r.2) =
      avg (o.elim (ν.map fun v => (v, u' v)) fun v => .pure (v, T')) fun r => F' r.1 r.2 := by
  cases o with
  | some v => simp only [Option.elim, avg_pure, same]
  | none => simp only [Option.elim, avg_map, new]
theorem update_along {Z' : Type} {V' : Z' → Type} {d : DecidableEq Z'} {d' : DecidableEq (Z' ⊕ Y)} {T : Tab V'} {F : Tab (Two V' W)}
    (e : ∀ z, F (.inl z) = T z) (z : Z') (v : V' z) (z' : Z') :
    @update _ _ d' F (.inl z) (some v) (.inl z') = @update _ _ d T z (some v) z' := by
  by_cases h : z' = z
  · subst h; rw [update_self, update_self]
  · rw [update_of_ne h, update_of_ne fun g => h (Sum.inl.inj g)]; exact e z'

def inside (c : Hash ⊕ Z) : Mid Nothing V Nothing (Two Ans V c) := call (Sum.inr (Sum.inl c))
theorem lazy_inside (ν : (z : Z) → PMF (V z)) (p : Low V Bool) : lazy (laws law ν) p (fun _ => none) true =
    val nil (fun b _ => indB b) (aside (laws (laws law ν) fun e : Empty => e.elim) (p.via inside)) () := by
  rw [← avg_ind, lazy_val, val_aside]
  refine (congrArg (val _ _ · _) (via_call p).symm).trans (routes (fin := fun a _ => indB a) (fin' := fun a _ => indB a)
    (fun (T : Tab (Two Ans V)) (t : Unit × Tab (CV V Nothing)) => ∀ c, t.2 (.inl c) = T c)
    (fun c T t F F' e g => ?_) (fun _ _ _ _ => rfl) p (fun _ => none) ((), fun _ => none) fun _ => rfl)
  refine (val_call ..).trans (Eq.trans ?_ ((val_call ..).trans (avg_map ..)).symm)
  unfold tab
  rw [e c]
  exact tab_eq (F' := fun v T' => F' v (t.1, T')) (fun v => g v T t e) fun v => g v _ _ (update_along e c v)
theorem frozenGame : FrozenGame := fun _ V ν p => by
  rw [lazy_inside, frozen]
  refine congrArg _ (funext fun t => ?_)
  rw [lazy_inside, via_via, via_via]
  refine congrArg (fun r => val _ _ (aside _ (p.via r)) _) (funext fun c => ?_)
  rcases c with z | z
  · show Prog.bind ((t.part z).elim _ pure) _ = Prog.via _ ((t.part z).elim _ pure)
    cases t.part z <;> rfl
  · rfl
end MoulinUnaided.Whole.Pairwise.KemCode
