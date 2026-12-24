import Frm.SumMain
namespace Frm.Sum
open Skel Skel.Prog Skel.Dist Comp

section dead
variable {σ Q A α : Type} {st : Step σ Q A} {Rel : σ → σ → Prop} {Dead : σ → Prop}
def StepD (st : Step σ Q A) (Rel : σ → σ → Prop) (Dead : σ → Prop) : Prop :=
  (∀ s q, Dead s → ∀ f : A × σ → Rat, (∀ a t, Dead t → f (a, t) ≤ 0) → (st s q).E f ≤ 0) ∧ ∀ s s' q, Rel s s' → ∀ f f' : A × σ → Rat,
    (∀ a t t', Rel t t' → f (a, t) ≤ f' (a, t')) → (∀ a t, Dead t → f (a, t) ≤ 0) → (∀ r, 0 ≤ f' r) → (st s q).E f ≤ (st s' q).E f'
theorem run_dead (h : StepD st Rel Dead) (T : Prog Q A α) : ∀ s, Dead s → ∀ f : α × σ → Rat, (∀ a t, Dead t → f (a, t) ≤ 0) →
    (T.run st s).E f ≤ 0 := by
  induction T with
  | ret x => intro s d f z; rw [E_ret]; exact z _ _ d
  | ask q k ih => intro s d f z; rw [E_ask]; exact h.1 _ _ d _ fun a t w => ih a t w f z
  | coin e k ih => intro s d f z; rw [E_coin]; exact E_le_const _ Rat.le_refl fun b _ => ih b s d f z
theorem run_rel (h : StepD st Rel Dead) (T : Prog Q A α) : ∀ s s', Rel s s' → ∀ f f' : α × σ → Rat,
    (∀ a t t', Rel t t' → f (a, t) ≤ f' (a, t')) → (∀ a t, Dead t → f (a, t) ≤ 0) → (∀ r, 0 ≤ f' r) →
    (T.run st s).E f ≤ (T.run st s').E f' := by
  induction T with
  | ret x => intro s s' r f f' a _ _; simp only [E_ret]; exact a _ _ _ r
  | ask q k ih =>
    intro s s' r f f' a b c; simp only [E_ask]
    exact h.2 _ _ _ r _ _ (fun x t t' z => ih x t t' z f f' a b c)
      (fun x t d => run_dead h _ t d f b) fun _ => E_nonneg _ c
  | coin e k ih => intro s s' r f f' a b c; simp only [E_coin]; exact E_mono _ fun x => ih x s s' r f f' a b c
end dead

end Frm.Sum
