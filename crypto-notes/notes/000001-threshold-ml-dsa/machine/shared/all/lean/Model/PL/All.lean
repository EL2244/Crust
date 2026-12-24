import Model.Stmt
namespace E2E.PL
open Skel Skel.Dist Skel.Prog
variable {Q A Q' A' α β σ τ : Type}

def All (p : α → Prop) : Prog Q A α → Prop
  | .ret x => p x
  | .ask _ k => ∀ a, All p (k a)
  | .coin _ k => ∀ b, All p (k b)

theorem All.fail (p : α → Prop) : All p (Prog.fail : Prog Q A α) := fun b => b.elim
theorem All.triv (T : Prog Q A α) : All (fun _ => True) T := by
  induction T with
  | ret x => trivial
  | ask q k ih => exact ih
  | coin d k ih => exact ih
theorem All.mono {p p' : α → Prop} (h : ∀ x, p x → p' x) {T : Prog Q A α} (hT : All p T) : All p' T := by
  induction T with
  | ret x => exact h x hT
  | ask q k ih => exact fun a => ih a (hT a)
  | coin d k ih => exact fun b => ih b (hT b)
theorem All.bind {p : α → Prop} {p' : β → Prop} {T : Prog Q A α} {f : α → Prog Q A β} (hT : All p T)
    (hf : ∀ x, p x → All p' (f x)) : All p' (T.bind f) := by
  induction T with
  | ret x => exact hf x hT
  | ask q k ih => exact fun a => ih a (hT a)
  | coin d k ih => exact fun b => ih b (hT b)
theorem All.bind' {p' : β → Prop} (T : Prog Q A α) {f : α → Prog Q A β} (hf : ∀ x, All p' (f x)) : All p' (T.bind f) :=
  (All.triv T).bind fun x _ => hf x
theorem All.via {I : τ → Prop} {impl : τ → Q → Prog Q' A' (A × τ)} (h : ∀ t q, I t → All (fun r => I r.2) (impl t q))
    (T : Prog Q A α) (t : τ) (ht : I t) : All (fun r => I r.2) (T.via impl t) := by
  induction T generalizing t with
  | ret x => exact ht
  | ask q k ih => exact (h t q ht).bind fun r hr => ih r.1 r.2 hr
  | coin d k ih => exact fun b => ih b t ht

theorem All.E_le {p : α → Prop} {T : Prog Q A α} (hT : All p T) (st : Step σ Q A) (s : σ) {g g' : α × σ → Rat}
    (h : ∀ x t, p x → g (x, t) ≤ g' (x, t)) : (T.run st s).E g ≤ (T.run st s).E g' := by
  induction T generalizing s with
  | ret x => simp only [run, E_pure]; exact h x s hT
  | ask q k ih => simp only [run, E_bind]; exact E_mono _ fun r => ih r.1 (hT r.1) r.2
  | coin d k ih => simp only [run, E_bind]; exact E_mono _ fun b => ih b (hT b) s

theorem Pr_out_bind (T : Prog Q A α) (f : α → Prog Q A Bool) (S : Sys Q A) :
    ((T.bind f).out S).Pr id
      = S.init.E fun s => (T.run S.step s).E fun r => ((f r.1).run S.step r.2).E fun z => ind z.1 := by
  simp only [Dist.Pr, out, E_map, E_bind, E_run_bind, id]

theorem E_via_bind (impl : τ → Q → Prog Q' A' (A × τ)) (st : Step σ Q' A') (T : Prog Q A α) (f : α → Prog Q A β) (t : τ)
    (s : σ) (g : (β × τ) × σ → Rat) :
    (((T.bind f).via impl t).run st s).E g
      = ((T.via impl t).run st s).E fun r => (((f r.1.1).via impl r.1.2).run st r.2).E g := by
  induction T generalizing t s with
  | ret x => simp [Prog.bind, via, run]
  | ask q k ih => simp only [Prog.bind, via, E_run_bind]; exact E_congr _ fun r => ih r.1.1 r.1.2 r.2
  | coin d k ih => simp only [Prog.bind, via, run, E_bind]; exact E_congr _ fun b => ih b t s

end E2E.PL
