import Common.Tools.OracleTable
import Common.Tools.Same
/-! # Programs that no later step tells apart beside random oracles -/
noncomputable section
namespace Glaze.Game.Argument.Mirror
open Common Function Classical
variable {Z α β : Type} {V : Z → Type} {ν : (z : Z) → PMF (V z)}

/-- Beside random oracles whose tables stay hidden, each continuation has one distribution after `p` and after `p'`. -/
def Akin (ν : (z : Z) → PMF (V z)) (p p' : Prog Z V α) : Prop :=
  ∀ (β : Type) (k : α → Prog Z V β) T, lazy ν (p >>= k) T = lazy ν (p' >>= k) T
theorem lazy_ro (p : Prog Z V α) (T : Tab V) : lazy ν p T = (lawWith (ro ν) p T).map Prod.fst := lazy_eq_lawWith ν p T
namespace Akin
theorem refl (p : Prog Z V α) : Akin ν p p := fun _ _ _ => rfl
theorem of_eq {p p' : Prog Z V α} (e : p = p') : Akin ν p p' := e ▸ refl p
theorem of_same {p p' : Prog Z V α} (e : p.Same p') : Akin ν p p' := fun _ k T => (e.left k).lazy_eq ν T
theorem symm {p p' : Prog Z V α} (e : Akin ν p p') : Akin ν p' p := fun β k T => (e β k T).symm
theorem trans {p p' p'' : Prog Z V α} (e : Akin ν p p') (e' : Akin ν p' p'') : Akin ν p p'' := fun β k T => (e β k T).trans (e' β k T)
theorem bind {p p' : Prog Z V α} {f f' : α → Prog Z V β} (e : Akin ν p p') (e' : ∀ a, Akin ν (f a) (f' a)) :
    Akin ν (p >>= f) (p' >>= f') := fun γ k T => by
  rw [bind_assoc, bind_assoc, e, lazy_ro, lazy_ro, lawWith_seq, lawWith_seq, PMF.map_bind, PMF.map_bind]
  refine congrArg _ (funext fun r => ?_)
  rw [← lazy_ro, ← lazy_ro, e']
theorem map {p p' : Prog Z V α} (e : Akin ν p p') (f : α → β) : Akin ν (f <$> p) (f <$> p') := bind e fun _ => refl _
/-- A call whose answer nothing reads. -/
theorem drop (z : Z) (p : Prog Z V α) : Akin ν (call z >>= fun _ => p) p := fun γ k T => by
  show lazy ν (.ask z fun _ => p >>= k) T = _
  rw [lazy]
  rcases h : T z with _ | v
  · refine ext_mean fun φ => ?_
    simp only [lazy_ro, mean_bind, mean_map]
    exact (ro_early ν z (p >>= k) T h (φ := fun r => φ r.1) fun _ _ _ => rfl).symm
  · rfl
theorem serve {Q σ : Type} {R : Q → Type} {h h' : (x : Q) → σ → Prog Z V (R x × σ)} (e : ∀ x s, Akin ν (h x s) (h' x s))
    (p : Prog Q R α) (s : σ) : Akin ν (p.serve h s) (p.serve h' s) := by
  induction p using Prog.induction_do generalizing s with
  | hp a => exact refl _
  | hs β l k ih => rw [serve_seq, serve_seq]; exact bind (refl _) fun r => ih _ _
  | hc x k ih => rw [serve_seq, serve_seq, serve_call, serve_call]; exact bind (e x s) fun r => ih _ _
/-- Two layers of hosts against one host on a joined state. -/
theorem layers {Q Q' σ τ ρ : Type} {R : Q → Type} {R' : Q' → Type} {g : (x : Q) → σ → Prog Q' R' (R x × σ)}
    {h : (y : Q') → τ → Prog Z V (R' y × τ)} {h' : (x : Q) → ρ → Prog Z V (R x × ρ)} (join : σ → τ → ρ)
    (e : ∀ x s t, Akin ν ((fun r => (r.1.1, join r.1.2 r.2)) <$> (g x s).serve h t) (h' x (join s t))) (p : Prog Q R α) (s : σ) (t : τ) :
    Akin ν ((fun r => (r.1.1, join r.1.2 r.2)) <$> (p.serve g s).serve h t) (p.serve h' (join s t)) := by
  induction p using Prog.induction_do generalizing s t with
  | hp a => exact refl _
  | hs β l k ih =>
    simp only [serve_seq, serve_sample, serve_map, bind_map_left, map_bind]
    exact bind (refl _) fun r => ih _ _ _
  | hc x k ih =>
    simp only [serve_seq, serve_call, map_bind]
    refine trans (bind (refl _) fun r => ih _ _ _) (trans (of_eq ?_) (bind (e x s t) fun r => refl _))
    rw [bind_map_left]
theorem pr {p p' : Prog Z V α} (e : Akin ν p p') (E : α → Prop) : (Env.random ν).Pr (E <$> p) = (Env.random ν).Pr (E <$> p') := by
  unfold Env.Pr; rw [Env.law_random, Env.law_random]; exact congrArg (fun l : PMF Prop => (l True).toReal) (e _ _ _)
end Akin

end Glaze.Game.Argument.Mirror
