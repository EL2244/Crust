import Common.Hops.Proof.LawVal
import Rime.Mldsa87.Proof.ToolSpec
open Common.Hop
noncomputable section
namespace Rime.Kit
open Classical Function Common
variable {Q α β Z σ : Type} {R : Q → Type} {V : Z → Type} {ν : (z : Z) → PMF (V z)} {own : Z → Prop}

def Tied (own : Z → Prop) (S : Set Z) (T T' : Tab V) : Prop := (∀ z, ¬ own z → T z = T' z) ∧ ∀ z ∈ S, own z → T' z = none
theorem Tied.mono {S S' : Set Z} {T T' : Tab V} (h : Tied own S T T') (l : S' ⊆ S) : Tied own S' T T' :=
  ⟨h.1, fun z hz => h.2 z (l hz)⟩
theorem turns_bind {P : α → Set Z → Prop} {S : Set Z} {p p' : Prog Z V α} (h : Turns ν own P S p p') (K K' : α × Tab V → PMF β)
    (e : ∀ a S U U', P a S → Tied own S U U' → K (a, U) = K' (a, U')) :
    ∀ T T', Tied own S T T' → (lazyT ν p T).bind K = (lazyT ν p' T').bind K' := by
  induction h with
  | ret h => intro T T' t; rw [lazyT_ret, lazyT_ret, PMF.pure_bind, PMF.pure_bind]; exact e _ _ _ _ h t
  | draw _ ih =>
    intro T T' t; rw [lazyT_draw, lazyT_draw, PMF.bind_bind, PMF.bind_bind]
    exact congrArg _ (funext fun b => ih b T T' t)
  | @ask S z k k' hz _ ih =>
    intro T T' t
    cases c : T' z with
    | some v => rw [lazyT_ask_some _ c, lazyT_ask_some _ ((t.1 z hz).trans c)]; exact ih v T T' t
    | none =>
      rw [lazyT_ask_none _ c, lazyT_ask_none _ ((t.1 z hz).trans c), PMF.bind_bind, PMF.bind_bind]
      refine congrArg _ (funext fun v => ih v _ _ ⟨fun y hy => ?_, fun y hy o => ?_⟩)
      · by_cases d : y = z
        · subst d; rw [update_self, update_self]
        · rw [update_of_ne d, update_of_ne d, t.1 y hy]
      · rw [update_of_ne (by rintro rfl; exact hz o), t.2 y hy o]
  | @cell S z k k' hz hS _ ih =>
    intro T T' t
    rw [lazyT_draw, lazyT_ask_none _ (t.2 z hS hz), PMF.bind_bind, PMF.bind_bind]
    refine congrArg _ (funext fun v => ih v _ _ ⟨fun y hy => ?_, fun y hy o => ?_⟩)
    · rw [update_of_ne (by rintro rfl; exact hy hz), t.1 y hy]
    · rw [update_of_ne hy.2, t.2 y hy.1 o]
theorem inLaw_bind {P : α → Set Z → Prop} {S : Set Z} {p p' : Prog Z V α} (h : TurnsInLaw ν own P S p p')
    {f f' : α → Prog Z V β} (e : ∀ a S U U', P a S → Tied own S U U' → lazy ν (f a) U = lazy ν (f' a) U') {T T' : Tab V}
    (t : Tied own S T T') : lazy ν (p >>= f) T = lazy ν (p' >>= f') T' := by
  obtain ⟨p₀, same, h⟩ := h
  rw [lazy_bind, lazy_bind, same]
  exact turns_bind h _ _ e T T' t
theorem draws : Draws := by
  intro I Q α Z σ R V ν f f' h h' l l' own free Inv A first step last
  have run (p : Prog Q R α) : ∀ s T T', Inv s → Tied own (free s) T T' →
      lazy ν (p.serve h s >>= fun r => l r.1 r.2) T = lazy ν (p.serve h' s >>= fun r => l' r.1 r.2) T' := by
    induction p with
    | ret a =>
      intro s T T' i t
      have := inLaw_bind (last a s i) (f := pure) (f' := pure) (fun _ _ _ _ _ _ => rfl) t
      rw [lazy_bind, lazy_bind] at this
      exact (lazy_eq_map (l a s) T).trans (this.trans (lazy_eq_map (l' a s) T').symm)
    | draw q k ih => exact fun s T T' i t => congrArg q.bind (funext fun b => ih b s T T' i t)
    | ask x k ih =>
      intro s T T' i t
      refine (congrArg (lazy ν · T) (Law.bind_assoc (h x s) _ _)).trans
        (Eq.trans ?_ (congrArg (lazy ν · T') (Law.bind_assoc (h' x s) _ _)).symm)
      exact inLaw_bind (step x s i) (fun r _ U U' m t => ih r.1 r.2 U U' m.1 (t.mono m.2)) t
  rw [chance_on, chance_on, play, play]
  rw [inLaw_bind first (fun r _ U U' m t => run (A r.1) r.2 U U' m.1 (t.mono m.2)) ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩]

end Rime.Kit
