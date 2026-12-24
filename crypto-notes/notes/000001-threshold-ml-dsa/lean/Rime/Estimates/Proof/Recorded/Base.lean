import Common.Hops.Proof.Eval
import Common.Hops.Proof.LawVal
import Common.Tools.Mean
import Common.Tools.Prog
open Common.Hop
noncomputable section
namespace Rime.Estimates.Recorded
open Classical Finset Function Common
open scoped ENNReal
variable {I Q Z σ α β : Type} {R : Q → Type} {V : Z → Type} {g : (z : Z) → V z}
def Ends (g : (z : Z) → V z) (p : Prog Z V α) (P : α → Prop) : Prop := ∀ a ∈ (fixed g p).support, P a
theorem ends_any (p : Prog Z V α) : Ends g p fun _ => True := fun _ _ => trivial
theorem ends_pure {P : α → Prop} {a : α} (h : P a) : Ends g (pure a) P := fun b hb => by
  rw [fixed_pure, PMF.mem_support_pure_iff] at hb; exact hb ▸ h
theorem ends_bind {p : Prog Z V α} {f : α → Prog Z V β} {P : α → Prop} {P' : β → Prop} (h : Ends g p P)
    (h' : ∀ a, P a → Ends g (f a) P') : Ends g (p >>= f) P' := fun b hb => by
  rw [fixed_bind, PMF.mem_support_bind_iff] at hb
  obtain ⟨a, ha, hb⟩ := hb; exact h' a (h a ha) b hb
theorem ends_then {p : Prog Z V α} {f : α → Prog Z V β} {P' : β → Prop} (h' : ∀ a, Ends g (f a) P') : Ends g (p >>= f) P' :=
  ends_bind (ends_any p) fun a _ => h' a
theorem ends_map {p : Prog Z V α} {f : α → β} {P : α → Prop} {P' : β → Prop} (h : Ends g p P) (h' : ∀ a, P a → P' (f a)) :
    Ends g (f <$> p) P' := ends_bind (f := fun a => pure (f a)) h fun a ha => ends_pure (h' a ha)
theorem ends_ite {p p' : Prog Z V α} {b : Prop} {d : Decidable b} {P : α → Prop} (h : Ends g p P) (h' : Ends g p' P) :
    Ends g (@ite _ b d p p') P := by split_ifs <;> assumption
theorem ends_eval {p : Prog Z V α} (h : NoDraw p) : Ends g p (· = Hop.eval g p) := fun a ha => by
  rwa [fixed_eval g h, PMF.mem_support_pure_iff] at ha
theorem ends_serve {h : (x : Q) → σ → Prog Z V (R x × σ)} {Inv : σ → Prop} (step : ∀ x s, Inv s → Ends g (h x s) (Inv ·.2))
    (p : Prog Q R α) (s : σ) (hs : Inv s) : Ends g (p.serve h s) (Inv ·.2) := by
  induction p generalizing s with
  | ret a => exact ends_pure hs
  | draw q k ih => intro a ha; obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 ha; exact ih b s hs a hb
  | ask x k ih => exact ends_bind (step x s hs) fun r hr => ih r.1 r.2 hr
theorem fixed_via {Z' : Type} {V' : Z' → Type} {r : (z : Z') → Prog Z V (V' z)} (hr : ∀ z, NoDraw (r z)) (p : Prog Z' V' α) :
    fixed g (p.via r) = fixed (fun z => Hop.eval g (r z)) p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg q.bind (funext ih)
  | ask z k ih =>
    refine (fixed_bind g (r z) _).trans ?_
    rw [fixed_eval g (hr z), PMF.pure_bind]; exact ih _
theorem true_le {p p' p'' : Prog Z V Bool} (n : NoDraw p) (n' : NoDraw p') (n'' : NoDraw p'')
    (h : Hop.eval g p = true → Hop.eval g p' = true ∨ Hop.eval g p'' = true) : fixed g p true ≤ fixed g p' true + fixed g p'' true := by
  rw [fixed_eval g n, fixed_eval g n', fixed_eval g n'']
  cases e : Hop.eval g p
  · simp
  · rcases h e with e' | e' <;> simp [e']
theorem last_le [∀ z, Countable (V z)] (ν : (z : Z) → PMF (V z)) {f : Prog Z V (I × σ)} {h : (x : Q) → σ → Prog Z V (R x × σ)}
    {l l' l'' : α → σ → Prog Z V Bool} (Inv : ((z : Z) → V z) → σ → Prop) (first : ∀ g, Ends g f (Inv g ·.2))
    (step : ∀ g x s, Inv g s → Ends g (h x s) (Inv g ·.2))
    (last : ∀ g a s, Inv g s → fixed g (l a s) true ≤ fixed g (l' a s) true + fixed g (l'' a s) true) (A : I → Prog Q R α) :
    (Game.on ν f h l).chance A ≤ (Game.on ν f h l').chance A + (Game.on ν f h l'').chance A := by
  rw [chance_on, chance_on, chance_on, ← ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, PMF.apply_ne_top _ _⟩) ?_
  have := lazy_le ν (play f h l A) (play f h l' A) (play f h l'' A) 1 0 fun g => by
    have e (l : α → σ → Prog Z V Bool) : fixed g (play f h l A) true =
        avg (fixed g (f >>= fun y => (A y.1).serve h y.2)) fun r => fixed g (l r.1 r.2) true := by
      rw [← bind_true, ← fixed_bind]; exact congrArg (fixed g · true) (Law.bind_assoc f _ _).symm
    rw [e, e, e, one_mul, add_zero]
    refine (avg_le_avg fun r hr => last g r.1 r.2 (ends_bind (first g) (fun y hy => ends_serve (step g) _ _ hy) r hr)).trans ?_
    exact (mean_add _ _ _).le
  simpa using this
theorem chance_false [∀ z, Countable (V z)] (ν : (z : Z) → PMF (V z)) (f : Prog Z V (I × σ)) (h : (x : Q) → σ → Prog Z V (R x × σ))
    (A : I → Prog Q R α) : (Game.on ν f h fun _ _ => pure false).chance A = 0 := by
  have := play_map f h (fun _ _ => (pure () : Prog Z V Unit)) (fun _ => false) A
  rw [chance_on]
  have k := lazy_le ν (play f h (fun _ _ => pure false) A) (pure false) (pure false) 0 0 fun g => by
    refine le_of_eq_of_le ?_ zero_le
    show fixed g (play f h (fun a s => (fun _ => false) <$> (pure () : Prog Z V Unit)) A) true = 0
    rw [this, fixed_map, map_true]; simp [indB, avg]
  simpa [lazy_pure] using congrArg ENNReal.toReal (le_antisymm (k.trans (by simp [lazy_pure])) zero_le)
theorem last_le₂ [∀ z, Countable (V z)] (ν : (z : Z) → PMF (V z)) {f : Prog Z V (I × σ)} {h : (x : Q) → σ → Prog Z V (R x × σ)}
    {l l' : α → σ → Prog Z V Bool} (Inv : ((z : Z) → V z) → σ → Prop) (first : ∀ g, Ends g f (Inv g ·.2))
    (step : ∀ g x s, Inv g s → Ends g (h x s) (Inv g ·.2)) (n : ∀ a s, NoDraw (l a s)) (n' : ∀ a s, NoDraw (l' a s))
    (last : ∀ g a s, Inv g s → Hop.eval g (l a s) = true → Hop.eval g (l' a s) = true) (A : I → Prog Q R α) :
    (Game.on ν f h l).chance A ≤ (Game.on ν f h l').chance A := by
  have := last_le ν (l := l) (l' := l') (l'' := fun _ _ => pure false) Inv first step
    (fun g a s i => true_le (n a s) (n' a s) (noDraw_pure _) fun e => .inl (last g a s i e)) A
  rwa [chance_false, add_zero] at this
end Rime.Estimates.Recorded
