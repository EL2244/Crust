import Common.Hops.Proof.LawVal
import Common.Hops.Proof.LawComp
import Ml87.Common.Hops.Proof.Basic
-- A copy of `Common.Hops.Proof.On` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # Games on oracles: simulations, routes and composed layers -/
noncomputable section
namespace Common.Hop
open Classical Function
open scoped ENNReal
variable {I Q α I' Q' α' Z Z' σ τ β : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type} {V' : Z' → Type}

/-- A simulation at each fixed table, with a third game and a constant for what it does not cover. -/
theorem on_le [∀ z, Countable (V z)] (ν : (z : Z) → PMF (V z)) {f : Prog Z V (I × σ)} {h : (x : Q) → σ → Prog Z V (R x × σ)}
    {l : α → σ → Prog Z V Bool} {f' : Prog Z V (I × τ)} {h' : (x : Q) → τ → Prog Z V (R x × τ)} {l' : α → τ → Prog Z V Bool}
    (Rel : ((z : Z) → V z) → σ → τ → Prop)
    (first : ∀ g F F', (∀ i s t, Rel g s t → F (i, s) ≤ F' (i, t)) → avg (fixed g f) F ≤ avg (fixed g f') F')
    (step : ∀ g x s t F F', Rel g s t → (∀ r s' t', Rel g s' t' → F (r, s') ≤ F' (r, t')) →
      avg (fixed g (h x s)) F ≤ avg (fixed g (h' x t)) F')
    (last : ∀ g a s t, Rel g s t → fixed g (l a s) true ≤ fixed g (l' a t) true) (A : I → Prog Q R α) :
    (Game.on ν f h l).chance A ≤ (Game.on ν f' h' l').chance A := by
  rw [chance_on, chance_on]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  have := lazy_le ν (play f h l A) (play f' h' l' A) (pure false) 1 0 fun g => by
    rw [play, play, fixed_bind, fixed_bind, bind_true, bind_true]
    simp only [fixed_run, one_mul, add_zero]
    exact (first g _ _ fun i s t r => val_le_rel (Rel g) (last g) (step g) (A i) s t r).trans le_self_add
  simpa [lazy_pure] using this
theorem via_play (r : (z : Z) → Prog Z' V' (V z)) (f : Prog Z V (I × σ)) (h : (x : Q) → σ → Prog Z V (R x × σ))
    (l : α → σ → Prog Z V β) (A : I → Prog Q R α) :
    (play f h l A).via r = play (f.via r) (fun x s => (h x s).via r) (fun a s => (l a s).via r) A := by
  simp only [play, via_bind, via_serve]
/-- A route that keeps the distribution of each program keeps the probability. The parts of Tables give such routes. -/
theorem on_via {ν : (z : Z) → PMF (V z)} {ν' : (z : Z') → PMF (V' z)} (r : (z : Z) → Prog Z' V' (V z))
    (keep : ∀ p : Prog Z V Bool, lazy ν' (p.via r) (fun _ => none) = lazy ν p fun _ => none) (f : Prog Z V (I × σ))
    (h : (x : Q) → σ → Prog Z V (R x × σ)) (l : α → σ → Prog Z V Bool) (A : I → Prog Q R α) :
    (Game.on ν' (f.via r) (fun x s => (h x s).via r) fun a s => (l a s).via r).chance A = (Game.on ν f h l).chance A := by
  rw [chance_on, chance_on, ← via_play, keep]
theorem chance_nonneg (Γ : Game I R α) (A : I → Prog Q R α) : 0 ≤ Γ.chance A := ENNReal.toReal_nonneg
theorem chance_comp (L : Layer I R α I' R' α') (Γ : Game I' R' α') (A : I → Prog Q R α) :
    Game.chance (L.comp Γ) A = Γ.chance (L.run A) := by unfold Game.chance; rw [composes]

/-! ## A layer over a game, as one game -/
/-- The second family of oracles. -/
def second {Z₀ : Type} {V₀ : Z₀ → Type} (p : Prog Z V β) : Prog (Z₀ ⊕ Z) (Two V₀ V) β := p.via fun z => call (Sum.inr z)
/-- The game's host answers the layer's calls, and the layer's private calls go to the first family. -/
def under {Z₀ : Type} (V₀ : Z₀ → Type) (h : (x : Q') → τ → Prog Z V (R' x × τ)) :
    (y : Q' ⊕ Z₀) → τ → Prog (Z₀ ⊕ Z) (Two V₀ V) (Two R' V₀ y × τ)
  | .inl x, t => second (h x t)
  | .inr z, t => .ask (.inl z) fun v => .ret (v, t)
theorem raise_right {Z₀ : Type} {V₀ : Z₀ → Type} (p : Prog Z V β) : raise (right (V₀ := V₀) (lower p)) = second p := by
  induction p with
  | ret a => rfl
  | draw p k ih => exact congrArg _ (funext ih)
  | ask z k ih => exact congrArg (Prog.ask (Sum.inr z)) (funext ih)
theorem comp_on (L : Layer I R α I' R' α') (ν : (z : Z) → PMF (V z)) (f : Prog Z V (I' × τ))
    (h : (x : Q') → τ → Prog Z V (R' x × τ)) (l : α' → τ → Prog Z V Bool) (A : I → Prog Q R α) :
    (Game.on ν f h l).chance (L.run A) = (Game.on (laws L.ν ν)
      (second f >>= fun y => (fun r => (r.1.1, r.1.2, r.2)) <$> (L.first y.1).serve (under L.V h) y.2)
      (Law.nest L.host (under L.V h))
      fun a s => (L.last a s.1).serve (under L.V h) s.2 >>= fun r => second (l r.1 r.2)).chance A := by
  have e : (fun y t => raise ((Game.on ν f h l).inner L.V y t)) = under L.V h := by
    funext y t; rcases y with x | z
    · exact raise_right _
    · rfl
  have e' {γ : Type} (p : Prog (Q' ⊕ L.Z) (Two R' L.V) γ) (t : τ) :
      raise (p.serve ((Game.on ν f h l).inner L.V) t) = p.serve (under L.V h) t := (raise_serve ..).trans (congrArg (p.serve · t) e)
  rw [← chance_comp, chance_eq, chance_on]
  congr 3
  unfold Game.play
  congr 1
  · exact (raise_bind ..).trans (congrArg₂ _ (raise_right f) (funext fun y => (raise_map ..).trans (congrArg _ (e' ..))))
  · funext x s; exact (raise_map ..).trans (congrArg _ (e' ..))
  · funext a s; exact (raise_bind ..).trans (congrArg₂ _ (e' ..) (funext fun r => raise_right _))

variable {h h' : (x : Q) → σ → PMF (R x × σ)} {fin fin' : α → σ → ℝ≥0∞}
end Common.Hop
