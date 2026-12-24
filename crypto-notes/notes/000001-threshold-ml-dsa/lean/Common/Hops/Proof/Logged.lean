import Common.Hops.Proof.Basic
import Common.Hops.Proof.BoxEnd
import Common.Hops.Proof.LawVal
import Common.Hops.Proof.Tools
/-! # A win that shows a collision in the log -/
noncomputable section
namespace Common.Hop
open Classical Function
open scoped ENNReal
variable {I Q Z α β γ σ τ D : Type} {R : Q → Type} {V : Z → Type} (ν : (z : Z) → PMF (V z))
theorem leaves_imp {P P' : α → Prop} {p : Prog Q R α} (h : Leaves P p) (i : ∀ a, P a → P' a) : Leaves P' p := by
  induction p with
  | ret a => exact i a h
  | draw p k ih => exact fun b => ih b (h b)
  | ask x k ih => exact fun r => ih r (h r)
variable (f : Prog Z V (I × σ)) (h : (x : Q) → σ → Prog Z V (R x × σ)) (l : α → σ → Prog Z V β) (A : I → Prog Q R α)
theorem leaves_serve {Inv : σ → Prop} (step : ∀ x s, Inv s → Leaves (fun r => Inv r.2) (h x s)) (p : Prog Q R α) (s : σ)
    (i : Inv s) : Leaves (fun r => Inv r.2) (p.serve h s) := by
  induction p generalizing s with
  | ret a => exact i
  | draw q k ih => exact fun b => ih b s i
  | ask x k ih => exact leaves_bind (step x s i) fun r => ih r.1 r.2
theorem on_le_inv (Inv : σ → Prop) (E E' : β → Bool) (first : Leaves (fun r => Inv r.2) f)
    (step : ∀ x s, Inv s → Leaves (fun r => Inv r.2) (h x s)) (last : ∀ a s, Inv s → Leaves (fun b => E b → E' b) (l a s)) :
    (Game.on ν f h fun a s => E <$> l a s).chance A ≤ (Game.on ν f h fun a s => E' <$> l a s).chance A := by
  rw [chance_on, chance_on, Rule.play_map, Rule.play_map]
  exact ENNReal.toReal_mono (PMF.apply_ne_top _ _) (Rule.lazy_le ν (leaves_bind first fun y i =>
    leaves_bind (leaves_serve h step (A y.1) y.2 i) fun r => last r.1 r.2) _)
variable (watch : Z → Bool)
/-- If a win of the game leaves two equal marks in the log of its own calls, the game is won no more often than a collision
is found. -/
theorem collide_le (o : Q → Bool) (l : α → σ → Prog Z V Bool) (mark : (z : Z) → V z → D) (Inv : σ → Seen V → Prop)
    (first : Leaves (fun r => Inv r.1.2 r.2) (f.serve (logger watch) []))
    (ora : ∀ x s L, o x → Inv s L → Leaves (fun r => Inv r.2 L) (h x s))
    (step : ∀ x s L, ¬ o x → Inv s L → Leaves (fun r => Inv r.1.2 r.2) ((h x s).serve (logger watch) L))
    (last : ∀ a s L, Inv s L → Leaves (fun r => r.1 → ¬ Apart mark r.2) ((l a s).serve (logger watch) L))
    (v : Gains) (k n : ℕ) (γ : ℝ) (hγ : 0 ≤ γ) (pr : (Game.on ν f h l).Profile o (fun _ => false) fun _ => k) (hv : v.Bounds o A)
    (sp : Spread (Game.on ν f h l) watch mark γ) (own : (Game.on ν f h l).Own o (onSide watch) A n) :
    (Game.on ν f h l).chance A ≤ v.collide k n γ := by
  obtain ⟨c1, c2⟩ := Rule.collides plays fixes splits I Q α R (Game.on ν f h l) o watch A
  refine le_trans ?_ (((c2 v k n pr hv).1 D mark γ hγ sp).1 own)
  rw [← c1]
  simp only [Game.logged, Game.on, raise_lower]
  refine on_le_inv ν _ _ (fun a (s : σ × Seen V) => (l a s.1).serve (logger watch) s.2) A (fun s => Inv s.1 s.2) _ _
    (leaves_bind first fun _ i => i) (fun x s i => ?_) fun a s i => leaves_imp (last a s.1 s.2 i) fun r hr e => ?_
  · split_ifs with e
    · exact leaves_bind (ora x s.1 s.2 e i) fun _ i => i
    · exact leaves_bind (step x s.1 s.2 e i) fun _ i => i
  · exact @decide_eq_true _ (propDecidable _) (hr (@of_decide_eq_true _ (propDecidable _) e))
omit l in
theorem Tools.collide_le (_ : Tools) : type_of% (collide_le (D := D) ν f h A watch) := Hop.collide_le ν f h A watch
end Common.Hop
