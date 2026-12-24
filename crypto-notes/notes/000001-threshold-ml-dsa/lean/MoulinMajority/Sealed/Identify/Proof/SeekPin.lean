import MoulinMajority.Sealed.Identify.Proof.SeekPlan
import MoulinMajority.Sealed.Proof.CountsWorld
import MoulinMajority.Sealed.Proof.SealsBase
import Common.Channels.Quantum.Proof.Relabel
/-! # Some oracles fixed, and a search in the log -/
noncomputable section
namespace MoulinMajority.Sealed.Identify.Seek
open Classical Finset Function Common Common.Threshold Common.Hop
open scoped ENNReal
variable {I Q Z α β σ : Type} {R : Q → Type} {W : Z → Type}

def pin (P : Z → Prop) (g : (z : Z) → W z) (z : Z) : Prog Z W (W z) := if P z then pure (g z) else call z
def sided (P : Z → Prop) (z : Z) : Prog (Z ⊕ Z) (Two W W) (W z) := if P z then .ask (.inr z) .ret else .ask (.inl z) .ret
theorem lazy_sided (ν : (z : Z) → PMF (W z)) (P : Z → Prop) (p : Prog Z W α) (T : (z : Z) → Option (W z)) (T' : (z : Z ⊕ Z) → Option (Two W W z))
    (h : ∀ z, T z = if P z then T' (.inr z) else T' (.inl z)) : lazy (laws ν ν) (p.via (sided P)) T' = lazy ν p T := by
  induction p generalizing T T' with
  | ret a => rfl
  | draw q k ih => exact congrArg q.bind (funext fun b => ih b T T' h)
  | ask z k ih =>
    have e := h z
    show lazy _ ((sided P z).bind fun y => (k y).via (sided P)) T' = _
    unfold sided
    by_cases c : P z
    · rw [if_pos c] at e ⊢
      show lazy _ (.ask (Sum.inr z) fun y => (k y).via (sided P)) T' = _
      rw [lazy, lazy, e]
      cases T' (.inr z) with
      | some y => exact ih y T T' h
      | none =>
        refine congrArg (ν z).bind (funext fun y => ih y _ _ fun x => ?_)
        by_cases u : x = z
        · subst u; simp [c]
        · rw [update_of_ne u, h x]; split <;> exact (@update_of_ne _ _ (fun a b => propDecidable (a = b)) _ _ (by simp [u]) _ _).symm
    · rw [if_neg c] at e ⊢
      show lazy _ (.ask (Sum.inl z) fun y => (k y).via (sided P)) T' = _
      rw [lazy, lazy, e]
      cases T' (.inl z) with
      | some y => exact ih y T T' h
      | none =>
        refine congrArg (ν z).bind (funext fun y => ih y _ _ fun x => ?_)
        by_cases u : x = z
        · subst u; simp [c]
        · rw [update_of_ne u, h x]; split <;> exact (@update_of_ne _ _ (fun a b => propDecidable (a = b)) _ _ (by simp [u]) _ _).symm
theorem via_pinned (P : Z → Prop) (g : (z : Z) → W z) (p : Prog Z W α) : (p.via (sided P)).via (Channels.Fixed.pinH g) = p.via (pin P g) := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
  | ask z k ih =>
    show ((sided P z).bind fun y => (k y).via (sided P)).via _ = (pin P g z).bind _
    unfold sided pin
    split
    · exact ih _
    · exact congrArg (Prog.ask z) (funext ih)
/-- A bound at each value of the points that P marks. -/
theorem pin_le [∀ z, Countable (W z)] (ν : (z : Z) → PMF (W z)) (P : Z → Prop) (p : Prog Z W Bool) (c : ℝ≥0∞)
    (h : ∀ g, lazy ν (p.via (pin P g)) (fun _ => none) true ≤ c) : lazy ν p (fun _ => none) true ≤ c := by
  rw [← lazy_sided ν P p _ (fun _ => none) fun _ => by simp, Channels.Quantum.lazy_split]
  have := Channels.Fixed.lazy_le_of_fixed ν (Channels.Fixed.inline (Channels.Quantum.lazyAns ν) (p.via (sided P)) fun _ => none) (pure ())
    (fun r => indB r.1) (fun _ => 0) c fun g => by
      rw [Channels.Fixed.fixed_inline, via_pinned, Common.mean_const, zero_add]
      have := h g
      rw [Channels.Quantum.lazy_eq_lawAns, ← avg_true] at this
      exact (Common.mean_map _ Prod.fst indB).symm.trans_le this
  rw [Common.mean_const, zero_add] at this
  rw [← avg_true]
  exact (Common.mean_map _ Prod.fst indB).trans_le this
variable (ν : (z : Z) → PMF (W z)) (f : Prog Z W (I × σ)) (h : (x : Q) → σ → Prog Z W (R x × σ)) (A : I → Prog Q R α) (watch : Z → Bool)
/-- If a win leaves a rare value in the log of the game's own calls, it costs a search. -/
theorem seldom_le (o : Q → Bool) (l : α → σ → Prog Z W Bool) (rare : (z : Z) → Set (W z))
    (last : ∀ a s L, Leaves (fun r => r.1 → ∃ x ∈ r.2, x.2 ∈ rare x.1) ((l a s).serve (logger watch) L))
    (v : Gains) (k n : ℕ) (ε : ℝ) (pos : 0 ≤ ε) (pr : (Game.on ν f h l).Profile o (fun _ => false) fun _ => k) (hv : v.Bounds o A)
    (few : ∀ z, watch z → (ν z).toOuterMeasure (rare z) ≤ .ofReal ε) (own : (Game.on ν f h l).Own o (onSide watch) A n) :
    (Game.on ν f h l).chance A ≤ max 0 (v.search k n ε) := by
  obtain ⟨c1, c2⟩ := tools.collides I Q α R (Game.on ν f h l) o watch A
  refine le_trans ?_ ((c2 v k n pr hv).2 rare ε pos few own)
  rw [← c1]
  simp only [Game.logged, Game.on, raise_lower]
  refine on_le_inv ν _ _ (fun a (s : σ × Hop.Seen W) => (l a s.1).serve (logger watch) s.2) A (fun _ => True) _ _
    (Rule.leaves_true _) (fun _ _ _ => Rule.leaves_true _) fun a s _ => leaves_imp (last a s.1 s.2) fun r hr e => ?_
  exact @decide_eq_true _ (propDecidable _) (hr (@of_decide_eq_true _ (propDecidable _) e))
end MoulinMajority.Sealed.Identify.Seek
