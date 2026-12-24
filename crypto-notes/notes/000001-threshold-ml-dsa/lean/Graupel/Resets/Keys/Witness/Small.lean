import Graupel.Adaptive.Keys.Witness.Limit
import Graupel.Resets.Keys.Witness.MoreSpec
import Graupel.Resets.Witness.Bound
/-! # Graupel under copies, after influenced keys: the size of the bounds, proved -/
noncomputable section
namespace Graupel.Resets.After.More
open Classical Finset Function Common Graupel.Falls
open Graupel.Adaptive.Control (Long Bad top fixed_false pr_false no_advantage refused no_forgery)
open Graupel.Key (leaves_run leaves_served)
open Graupel.Adaptive.After.Control (no_lower no_key no_dealt no_ideal bad_none void_long)
open Graupel.Adaptive.After (Dealt.table Ideal.table)
variable {S : Source} {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party)
theorem staged_last {I I' Q Q' α α' C D Z σ τ : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type} {ν : (z : Z) → PMF (V z)}
    {host last lost first early choose move} {P : α → Prop} {P' : α' → Prop} (l : P' lost) (h : ∀ a s, P a → Leaves P' (last a s)) (a s) (p : P a) :
    Leaves P' ((staged (I := I) (I' := I') (Q := Q) (Q' := Q') (R := R) (R' := R') (C := C) (D := D) (σ := σ) (τ := τ) ν host last lost first early choose move).last a s) := by
  rcases s with _ | ⟨_ | _, s⟩
  exacts [l, l, h a s p]
/-- Each output of A has a long response. Its moves, choice and change are free. -/
def Junk (A : Adversary S E) : Prop := ∀ y, Leaves (fun f : Bytes × Sig => Long f.2) (A y)
attribute [local irreducible] Leaves in
theorem central_bad {A : Adversary S E} (h : Junk A) (i) : Leaves Bad (central F T N C A i) := by
  have a : ∀ i, Leaves Bad ((front S F T N C).run A i) := leaves_run (front S F T N C) h (staged_last bad_none fun f s l => by
    unfold Leaves
    show Bad (if Common.weight f.2.h ≤ 55 then some f else none)
    split_ifs
    exacts [by rintro _ ⟨rfl⟩; exact l, nofun])
  have b : ∀ i, Leaves Bad ((imitate S F T N C).run ((front S F T N C).run A) i) :=
    leaves_run (imitate S F T N C) a (staged_last bad_none fun a s h => by unfold Leaves; exact h)
  exact leaves_run (toSign S E T) b (staged_last bad_none fun a s h => by unfold Leaves; exact h) i
instance (x : PrfCall) : Nonempty x.Ans := ⟨x.2.dist.support_nonempty.some⟩
theorem prf0 {A : Adversary S E} (h : Junk A) (rel) : advPrf F T N C A rel = 0 := by
  refine no_advantage (Graupel.prf F) (fun b _ _ => by cases b <;> rfl) (leaves_run (toPrf S F T N C (rule F C rel)) h (fun a s h => ?_) ())
  refine Leaves.bind (P := Not) ?_ fun ok n => ?_
  · exact (refused _ _ _ (.inl h)).bind fun r n e => n e.1
  show decide _ = false
  simp only [decide_eq_false_iff_not]; exact fun e => n e.2.2.1
theorem idle_junk (c : S.Choice) (d) : Junk (idle (E := E) c d) := fun _ _ _ => void_long
theorem idle_collision (c : S.Choice) (d) : advCollision F T N C (idle c d) = 0 := by
  unfold advCollision Graupel.collision odds
  rw [fixed_false]; · rfl
  refine Leaves.bind (P := (· = none)) ?_ fun o h => by subst h; show decide _ = false; simp
  unfold Layer.run aside
  refine Leaves.bind (P := fun r => r.1 = none) (leaves_served (P := (· = none)) _ ?_ _) fun r h => (show r.1 = none from h)
  refine Leaves.bind (P := fun y : Given E × (toCollision S F T N C).σ => y.2.2 = [] ∧ y.2.1.chosen = false)
    (Leaves.map _ (Leaves.map _ (.of_forall (fun _ => ⟨rfl, rfl⟩) _))) fun y h => ?_
  obtain ⟨v, ⟨a, b, κ, w⟩, l⟩ := y
  obtain ⟨rfl, rfl⟩ : l = [] ∧ a = false := h
  exact fun _ => rfl
attribute [local irreducible] Leaves central advGenerator advLock advForgery Dealt.table Ideal.table bound advCollision advPrf
/-- For each adversary with such outputs, on any moves, choice and change, only the term on collisions is left beside the floor. -/
theorem floor_dealer {A : Adversary dealer E} (h : Junk A) (rel ε q M) :
    limit F T N C A Adaptive.After.dealt Dealt.table rel ε q M = bound (calls q M) ε (advCollision F T N C A) 0 0 := by
  have c := central_bad F T N C h
  show bound _ _ (advPrf F T N C A rel + _) (_ + advGenerator rel _ (central F T N C A) + advLock rel _ (central F T N C A)) (_ * advForgery rel _ (central F T N C A)) = _
  rw [prf0 F T N C h, no_dealt rel c, (no_lower _ c rel).1, (no_lower _ c rel).2, no_key _ c, add_zero, add_zero, mul_zero, zero_add]
theorem floor_ideal {A : Adversary ideal E} (h : Junk A) (rel ε q M) :
    limit F T N C A Adaptive.After.drawn Ideal.table rel ε q M = bound (calls q M) ε (advCollision F T N C A) 0 0 := by
  have c := central_bad F T N C h
  show bound _ _ (advPrf F T N C A rel + _) (_ + advGenerator rel _ (central F T N C A) + advLock rel _ (central F T N C A)) (_ * advForgery rel _ (central F T N C A)) = _
  rw [prf0 F T N C h, no_ideal rel c, (no_lower _ c rel).1, (no_lower _ c rel).2, no_key _ c, add_zero, add_zero, mul_zero, zero_add]
theorem small : Small := fun _ F T N C d rel => by
  refine ⟨?_, fun c => ?_⟩
  · rw [floor_dealer F T N C (idle_junk _ d), idle_collision]; exact Resets.Sizes.claims.2.1.2.2
  · rw [floor_ideal F T N C (idle_junk _ d), idle_collision]; exact Resets.Sizes.claims.2.1.2.2
end Graupel.Resets.After.More
