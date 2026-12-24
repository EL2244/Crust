import Proof.ManyKeys.Runs
import Spec.ManyKeys
/-! Means over uniform samples: bijections, projections, and drawing one part afresh. -/
open Sylvanite Classical ENNReal
noncomputable section
namespace Upgrade.ManyKeys
variable {Ω X Y C : Type} [Finite Ω] [Nonempty Ω] [Finite X] [Nonempty X] [Finite Y] [Nonempty Y] [Finite C] [Nonempty C]

theorem unif_apply (ω : Ω) : uniform Ω ω = (Nat.card Ω : ℝ≥0∞)⁻¹ := by
  simp [uniform, @Nat.card_eq_fintype_card _ (Fintype.ofFinite Ω)]
theorem unif_eq (X : Type) [Fintype X] [Nonempty X] : PMF.uniformOfFintype X = uniform X := by
  unfold uniform; congr; exact Subsingleton.elim _ _
theorem ex_equiv (e : Ω ≃ X) (f : X → ℝ≥0∞) : Ex (uniform Ω) (fun ω => f (e ω)) = Ex (uniform X) f := by
  simp only [Ex, unif_apply, Nat.card_congr e]
  exact e.tsum_eq fun x => (Nat.card X : ℝ≥0∞)⁻¹ * f x
theorem ex_prod (f : X × Y → ℝ≥0∞) :
    Ex (uniform (X × Y)) f = Ex (uniform X) fun x => Ex (uniform Y) fun y => f (x, y) := by
  simp only [Ex, unif_apply, ← ENNReal.tsum_mul_left, ENNReal.tsum_prod', Nat.card_prod, Nat.cast_mul, ← mul_assoc]
  rw [ENNReal.mul_inv (by simp) (by simp)]
theorem ex_inj {f : Ω → Ω} (h : f.Injective) (g : Ω → ℝ≥0∞) : Ex (uniform Ω) (fun ω => g (f ω)) = Ex (uniform Ω) g :=
  ex_equiv (.ofBijective f (Finite.injective_iff_bijective.1 h)) g

/-- `f` is the first half of a bijection with a product. -/
def Proj {Ω X : Type} (f : Ω → X) : Prop := ∃ (A : Type) (e : Ω ≃ X × A), ∀ ω, (e ω).1 = f ω

theorem Proj.ex {f : Ω → X} (h : Proj f) (g : X → ℝ≥0∞) : Ex (uniform Ω) (fun ω => g (f ω)) = Ex (uniform X) g := by
  obtain ⟨A, e, h⟩ := h
  have : Nonempty A := ⟨(e (Classical.arbitrary _)).2⟩
  have : Finite A := .of_injective (fun a => e.symm (Classical.arbitrary _, a)) fun a b k => by simpa using k
  simp only [← h]
  rw [ex_equiv e fun p => g p.1, ex_prod]; simp only [ex_const]
theorem Proj.pi {U : Type} {Ω X : U → Type} {f : ∀ u, Ω u → X u} (h : ∀ u, Proj (f u)) :
    Proj fun (ω : ∀ u, Ω u) u => f u (ω u) := by
  choose A e h using h
  exact ⟨∀ u, A u, (Equiv.piCongrRight e).trans (Equiv.arrowProdEquivProdArrow ..), fun ω => funext fun u => h u _⟩

/-- A part of the sample, where `P` holds. -/
structure Lens (Ω C : Type) (P : Ω → Prop) where
  get : Ω → C
  set : Ω → C → Ω
  keep : ∀ ω c, P ω → P (set ω c)
  get_set : ∀ ω c, P ω → get (set ω c) = c
  set_set : ∀ ω c, P ω → set (set ω c) (get ω) = ω

theorem Lens.ex {P : Ω → Prop} (l : Lens Ω C P) (f : Ω → ℝ≥0∞) :
    Ex (uniform Ω) (fun ω => if P ω then f ω else 0) =
      Ex (uniform Ω) fun ω => if P ω then Ex (uniform C) fun c => f (l.set ω c) else 0 := by
  let τ : Ω × C → Ω × C := fun p => if P p.1 then (l.set p.1 p.2, l.get p.1) else p
  have inv : τ.Involutive := fun p => by
    by_cases h : P p.1 <;> simp [τ, h, l.keep, l.get_set, l.set_set]
  have := ex_inj inv.injective fun p => if P p.1 then f p.1 else 0
  rw [ex_prod, ex_prod] at this
  simp only [ex_const] at this
  rw [← this]
  refine ex_congr _ fun ω _ => ?_
  by_cases h : P ω <;> simp [τ, h, l.keep, ex_const]

/-- The part falls into a set that does not depend on it. -/
theorem Lens.hit {P : Ω → Prop} (l : Lens Ω C P) (T : Ω → C → Prop) (g lam : Ω → ℝ≥0∞)
    (hg : ∀ ω c, P ω → g (l.set ω c) = g ω) (hT : ∀ ω c, P ω → T (l.set ω c) = T ω)
    (thin : ∀ ω, P ω → Pr (uniform C) (T ω) ≤ lam ω) :
    Ex (uniform Ω) (fun ω => if P ω ∧ T ω (l.get ω) then g ω else 0) ≤ Ex (uniform Ω) fun ω => g ω * lam ω := by
  simp only [ite_and]
  rw [l.ex fun ω => if T ω (l.get ω) then g ω else 0]
  refine ex_le _ fun ω => ?_
  split_ifs with h
  swap; · exact zero_le
  simp only [hg _ _ h, hT _ _ h, l.get_set _ _ h]
  refine le_trans (le_of_eq ?_) (mul_le_mul_right (thin ω h) _)
  rw [pr_eq_ex, ← ex_mul]; exact ex_congr _ fun c _ => by split_ifs <;> simp

theorem pr_one (c : C) : Pr (uniform C) (· = c) ≤ (Nat.card C : ℝ≥0∞)⁻¹ := by
  rw [Privacy.Pr_eq_tsum, tsum_eq_single c] <;> simp +contextual [unif_apply]

/-- One coordinate of a product. -/
theorem ex_update {U : Type} [Finite U] {Ω : U → Type} [∀ u, Finite (Ω u)] [∀ u, Nonempty (Ω u)] (u : U)
    (f : (∀ u, Ω u) → ℝ≥0∞) :
    Ex (uniform _) f = Ex (uniform _) fun ω => Ex (uniform (Ω u)) fun v => f (Function.update ω u v) := by
  simpa using Lens.ex (P := fun _ => True) ⟨(· u), fun ω v => Function.update ω u v, by simp, by simp, by simp⟩ f

end Upgrade.ManyKeys
