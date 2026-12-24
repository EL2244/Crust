import Common.OracleGames.Proof.ReprogramLaw
import Common.Prog
import Common.Laws
/-! # The game Reprogram: the oracle drawn whole on a finite set of points -/
noncomputable section
namespace Common.Reprogram
open Classical Function
variable {X S Y α : Type} [Fintype Y] [Nonempty Y]

theorem unif_prod {A B γ : Type} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] (F : A × B → PMF γ) :
    (unif (A × B)).bind F = (unif A).bind fun a => (unif B).bind fun b => F (a, b) := by
  ext c
  simp only [PMF.bind_apply, PMF.uniformOfFintype_apply, tsum_fintype, Fintype.sum_prod_type, Fintype.card_prod,
    Nat.cast_mul, Finset.mul_sum, ← mul_assoc]
  rw [ENNReal.mul_inv (by simp) (by simp)]
theorem unif_equiv {A B γ : Type} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] (e : A ≃ B) (F : B → PMF γ) :
    ((unif A).bind fun a => F (e a)) = (unif B).bind F := by
  ext c
  simp only [PMF.bind_apply, PMF.uniformOfFintype_apply, tsum_fintype, Fintype.card_congr e]
  exact e.sum_comp fun b => ((Fintype.card B : ENNReal))⁻¹ * F b c
/-- Swaps a value with the entry of a function at i. -/
def swapAt {I : Type} [DecidableEq I] (i : I) : Y × (I → Y) ≃ Y × (I → Y) :=
  Function.Involutive.toPerm (fun z => (z.2 i, update z.2 i z.1)) fun z => by simp
/-- A uniform function with a new uniform value at i is a uniform function. -/
theorem unif_update {I γ : Type} [Fintype I] [DecidableEq I] (i : I) (F : (I → Y) → PMF γ) :
    ((unif Y).bind fun y => (unif (I → Y)).bind fun f => F (update f i y)) =
      (unif (I → Y)).bind F := by
  rw [← unif_prod fun z : Y × (I → Y) => F (update z.2 i z.1)]
  refine (unif_equiv (swapAt i) fun z : Y × (I → Y) => F z.2).trans ?_
  rw [unif_prod fun z : Y × (I → Y) => F z.2]
  exact PMF.bind_const (unif Y) ((unif (I → Y)).bind F)

/-- The table's values, and else those of g. -/
def atop (T : X → Option Y) (g : X → Y) : X → Y := fun x => (T x).getD (g x)
omit [Fintype Y] [Nonempty Y] in
theorem atop_update (T : X → Option Y) (g : X → Y) (x : X) (y : Y) :
    atop (update T x (some y)) g = update (atop T g) x y := by
  funext x'
  by_cases e : x' = x
  · subst e; simp [atop]
  · simp [atop, update_of_ne e]
omit [Fintype Y] [Nonempty Y] in
theorem atop_extend {T : X → Option Y} {s : Finset X} {x : X} (hx : x ∈ s) (h : T x = none) (y0 y : Y) (f : s → Y) :
    atop T (extend s y0 (update f ⟨x, hx⟩ y)) = update (atop T (extend s y0 f)) x y := by
  funext x'
  by_cases e : x' = x
  · subst e; simp [atop, extend, h, hx]
  · rw [update_of_ne e]
    by_cases hs : x' ∈ s
    · simp only [atop, extend, hs, dif_pos]
      rw [update_of_ne fun c => e (congrArg Subtype.val c)]
    · simp only [atop, extend, hs, dif_neg, not_false_eq_true]

theorem law_atop (s : Finset X) (y0 : Y) (new : Bool) (D : Player X S Y α) : ∀ T : X → Option Y, Inside s D →
    law new D T = (unif (s → Y)).bind fun f => lawOn new D (atop T (extend s y0 f)) := by
  induction D with
  | ret a => intro T _; simp only [law, lawOn, PMF.bind_const]
  | draw p k ih =>
    intro T h
    simp only [law, lawOn]
    rw [PMF.bind_comm]
    exact bind_congr_support p fun b hb => ih b T (h b hb)
  | ask x k ih =>
    intro T h
    cases x with
    | ask x =>
      obtain ⟨hx, h⟩ := h
      cases e : T x with
      | some y =>
        have o (g : X → Y) : atop T g x = y := by simp [atop, e]
        simp only [law, lawOn, e, o]
        exact ih y T (h y)
      | none =>
        refine (law_ask_none new k e).trans (Eq.trans ?_ (unif_update (⟨x, hx⟩ : s) _))
        refine congrArg _ (funext fun y => ?_)
        rw [ih y _ (h y)]
        refine congrArg _ (funext fun f => ?_)
        simp only [lawOn, atop_extend hx e, atop_update, update_self]
    | set p =>
      simp only [law, lawOn]
      refine Eq.trans ?_ (PMF.bind_comm _ _ _)
      refine bind_congr_support p fun z hz => ?_
      refine Eq.trans ?_ (PMF.bind_comm _ _ _)
      refine congrArg _ (funext fun y => ?_)
      rw [ih z _ (h z hz).2]
      cases new with
      | false => rfl
      | true => simp only [if_true, atop_update]

theorem whole : Whole := fun _ _ _ _ _ _ s y0 D new h => law_atop s y0 new D (fun _ => none) h
end Common.Reprogram
