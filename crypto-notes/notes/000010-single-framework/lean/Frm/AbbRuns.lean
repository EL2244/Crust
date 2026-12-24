import Frm.AbbBad
namespace Frm.Inv
open Skel Skel.Dist Comp Classical Lean.Grind
variable {Pt In HX HY K G G₂ : Type} [Field K] [Mod K G] [Mod K G₂] {u : List K} {n : Nat} (hu : All u) (pt : In → HX)
include hu

/-- **The runs on the box hand out slots.** If the adversary returns the true values, a party obtains a slot (ρ, ρ x) with
probability 1, and a slot (k, 1 / k, x / k) with probability at least 1 − 2 / |u|, where u is the sampled list. -/
theorem rounds_hand (hn : 0 < n) (i : Pt) (g : G) (g₂ : G₂) (conv : G → K) (hs : HY → K) (sc : In → HY → K) :
    ((probe i (fetch i 0 id) fun _ x v => decide (v.2.1 = v.1 * x.1)).out ((bbRound u g₂ pt g sc).box n).sys).Pr id = 1 ∧
    1 - 2 * (u.length : Rat)⁻¹ ≤ ((probe i (fetch i (0, 0) id) fun _ x v => decide (v.1 * v.2.1 = 1 ∧ v.1 * v.2.2.1 = x.1)).out
      ((ecdsaRound u g conv pt hs).box n).sys).Pr id := by
  have a := mass_all hu
  have ne := List.ne_nil_of_mem (hu.mem 0)
  have m : ∀ {β : Type} (f : K → β), ((unif u).map f).mass = 1 := fun f => (Unif.map_mass _ _).trans a
  refine ⟨?_, ?_⟩
  · have d : (bbRound u g₂ pt g sc).draw.mass = 1 := by unfold bbRound; exact mass_bind_supp a fun _ _ => m _
    refine (box_probe hn (bbRound u g₂ pt g sc) d (fun _ => trivial) i _).trans ((E_congr _ fun x => (E_congr _ fun w => ?_).trans d).trans a)
    have : w.2 + (w.1 * x - w.2) = w.1 * x := by grind
    exact congrArg ind (decide_eq_true this)
  · have d : (ecdsaRound u g conv pt hs).draw.mass = 1 := by
      unfold ecdsaRound; exact mass_bind_supp a fun _ _ => mass_bind_supp a fun _ _ => m _
    refine Rat.le_trans ?_ (le_of_eq' (box_hands hn (ecdsaRound u g conv pt hs) d i _).symm)
    have p := point hu 0
    unfold Pr at p
    have e : ∀ c : Rat, (unif u).E (fun k => c - ind (decide (k = 0))) = c - (u.length : Rat)⁻¹ := fun c => by
      have := E_add (unif u) (fun k => c - ind (decide (k = 0))) fun k => ind (decide (k = 0))
      rw [p, show (fun k : K => c - ind (decide (k = 0)) + ind (decide (k = 0))) = fun _ => c from funext fun _ => by grind, E_one ne] at this
      grind
    refine Rat.le_trans (le_of_eq' (E_one (nz_ne hu) _).symm) (E_mono _ fun x => ?_)
    simp only [ecdsaRound, E_bind, E_map]
    rw [show 1 - 2 * (u.length : Rat)⁻¹ = 1 - (u.length : Rat)⁻¹ - (u.length : Rat)⁻¹ by grind, ← e]
    refine E_mono _ fun k => ?_
    rw [show 1 - (u.length : Rat)⁻¹ - ind (decide (k = 0)) = 1 - ind (decide (k = 0)) - (u.length : Rat)⁻¹ by grind, ← e]
    refine E_mono _ fun γ => Rat.le_trans (le_of_eq' (E_one ne _).symm) (E_mono _ fun μ => ?_)
    by_cases c : k * γ = 0
    · have := ind_nonneg (decide (k = 0)); have := ind_nonneg (decide (γ = 0))
      have z : ind (decide (k = 0)) = 1 ∨ ind (decide (γ = 0)) = 1 := by
        by_cases k0 : k = 0
        · exact .inl (by simp [k0])
        · exact .inr (by rw [decide_eq_true (show γ = 0 by grind)]; rfl)
      refine Rat.le_trans ?_ (ind_nonneg _); grind
    · have := ind_nonneg (decide (k = 0)); have := ind_nonneg (decide (γ = 0))
      have t : k * (γ * (k * γ)⁻¹) = 1 ∧ k * ((μ + (γ * x - μ)) * (k * γ)⁻¹) = x := by
        have k0 : k ≠ 0 := fun z => c (by rw [z]; grind)
        have g0 : γ ≠ 0 := fun z => c (by rw [z]; grind)
        constructor <;> grind
      simp only [ecdsaLate, ne_eq, c, not_false_eq_true, t, and_self, decide_true, Bool.and_self, ind_true]
      grind

end Frm.Inv
