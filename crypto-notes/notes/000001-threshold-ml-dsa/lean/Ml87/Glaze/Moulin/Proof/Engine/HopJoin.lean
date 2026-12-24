import Ml87.Glaze.Moulin.Proof.Engine.HopString
import Ml87.Glaze.Moulin.Proof.Engine.HopView
-- A copy of `Moulin.Proof.Engine.HopJoin`, cut to what is used here, with no constant changed.
open Common Common.Subgaussian Moulin.Base
noncomputable section
namespace Moulin.Engine.Hop
open Classical Finset Function
open Common.Subgaussian (pi)
open Moulin.Engine.Hint (upto)
open scoped ENNReal
variable {G : Setup} {F : Face G} {α β : Type} (H : Bytes → Out) (ρ : Rules G) (𝒜 : Adv F α) (U : Upper F)
  (event : α → U.σ → Prop) (i : ℕ) (back : Bool)

def val (s : Crs G) (own : Code G) : ℝ≥0∞ := distM H (solve ρ 𝒜 U event i back s own) true
def only (j : Party G) (own : Code G) : Code G := fun D h x => if h ≠ j then failure else own D h x
theorem View.only_self {s : Crs G} {j : Party G} {V : Code G → ℝ≥0∞} (h : View s j V) (own : Code G) :
    V (only j own) = V own := h.seat _ _ fun _ => funext fun _ => if_neg (not_not.2 rfl)
theorem View.only_ne {s : Crs G} {j k : Party G} {V : Code G → ℝ≥0∞} (h : View s j V) (hk : j ≠ k)
    (own : Code G) : V (only k own) = 0 := (h.seat _ _ fun _ => funext fun _ => if_pos hk).trans h.fail
theorem chance_bind (p : M β) (f : β → M Bool) :
    distM H (p >>= f) true = mean (lawOf (askLaw H) p) fun v => distM H (f v) true := by
  rw [lawM_bind, lawM_eq H p, PMF.bind_apply]; rfl
theorem won_eq (own : Code G) :
    won H ρ 𝒜 U event i back own = (mean strLaw fun s => val H ρ 𝒜 U event i back s own).toReal := by
  unfold won PrM val
  rw [chance_bind, law_string]
theorem lwe_eq (d N k m : ℕ) (D : (Fin m → Fin k → O) → (Fin m → O) → M Bool) : lwe H d N k m D =
    |(mean (mats d N k m) fun A => mean (Subgaussian.pi fun _ => bell d) fun s => mean (Subgaussian.pi fun _ => bell d) fun e =>
        distM H (D A fun i => pos N (∑ j, A i j * s j + e i)) true).toReal -
      (mean (mats d N k m) fun A => mean (Subgaussian.pi fun _ => even d N) fun b => distM H (D A b) true).toReal| := by
  unfold lwe PrM mats
  simp only [chance_bind, law_each, law_even, law_bell]
variable {H ρ U event} (hI : Isolates) (hS : Setting H ρ U event)
include hI hS
theorem val_views {s : Crs G} (hs : s.Rings) : ∃ (τ : Type) (pre : PMF τ) (V : τ → Code G → ℝ≥0∞),
    (∀ own, val H ρ 𝒜 U event i back s own = mean pre (V · own)) ∧
      ∀ t ∈ pre.support, V t = 0 ∨ ∃ j ∉ G.C, View s j (V t) := by
  obtain ⟨σ, pre, h, g, -, hok, hval⟩ := hI G F α H ρ 𝒜 U event hS i back s hs
  refine ⟨_, pre, fun t own => t.elim 0 fun y => worth true h (y.1.run y.2.1 own) y.2.2 g, hval, ?_⟩
  rintro (_ | y) ht
  · exact .inl rfl
  · obtain ⟨hD, π, hπ⟩ := hok y ht
    exact .inr ⟨_, (honest_of_ok hD).2, view_worth h y.2.2 g y.1 y.2.1 hD hπ⟩
theorem branch (A : PMF β) (T : Crs G → β → Crs G)
    (hT : ∀ φ, mean strLaw (fun s => mean A fun a => φ (T s a)) = mean strLaw φ) (X : Crs G → β → PMF (Code G)) (own : Code G)
    (h : ∀ s a, ∀ j ∉ G.C, ∀ V, View (T s a) j V → mean (X s a) V = V own) :
    mean strLaw (fun s => mean A fun a => mean (X s a) (val H ρ 𝒜 U event i back (T s a))) =
      mean strLaw fun s => val H ρ 𝒜 U event i back s own := by
  have h0 := (hT fun s => if s.Rings then 0 else 1).trans
    ((mean_eq_zero_iff strLaw _).2 fun s hs => if_pos (rings_of_mem hs))
  rw [← hT fun s => val H ρ 𝒜 U event i back s own]
  refine Base.mean_congr _ fun s hs => Base.mean_congr _ fun a ha => ?_
  have hr : (T s a).Rings := by
    by_contra hn
    exact one_ne_zero ((if_neg hn).symm.trans ((mean_eq_zero_iff _ _).1 ((mean_eq_zero_iff _ _).1 h0 s hs) a ha))
  obtain ⟨τ, pre, V, hv, hV⟩ := val_views 𝒜 i back hI hS hr
  rw [hv own, funext hv, Base.mean_comm]
  refine Base.mean_congr _ fun t ht => ?_
  rcases hV t ht with h0 | ⟨j, hj, hV⟩
  · rw [h0]; exact Base.mean_const _ 0
  · exact h s a j hj _ hV
theorem won_split (own : Code G) :
    won H ρ 𝒜 U event i back own = ∑ j ∈ univ \ G.C, won H ρ 𝒜 U event i back (only j own) := by
  simp only [won_eq]
  have top (own : Code G) : mean strLaw (fun s => val H ρ 𝒜 U event i back s own) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (Base.mean_le_one _ fun s => PMF.coe_le_one _ _)
  rw [← ENNReal.toReal_sum fun j _ => top (only j own), ← Base.mean_sum]
  refine congrArg _ (Base.mean_congr _ fun s hs => ?_)
  obtain ⟨τ, pre, V, hv, hV⟩ := val_views 𝒜 i back hI hS (rings_of_mem hs)
  simp only [hv]
  rw [← Base.mean_sum]
  refine Base.mean_congr _ fun t ht => ?_
  rcases hV t ht with h0 | ⟨j, hj, hV⟩
  · simp [h0]
  · rw [sum_eq_single j (fun k _ hk => hV.only_ne hk.symm own) (by simp [hj]), hV.only_self]
end Moulin.Engine.Hop
