import Ml87.Glaze.Common.Ladder.Proof.Convolve
import Ml87.Glaze.Centred.Proof.Plants.SpreadMass
import Ml87.Glaze.Centred.Proof.Plants.Plan
-- A copy of `Glaze.Centred.Proof.Plants.Spread` at the constants of ML-DSA-87.
/-! # No value of `t` is likely, given what the deal shows at the start -/
noncomputable section
namespace Glaze.Game.Generated.Plants
open Common hiding Vec
open Function Classical
open Finset hiding image
open scoped ENNReal
namespace Spreading
variable {ρ : Row} {ι α β : Type} [Fintype ι]

theorem mean_indep_update (p : ι → PMF α) (i : ι) (g : (ι → α) → ℝ≥0∞) :
    mean (indep p) g = mean (indep p) fun v => mean (p i) fun a => g (update v i a) := by
  let e := Fintype.equivFin ι
  rw [indep, mean_map, mean_map, mean_each_update _ (e i), mean_comm, e.symm_apply_apply]
  exact congrArg _ (funext fun v => congrArg _ (funext fun a => congrArg g (update_comp_eq_of_injective _ e.injective ..)))
theorem mean_indep_map (p : ι → PMF α) (f : ι → α → β) (g : (ι → β) → ℝ≥0∞) :
    mean (indep fun i => (p i).map (f i)) g = mean (indep p) fun v => g fun i => f i (v i) := by
  rw [indep, indep, Ladder.each_map, mean_map, mean_map, mean_map]
  exact congrArg _ (funext fun v => congrArg g (funext fun i => by simp))
/-- The deal with the pieces `s`, the noises `ν` and `u₀`. -/
def dealOf (s : PieceSet ρ → Pair) (ν : Finset (Party ρ) → Pair) (u : Pair) : Deal ρ :=
  ⟨s, update (fun G => if ρ.noise G = none then 0 else ∑ V with Disjoint V.1 G, s V + ν G) ∅ u⟩
theorem early_piece (U : PieceSet ρ) (C) (a K s ν u x) : early U.1 C (a, dealOf (update s U x) ν u, K) = early U.1 C (a, dealOf s ν u, K) := by
  refine Prod.ext rfl (Prod.ext (by simp [early, dealOf]) (funext fun i => ?_))
  simp only [early]; split
  · next hi =>
    refine congrArg (fun d => some (d, _)) ?_
    simp only [Deal.heldBy, dealOf, Deal.mk.injEq]
    refine ⟨funext fun V => ?_, funext fun G => ?_⟩
    · split
      · rfl
      · next h => exact update_of_ne (fun e : V = U => h (e ▸ hi)) ..
    · by_cases z : G = ∅
      · subst z; simp
      · simp only [update_of_ne z, z, or_false]; split
        · next h => rw [sum_congr rfl fun (V : PieceSet ρ) hV => update_of_ne (fun e : V = U => disjoint_left.1 (mem_filter.1 hV).2 (e ▸ hi) h) x s]
        · rfl
  · rfl
/-- One piece and one noise are drawn last. -/
theorem drawing_le {h : ℕ} (o : Fin h) (U : PieceSet ρ) (φ : Drawn ρ → ℝ≥0∞) {b : ℝ≥0∞}
    (hb : ∀ a s ν (ψ : Fin h → Pair) K, mean (wide ρ ρ.piece) (fun x => mean (ownNoise ρ) fun y => φ (a, dealOf (update s U x) ν
      (if ρ.α₀ = none then 0 else ∑ V, update s U x V + ∑ l, update ψ o y l), K)) ≤ b) : mean (drawing (summed ρ h)) φ ≤ b := by
  have est (s : PieceSet ρ → Pair) (G) : ((ρ.noise G).elim (pure 0) fun _ => (∑ U with Disjoint U.1 G, s U + ·) <$> wide ρ (ρ.var G)) =
      ((ρ.noise G).elim (pure 0) fun _ => wide ρ (ρ.var G)).map fun y => if ρ.noise G = none then 0 else ∑ V with Disjoint V.1 G, s V + y := by
    cases ρ.noise G
    · exact (PMF.pure_map (fun _ => 0) 0).symm
    · rfl
  simp only [drawing, summed, deal, mean_bind', mean_pure', est, mean_indep_map]
  refine mean_le _ fun a _ => ?_
  rw [mean_indep_update _ U]
  refine mean_le _ fun s _ => ?_
  rw [mean_comm]
  refine mean_le _ fun ν _ => ?_
  rw [mean_comm, mean_each_update _ o, mean_comm]
  refine mean_le _ fun ψ _ => ?_
  rw [mean_comm]
  refine (congrArg _ (funext fun x => mean_comm ..)).trans_le ?_
  rw [mean_comm]
  exact mean_le _ fun K _ => by convert hb a s ν ψ K using 6; unfold dealOf; congr!
end Spreading
open Spreading

theorem spread : Spread := by
  intro ρ C U w t row lt sub
  obtain ⟨o⟩ : Nonempty (Fin #Cᶜ) := ⟨⟨0, by have := card_le_card sub; rw [U.2] at this; rw [card_compl, Fintype.card_fin]; omega⟩⟩
  refine drawing_le o U _ fun a s ν ψ K => ?_
  let S := ∑ V ∈ univ.erase U, s V; let u (c : Pair) := if ρ.α₀ = none then 0 else c + (S + ∑ l ∈ univ.erase o, ψ l)
  let E (c) := early U.1 C (a, dealOf s ν (u c), K)
  refine le_trans (mean_mono _ fun x _ => mean_mono _ fun y _ => ind_mono fun c => ?_) (mass row lt a.2 fun c => t (E c) - image a.2 (S - (u c + w (E c))))
  have s₁ : ∑ V, update s U x V = x + S := by rw [sum_update_of_mem (mem_univ U), sdiff_singleton_eq_erase]
  have s₂ : ∑ l, update ψ o y l = y + ∑ l ∈ univ.erase o, ψ l := by rw [sum_update_of_mem (mem_univ o), sdiff_singleton_eq_erase]
  have s₃ : (if ρ.α₀ = none then 0 else ∑ V, update s U x V + ∑ l, update ψ o y l) = u (if ρ.α₀ = none then 0 else x + y) := by
    simp only [u, s₁, s₂]; split
    · rfl
    · abel
  rw [s₃, early_piece] at c
  simp only [Deal.secret, shift, dealOf, update_self, s₁, add_sub_assoc, image_add] at c
  exact eq_sub_of_add_eq c

end Glaze.Game.Generated.Plants
