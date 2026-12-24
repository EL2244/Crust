import MoulinTables.Proof.Engine.Layer.KeylessNear

/-! # Cells under hidden keys and fresh bytes serve as tables and draws -/
noncomputable section
namespace MoulinTables.Layer
open Finset Function Classical Common Scheme
open scoped ENNReal

theorem lazy_via {Q Z : Type} {R : Q → Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (k : (x : Q) → Prog Z V (R x)) (D : Prog Q R Prop) (T : Tab V) :
    lazy ν (D.via k) T True = mean (lawWith (fun x T => lawWith (ro ν) (k x) T) D T) fun r => ind r.1 := by
  rw [← mean_ind_true, lazy_eq_lawWith, mean_map]
  exact congrArg (mean · _) (lawWith_via (g := ro ν) k D T)
theorem ofReal_share (n : ℝ) (hn : 0 ≤ n) (β : Type) [Fintype β] [Nonempty β] : ENNReal.ofReal (n / Fintype.card β) = .ofReal n * one β := by
  rw [ENNReal.ofReal_div_of_pos (by exact_mod_cast Fintype.card_pos), ENNReal.ofReal_natCast, div_eq_mul_inv]

theorem keyless : Keyless := by
  intro B δ ok D q d m hT hq hd hm hU
  let ξ : PMF B.Secret := (unif (B.I → B.K)).map (·, fun _ => none)
  have spread : Spread ξ 0 := by
    refine ⟨fun i k => ?_, fun j x => ?_, fun s => ?_, ?_⟩ <;> simp only [ξ, mean_map]
    · rw [SeedEngine.Keyed.Proof.mean_unif_update i]
      simp only [update_self, mean_const, mean_hit, le_refl]
    · exact mean_le _ fun κ _ => by rw [ind_neg (by simp), ind_pos trivial, zero_add, one_mul]
    · exact mean_le _ fun κ _ => (ind_neg (by simp)).trans_le zero_le
    · exact mean_le _ fun κ _ => (ind_neg (by simp [Clash])).trans_le zero_le
  have few := rare ok q d D hq hd (T := fun _ => none) (fun _ _ => none) spread ∅ (fun _ _ h => absurd rfl h) (by simp) (by simp)
  have price : ENNReal.ofReal (q / Fintype.card B.K + q / Fintype.card B.Fresh + (q + d) * d / Fintype.card B.Short + m * δ) =
      q * (one B.K + one B.Fresh + d * one B.Short) + d * d * one B.Short + m * .ofReal δ := by
    have := ok.pos
    rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity) (by positivity),
      ofReal_share _ (by positivity), ofReal_share _ (by positivity), ofReal_share _ (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add (by positivity) (by positivity)]
    simp only [ENNReal.ofReal_natCast]; ring
  simp only [lazy_via, price]
  refine (mean_mono _ fun κ _ => near ok ind_le_one κ D hm hU (T' := fun _ => none) (M := fun _ _ => none) (X := fun _ => none)
    ⟨fun _ _ => rfl, fun _ => rfl, fun _ _ => ⟨rfl, rfl⟩⟩).trans ?_
  simp only [mean_add, mean_const]
  rw [← add_assoc]
  refine add_le_add (add_le_add (mean_le _ fun κ _ => (mid_ideal ok ind D hT _ ⟨fun _ _ => rfl, fun _ _ => rfl⟩).le) ?_) le_rfl
  simpa only [ξ, mean_map] using few

end MoulinTables.Layer
