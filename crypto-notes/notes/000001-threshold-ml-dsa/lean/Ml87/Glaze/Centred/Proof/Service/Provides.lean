import Ml87.Glaze.Gyre.Links.Proof.Service
import Ml87.Glaze.Centred.Proof.Service.Kem
-- A copy of `Glaze.Centred.Proof.Service.Provides` at the constants of ML-DSA-87.
/-! # The service: from real keys to ideal ones -/
noncomputable section
namespace Glaze.Game.Generated.Serves
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
open Gyre.Links (Primitives closed Nil)
open Gyre.Links (dist_pure dist_bind dist_map dist_sample closed_self via_closed closed_serve dist_each dist_serve pr_closed mean_le_until)
open Gyre.Links renaming dist → dist₀
open scoped ENNReal
variable {Γ : Setting} {π : Primitives} {R₀ : ℕ} (C : Finset (Party Γ.ρ))
open Common.Subgaussian (pi)

/-- The chance of a true result when the encapsulations in `P` carry uniform keys. -/
def mixed (B : Client Γ π R₀) (P : Link Γ R₀ → Prop) : ℝ≥0∞ := mean (dist₀ (stock Γ π R₀)) fun z => val C True True B (mix z P)
theorem val_le_one (logs S : Prop) (B : Client Γ π R₀) (z) : val C logs S B z ≤ 1 := mean_ind_le_one _ _
theorem mixed_congr (B : Client Γ π R₀) {P P' : Link Γ R₀ → Prop} (h : ∀ x, Inner C x → (P x ↔ P' x)) :
    mixed C B P = mixed C B P' :=
  congrArg (mean _) (funext fun z => val_congr C B rfl rfl rfl fun x a => if_congr (h x a) rfl rfl)
theorem serving_via {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} (g : (x : Q) → Prog Q' R' (R x)) (logs S : Prop) (z : Stock Γ π R₀)
    (signer opener) (x : Service Γ π R₀) (b) : (serving C logs S z signer opener x b).via g =
      serving C logs S z (fun i m => (signer i m).via g) (fun l c => (opener l c).via g) x b := by
  cases x with
  | verify => rfl
  | link => rfl
  | sign i m => simp only [serving]; split <;> simp
  | decaps l c =>
    simp only [serving]; split; · rfl
    cases z.listed C S l c <;> simp
/-- The place of an encapsulation in the order of the hybrids. -/
abbrev place (a : Link Γ R₀) := Fintype.equivFin (Link Γ R₀) a
/-- The draws as the distinguisher for `y` sets them, with the key `K` at `y`. -/
def tested (z : Stock Γ π R₀) (y : Link Γ R₀) (K : Shared32) : Stock Γ π R₀ :=
  { z with key := update (mix z fun a => place a < place y).key y K }
/-- The distinguisher under the game's decapsulation, on the key `K`. -/
theorem tester_run (B : Client Γ π R₀) {y : Link Γ R₀} (hy : Inner C y) (k : π.kem.EK × π.kem.DK) (c : Capsule π) (K : Shared32)
    (g : (x : Empty ⊕ π.kem.CT) → Prog Empty Nil (Two Nil (fun _ => Option Shared32) x))
    (hg : ∀ x, g (.inr x) = if x = c.1 then pure none else some <$> π.kem.decaps k.2 x) :
    mean (dist₀ ((kemTester C B y (k.1, c.1, K)).via g)) ind =
    mean (dist₀ (stock Γ π R₀)) fun z => mean (pi fun _ => dist₀ (π.kem.encaps k.1)) fun fresh =>
      val C True True B (tested (relink z y k c fresh) y K) := by
  simp only [kemTester, via_bind, via_closed, via_map, via_serve, serving_via, closed_self, dist_bind, mean_bind, dist_map,
    mean_map, dist_serve, dist_across]
  refine congrArg _ (funext fun z => congrArg _ (funext fun fresh => ?_))
  have pub : ∀ (k' : π.kem.DK) (L U), Stock.public (π := π) (R₀ := R₀) ⟨z.id, update z.kem y.2.2 (k.1, k'), L, U⟩ =
      (tested (relink z y k c fresh) y K).public := fun k' L U => by
    funext j; by_cases j = y.2.2 <;> simp [Stock.public, relink, tested, mix, *]
  rw [val, pub, serving_congr C (z' := tested (relink z y k c fresh) y K)
    (opener' := fun j x => pure (π.opens ((relink z y k c fresh).kem j).2 x)) (pub _ _ _)]
  · rfl
  · intro a; simp only [relink, tested, mix]; split_ifs <;> rfl
  · intro a h
    have : a ≠ y := fun e => h (e ▸ hy)
    simp only [relink, tested, mix, this, if_false]
  · intro a _
    by_cases h : a = y
    · subst h; simp [tested]
    · simp only [relink, tested, mix, update_of_ne h, h, if_false]
  · intro j x h
    by_cases hj : j = y.2.2
    · subst hj
      have : x ≠ c.1 := fun e => h y hy.1 hy.2.2 rfl (by simp [e])
      simp [this, hg, π.decaps_eq, relink]
    · simp [hj, relink, mix]
theorem cca_eq (B : Client Γ π R₀) {y : Link Γ R₀} (hy : Inner C y) :
    π.kem.cca Env.closed (kemTester C B y) =
    (mixed C B fun a => place a < place y).toReal - (mixed C B fun a => place a ≤ place y).toReal := by
  simp only [Kem.cca, pr_closed, dist_bind, mean_bind, dist_sample, if_true, Bool.false_eq_true, if_false]
  congr 2
  · rw [mixed, seeds_relink y]
    refine congrArg (mean _) (funext fun k => congrArg (mean _) (funext fun c => ?_))
    rw [mean_const]
    refine (tester_run C B hy k c c.2 _ fun _ => rfl).trans ?_
    refine congrArg (mean _) (funext fun z => congrArg (mean _) (funext fun fresh => val_congr C B rfl rfl rfl fun a _ => ?_))
    by_cases h : a = y
    · subst h; simp [tested, mix, relink]
    · simp only [tested, update_of_ne h]
  · rw [mixed, seeds_key y]
    simp only [seeds_relink y fun z => val C True True B _]
    rw [mean_comm (Common.unif Shared32)]
    refine congrArg (mean _) (funext fun k => ?_)
    rw [mean_comm (Common.unif Shared32)]
    refine congrArg (mean _) (funext fun c => congrArg (mean _) (funext fun u => ?_))
    refine (tester_run C B hy k c u _ fun _ => rfl).trans ?_
    refine congrArg (mean _) (funext fun z => congrArg (mean _) (funext fun fresh => val_congr C B rfl rfl rfl fun a _ => ?_))
    by_cases h : a = y
    · subst h; simp [tested, mix]
    · have : place a ≤ place y ↔ place a < place y :=
        ⟨fun e => lt_of_le_of_ne e fun e => h ((Fintype.equivFin _).injective e), le_of_lt⟩
      simp only [tested, mix, update_of_ne h, this]
      split_ifs <;> rfl
theorem links_step (B : Client Γ π R₀) : (mixed C B fun _ => False).toReal = (mixed C B fun _ => True).toReal +
    ∑ y : Link Γ R₀ with Inner C y, π.kem.cca Env.closed (kemTester C B y) := by
  set s : Finset (Link Γ R₀) := {y | Inner C y} with hs
  have := Gyre.Links.telescope (fun S : Finset (Fin (Fintype.card (Link Γ R₀))) => (mixed C B fun a => place a ∈ S).toReal)
    (s.map (Fintype.equivFin _).toEmbedding)
  have mem (x : Link Γ R₀) (a : Inner C x) : place x ∈ s.map (Fintype.equivFin _).toEmbedding := mem_map_of_mem _ (mem_filter.2 ⟨mem_univ _, a⟩)
  rw [sum_map] at this
  rw [sum_congr rfl fun x hx => cca_eq C B (mem_filter.1 hx).2,
    mixed_congr C B (P := fun _ => True) (P' := fun a => place a ∈ s.map (Fintype.equivFin _).toEmbedding) fun x a => by simp only [mem x a],
    mixed_congr C B (P := fun _ => False) (P' := fun a => place a ∈ (∅ : Finset _)) fun x _ => by simp, ← sub_eq_iff_eq_add', ← this]
  refine sum_congr rfl fun x _ => ?_
  congr 2 <;> exact mixed_congr C B fun y a => by simp only [mem_filter, mem y a, true_and]; rfl

theorem provides : Provides := fun Γ π _ R₀ C B => by
  have f : 0 ≤ π.failure := Env.pr_nonneg _ _
  have lookup : (mean (dist₀ (stock Γ π R₀)) (val C True False B)).toReal ≤
      (mixed C B fun _ => False).toReal + ∑ _y : Link Γ R₀ with Inner C _y, π.failure := by
    refine toReal_le_add_ofReal (mean_ne_top _ fun _ => val_le_one ..) (sum_nonneg fun _ _ => f) ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => f]
    refine (mean_le_add_bad _ (B := Fails C) (fun _ => val_le_one C _ _ B _) fun z _ h => (val_lookup C B z h).le).trans ?_
    exact add_le_add le_rfl (fails_le C)
  have := signs_step C B
  have top : mean (dist₀ (stock Γ π R₀)) (val C True True B) = mixed C B fun _ => True :=
    congrArg (mean _) (funext fun z => val_congr C B rfl rfl rfl fun _ _ => (if_pos trivial).symm)
  have same : ({y | y.2.1 ∉ C ∧ y.2.2 ∉ C ∧ y.2.1 ≠ y.2.2} : Finset (Link Γ R₀)) = univ.filter (Inner C) := by ext; simp [Inner]
  rw [served_val, served_val, top, primitiveTerms, same, sum_add_distrib]; rw [links_step] at lookup
  linarith

end Glaze.Game.Generated.Serves
