import Common.Tools.GaussTheta
import Moulin.Model.Numbers
import Moulin.Proof.Gauss.Core.OneJoinBase
noncomputable section
namespace Shared.Gauss.Core.Join
open Classical Function Common Finset
open Shared.Gauss.Numbers (onCoset coin gaussAt RealPair)
open scoped ENNReal
variable {α β : Type}
theorem gauss_shift {s : ℝ} (hs : s ≠ 0) (u : ℝ) (k x : ℤ) : gauss s (u + k) (x + k) = gauss s u x := by
  have : Gauss.theta s (u + k) = Gauss.theta s u := by
    unfold Gauss.theta
    rw [← (Equiv.addRight k).tsum_eq]
    exact tsum_congr fun j => by simp
  rw [Gauss.gauss_apply hs, Gauss.gauss_apply hs, this]; simp
theorem pair_apply (p : PMF α) (q : PMF β) (x : α × β) : (do pure (← p, ← q) : PMF (α × β)) x = p x.1 * q x.2 := by
  change (p.bind fun a => q.bind fun b => PMF.pure (a, b)) x = _
  rw [PMF.bind_apply, tsum_eq_single x.1 fun a ha => by
    rw [PMF.bind_apply, ENNReal.tsum_eq_zero.2 fun b => by rw [PMF.pure_apply, if_neg fun h => ha (by rw [h]), mul_zero], mul_zero],
    PMF.bind_apply, tsum_eq_single x.2 fun b hb => by rw [PMF.pure_apply, if_neg fun h => hb (by rw [h]), mul_zero]]
  simp
theorem each_shift {s : ℝ} (hs : s ≠ 0) {n : ℕ} (m : Fin n → ℝ) (v x : Fin n → ℤ) :
    each n (fun i => gauss s (m i + v i)) (x + v) = each n (fun i => gauss s (m i)) x := by
  simp only [each_apply, Pi.add_apply, gauss_shift hs]
def cast (v : Pair) : RealPair := (fun i => v.1 i, fun i => v.2 i)
theorem gaussAt_shift {s₁ s₂ : ℝ} (h₁ : s₁ ≠ 0) (h₂ : s₂ ≠ 0) (m : RealPair) (v x : Pair) :
    gaussAt s₁ s₂ (m + cast v) (x + v) = gaussAt s₁ s₂ m x := by
  have a : (fun i => gauss s₁ ((m + cast v).1 i)) = fun i => gauss s₁ (m.1 i + v.1 i) := rfl
  have b : (fun i => gauss s₂ ((m + cast v).2 i)) = fun i => gauss s₂ (m.2 i + v.2 i) := rfl
  rw [gaussAt, gaussAt, pair_apply, pair_apply, a, b, Prod.fst_add, Prod.snd_add, each_shift h₁, each_shift h₂]
theorem given_equiv (e : α ≃ α) {p p' : PMF α} {E E' : α → Prop} (hp : ∀ x, p' (e x) = p x) (hE : ∀ x, E' (e x) ↔ E x) :
    (given p E).map e = given p' E' := by
  have m (q : PMF α) (y) : q.map e (e y) = q y := by
    rw [PMF.map_apply, tsum_eq_single y fun a ha => if_neg fun h => ha (e.injective h).symm, if_pos rfl]
  ext y
  obtain ⟨y, rfl⟩ := e.surjective y
  rw [m]; unfold given
  by_cases h : ∃ x ∈ {x | E x}, x ∈ p.support
  · have h' : ∃ x ∈ {x | E' x}, x ∈ p'.support := let ⟨x, a, b⟩ := h; ⟨e x, (hE x).2 a, by rwa [PMF.mem_support_iff, hp]⟩
    have i (x) : {x | E' x}.indicator p' (e x) = {x | E x}.indicator p x := by simp [Set.indicator, hE, hp]
    rw [dif_pos h, dif_pos h', PMF.filter_apply, PMF.filter_apply, i, ← e.tsum_eq fun x => {x | E' x}.indicator p' x]
    simp only [i]
  · rw [dif_neg h, dif_neg fun ⟨x, a, b⟩ => h ⟨e.symm x, (hE _).1 (by simpa using a), by
      rwa [PMF.mem_support_iff, ← hp, e.apply_symm_apply]⟩, hp]
end Shared.Gauss.Core.Join
