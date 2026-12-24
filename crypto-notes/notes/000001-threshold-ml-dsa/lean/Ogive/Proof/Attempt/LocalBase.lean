import Ogive.Proof.Plan.AttemptForms
import Common.Tools.Product
import Common.Tools.Renyi
/-! # Draws over the hidden groups, and stakes from pointwise bounds -/
noncomputable section
namespace Ogive.Local
open Classical Function Common Real
open Finset hiding image
open scoped ENNReal
variable {α β : Type} {n h : ℕ}

theorem each_bind (p : Fin n → PMF α) (f : Fin n → α → PMF β) :
    each n (fun j => (p j).bind (f j)) = (each n p).bind fun y => each n fun j => f j (y j) := by
  simp only [← Subgaussian.pi_eq_each]; exact Subgaussian.pi_bind p f
theorem each_map (p : Fin n → PMF α) (f : Fin n → α → β) :
    each n (fun j => (p j).map (f j)) = (each n p).map fun y j => f j (y j) := by
  simp only [← Subgaussian.pi_eq_each]; exact Subgaussian.pi_map p f

/-- The numbers e j list the set G. -/
structure Lists (G : Finset (Fin 3)) (e : Fin h → Fin 3) : Prop where
  (inj : Injective e) (mem : ∀ i, i ∈ G ↔ ∃ j, e j = i)
theorem lists (G : Finset (Fin 3)) : Lists G (G.orderEmbOfFin rfl) :=
  ⟨(G.orderEmbOfFin rfl).injective, fun i => (Set.ext_iff.1 (range_orderEmbOfFin G rfl) i).symm⟩
/-- Values at the listed numbers, and zero elsewhere. -/
def spread [Zero β] (e : Fin h → Fin 3) (y : Fin h → β) : Fin 3 → β := extend e y 0
namespace Lists
variable {G : Finset (Fin 3)} {e : Fin h → Fin 3} (L : Lists G e)
include L
theorem spread_at [Zero β] (y : Fin h → β) (j : Fin h) : spread e y (e j) = y j := L.inj.extend_apply _ _ j
theorem spread_off [Zero β] (y : Fin h → β) {i : Fin 3} (hi : i ∉ G) : spread e y i = 0 :=
  extend_apply' _ _ i fun c => hi ((L.mem i).2 c)
theorem at_mem (j : Fin h) : e j ∈ G := (L.mem _).2 ⟨j, rfl⟩
theorem prod_eq {M : Type} [CommMonoid M] (f : Fin 3 → M) : ∏ i ∈ G, f i = ∏ j, f (e j) := by
  rw [← prod_image (s := univ) (f := f) (g := e) fun a _ b _ c => L.inj c]
  exact prod_congr (by ext i; simp [L.mem]) fun _ _ => rfl
theorem sum_eq {M : Type} [AddCommMonoid M] (f : Fin 3 → M) : ∑ i ∈ G, f i = ∑ j, f (e j) :=
  L.prod_eq (M := Multiplicative M) f
theorem sum_spread {M : Type} [AddCommMonoid M] (y : Fin h → M) : ∑ i, spread e y i = ∑ j, y j := by
  rw [← sum_subset (subset_univ G) fun i _ hi => L.spread_off y hi, L.sum_eq]
  simp only [L.spread_at]
theorem spread_ite [Zero α] [Zero β] (f : α → β) (y : Fin h → α) :
    (fun i => if i ∈ G then f (spread e y i) else 0) = spread e fun j => f (y j) := by
  funext i
  split_ifs with c
  · obtain ⟨j, rfl⟩ := (L.mem i).1 c; rw [L.spread_at, L.spread_at]
  · rw [L.spread_off _ c]
theorem spread_injective [Zero β] : Injective (spread e : (Fin h → β) → _) := fun y y' c =>
  funext fun j => by rw [← L.spread_at y, c, L.spread_at]
/-- Draws at the numbers of G are draws along the list. -/
theorem each_eq [Zero β] (p : Fin 3 → PMF β) :
    each 3 (fun i => if i ∈ G then p i else pure 0) = (each h fun j => p (e j)).map (spread e) := by
  ext y
  rw [each_apply]
  by_cases c : ∀ i ∉ G, y i = 0
  · have ey : y = spread e fun j => y (e j) := funext fun i => by
      by_cases m : i ∈ G
      · obtain ⟨j, rfl⟩ := (L.mem i).1 m; rw [L.spread_at]
      · rw [L.spread_off _ m, c i m]
    rw [ey, Rime.Constants.map_inj_apply L.spread_injective, ← ey, each_apply, ← L.prod_eq fun i => p i (y i),
      ← prod_subset (subset_univ G) fun i _ m => by rw [if_neg m, c i m]; exact PMF.pure_apply_self _]
    exact prod_congr rfl fun i m => by rw [if_pos m]
  · push Not at c
    obtain ⟨i, m, z⟩ := c
    rw [prod_eq_zero (mem_univ i) (by rw [if_neg m]; exact PMF.pure_apply_of_ne _ _ z), eq_comm, PMF.apply_eq_zero_iff]
    rw [PMF.mem_support_map_iff]
    rintro ⟨y', -, rfl⟩
    exact z (L.spread_off _ m)
end Lists

/-! ## Stakes -/
variable {ρ : Row} {a : ℝ} {P Q : PMF (Core.Shown ρ)} {ν : PMF (Fin 3 → ρ.Value)}
theorem fst_apply (P : PMF (α × β)) (v : α) : P.map Prod.fst v = ∑' z, P (v, z) := by
  rw [PMF.map_apply, ENNReal.tsum_prod', tsum_eq_single v fun b hb => by simp [Ne.symm hb]]
  simp
theorem term_le (ha : 1 < a) {w y K : ℝ≥0∞} (hy : y ≠ ⊤) (l : w ≤ K * y) : w ^ a * y ^ (1 - a) ≤ K ^ a * y := by
  have a0 : 0 < a := by linarith
  refine (mul_le_mul_left (ENNReal.rpow_le_rpow l a0.le) _).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ a0.le, mul_assoc, split_rpow hy a0]
/-- A part of P under K times Q is a stake with the gain K^a. -/
theorem local_of_le (ha : 1 < a) (hν : Q.map Prod.fst = ν) (w : Core.Shown ρ → ℝ≥0∞) {K cut gain : ℝ≥0∞} (h1 : ∀ b, w b ≤ P b)
    (h2 : ∀ v, P.map Prod.fst v ≤ ∑' z, w (v, z) + ν v * cut) (h3 : ∀ b, w b ≤ K * Q b) (h4 : K ^ a ≤ gain) : Core.Local a P Q ν cut gain := by
  refine ⟨w, h1, fun v => ⟨h2 v, ?_⟩⟩
  refine (ENNReal.tsum_le_tsum fun z => term_le ha (Q.apply_ne_top _) (h3 (v, z))).trans ?_
  rw [ENNReal.tsum_mul_left, ← fst_apply, hν, mul_comm]
  exact mul_le_mul_right h4 _
end Ogive.Local
