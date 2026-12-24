import Ml87.Glaze.Moulin.Proof.Engine.BaseEach
-- A copy of `Moulin.Proof.Engine.FormLawEmbed`, cut to what is used here, with no constant changed.
open Common.Coin
noncomputable section
namespace Moulin.Engine.Hiding
open Classical Finset Function
open scoped ENNReal
variable {Q' ι κ β : Type} {R : Q' → Type} (a : (x : Q') → PMF (R x))

def spread [Zero β] (g : κ → ι) (v : κ → β) (i : ι) : β := if h : ∃ k, g k = i then v h.choose else 0
theorem spread_at [Zero β] {g : κ → ι} (hg : Injective g) (v : κ → β) (k : κ) : spread g v (g k) = v k := by
  have h : ∃ k', g k' = g k := ⟨k, rfl⟩
  rw [spread, dif_pos h, hg h.choose_spec]
theorem spread_off [Zero β] {g : κ → ι} (v : κ → β) {i : ι} (hi : ∀ k, g k ≠ i) : spread g v i = 0 := by
  rw [spread, dif_neg fun ⟨k, hk⟩ => hi k hk]
theorem spread_inj [Zero β] {g : κ → ι} (hg : Injective g) : Injective (spread (β := β) g) := fun v v' h =>
  funext fun k => by rw [← spread_at hg v k, ← spread_at hg v' k, h]
theorem family_embed [Zero β] [Fintype ι] [Fintype κ] {g : κ → ι} (hg : Injective g) (p : κ → Prog Q' R β)
    (p' : ι → Prog Q' R β) (h1 : ∀ k, lawOf a (p' (g k)) = lawOf a (p k))
    (h0 : ∀ i, (∀ k, g k ≠ i) → lawOf a (p' i) = PMF.pure 0) :
    lawOf a (family p') = (lawOf a (family p)).map (spread g) := by
  refine PMF.ext fun y => ?_
  rw [lawOf_family]
  by_cases hy : ∀ i, (∀ k, g k ≠ i) → y i = 0
  · have hyv : spread g (fun k => y (g k)) = y := funext fun i => by
      by_cases hi : ∃ k, g k = i
      · obtain ⟨k, rfl⟩ := hi; exact spread_at hg _ k
      · push Not at hi; rw [spread_off _ hi, hy i hi]
    rw [Base.map_apply_inj' (spread_inj hg) _ hyv, lawOf_family]
    rw [← Finset.prod_compl_mul_prod (Finset.univ.image g)]
    have hoff : ∏ i ∈ (Finset.univ.image g)ᶜ, lawOf a (p' i) (y i) = 1 := Finset.prod_eq_one fun i hi => by
      have hi' : ∀ k, g k ≠ i := fun k hk => by simp at hi; exact hi k hk
      rw [h0 i hi', hy i hi', PMF.pure_apply, if_pos rfl]
    rw [hoff, one_mul, Finset.prod_image fun x _ y _ h => hg h]
    exact Finset.prod_congr rfl fun k _ => by rw [h1]
  · push Not at hy
    obtain ⟨i, hi, hyi⟩ := hy
    rw [Finset.prod_eq_zero (mem_univ i) (by rw [h0 i hi, PMF.pure_apply, if_neg hyi])]
    exact (Base.map_apply_out (fun v h => hyi (by rw [← h, spread_off _ hi])) _).symm
end Moulin.Engine.Hiding
