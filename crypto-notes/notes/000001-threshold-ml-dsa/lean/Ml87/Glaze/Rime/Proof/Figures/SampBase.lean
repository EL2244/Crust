import Ml87.Glaze.Rime.Proof.Figures.Defs
import Ml87.Glaze.Rime.Proof.Functions
-- A copy of `Rime.Proof.Figures.SampBase`, cut to what is used here, with no constant changed.
open Common
noncomputable section
namespace Rime.Constants
open Classical Finset Function MeasureTheory
open scoped ENNReal
variable {α β : Type}

theorem eq_unif [Fintype α] [Nonempty α] {p : PMF α} (h : ∀ x y, p x = p y) : p = unif α := by
  ext x
  have := p.tsum_coe
  rw [tsum_fintype, sum_congr rfl fun y _ => h y x, sum_const, card_univ, nsmul_eq_mul] at this
  rw [PMF.uniformOfFintype_apply]
  exact ENNReal.eq_inv_of_mul_eq_one_left (by rw [mul_comm]; exact this)

theorem unif_restrict {ι ι' : Type} [Fintype (ι → β)] [Fintype (ι' → β)] [Nonempty β] {e : ι' → ι} (he : Injective e) :
    (unif (ι → β)).map (· ∘ e) = unif (ι' → β) := by
  refine eq_unif fun b b' => ?_
  let σ (ω : ι → β) (i : ι) : β := if h : ∃ j, e j = i then Equiv.swap (b h.choose) (b' h.choose) (ω i) else ω i
  have hσ : Involutive σ := fun ω => funext fun i => by simp only [σ]; split_ifs <;> simp
  have hs : ∀ ω j, σ ω (e j) = Equiv.swap (b j) (b' j) (ω (e j)) := fun ω j => by
    have h : ∃ k, e k = e j := ⟨j, rfl⟩
    simp only [σ, dif_pos h, he h.choose_spec]
  conv_lhs => rw [← unif_map_invol hσ, PMF.map_comp]
  rw [PMF.map_apply, PMF.map_apply]
  refine tsum_congr fun ω => ?_
  suffices h : b = ((· ∘ e) ∘ σ) ω ↔ b' = ω ∘ e by simp only [h]
  refine ⟨fun h => funext fun j => ?_, fun h => funext fun j => ?_⟩
  · have := congrFun h j
    simp only [comp_apply, hs] at this ⊢
    rw [eq_comm, Equiv.swap_apply_eq_iff, Equiv.swap_apply_left] at this; exact this.symm
  · have := congrFun h j
    simp only [comp_apply, hs] at this ⊢
    rw [← this, Equiv.swap_apply_right]

theorem unif_map_bij [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] {f : α → β} (h : Bijective f) :
    (unif α).map f = unif β := unif_map_equiv (Equiv.ofBijective f h)

end Rime.Constants
