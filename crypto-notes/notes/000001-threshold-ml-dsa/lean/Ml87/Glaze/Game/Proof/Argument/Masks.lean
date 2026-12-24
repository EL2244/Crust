import Ml87.Glaze.Common.Tools.Same
import Ml87.Glaze.Common.Tools.Given
import Ml87.Glaze.Common.Ladder.Proof.Convolve
-- A copy of `Glaze.Game.Proof.Argument.Masks` at the constants of ML-DSA-87.
/-! # Uniform values under bijections and onto maps, and draws inside a loop -/
noncomputable section
namespace Glaze.Game.Argument
open Common Function Classical
open scoped ENNReal
variable {α β γ Q : Type} {R : Q → Type}

theorem mean_bijective [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] {f : α → β} (hf : Bijective f) (φ : β → ℝ≥0∞) :
    mean (Common.unif α) (fun a => φ (f a)) = mean (Common.unif β) φ := mean_unif_congr (Equiv.ofBijective f hf) φ
/-- An additive map onto a finite group sends a uniform value to a uniform value. -/
theorem mean_onto [Fintype α] [AddCommGroup α] [Fintype β] [AddCommGroup β] (L : α →+ β) (hL : Surjective L) (c : β) (φ : β → ℝ≥0∞) :
    mean (Common.unif α) (fun a => φ (c + L a)) = mean (Common.unif β) φ := by
  have shift (b : β) : mean (Common.unif α) (fun a => φ (c + L a)) = mean (Common.unif α) fun a => φ (c + L a + b) := by
    obtain ⟨u, rfl⟩ := hL b
    rw [← mean_unif_equiv (Equiv.addRight u)]
    simp only [Equiv.coe_addRight, map_add, add_assoc]
  rw [← mean_const (Common.unif β) (mean (Common.unif α) fun a => φ (c + L a)), mean_congr _ fun b _ => shift b, mean_comm]
  exact (mean_congr _ fun a _ => mean_unif_equiv (Equiv.addLeft (c + L a)) φ).trans (mean_const ..)
/-- Values that are read only on `G` look uniform once the map reaches every choice of values on `G`. -/
theorem mean_onto_part {ι : Type} [Fintype α] [AddCommGroup α] [Fintype β] [Fintype (ι → β)] [AddCommGroup β] (G : Finset ι) (L : α →+ ι → β)
    (hL : ∀ t : ι → β, ∃ a, ∀ p ∈ G, L a p = t p) (c : ι → β) (φ : (ι → β) → ℝ≥0∞) (hφ : ∀ a a', (∀ p ∈ G, a p = a' p) → φ a = φ a') :
    mean (Common.unif α) (fun a => φ (c + L a)) = mean (Common.unif (ι → β)) φ := by
  let ρ : (ι → β) →+ (G → β) := AddMonoidHom.mk' (fun a p => a p) fun _ _ => rfl
  let ext (t : G → β) (p : ι) : β := if h : p ∈ G then t ⟨p, h⟩ else 0
  have back (a : ι → β) : φ a = φ (ext (ρ a)) := hφ _ _ fun p hp => by simp only [ext, dif_pos hp]; rfl
  have onto : Surjective (ρ.comp L) := fun t => by
    obtain ⟨a, ha⟩ := hL (ext t)
    exact ⟨a, funext fun p => (ha p p.2).trans (dif_pos p.2)⟩
  have one := mean_onto (ρ.comp L) onto (ρ c) fun t => φ (ext t)
  have two := mean_onto ρ (Surjective.of_comp (g := L) onto) 0 fun t => φ (ext t)
  simp only [zero_add, ← back] at two
  rw [two, ← one]
  exact mean_congr _ fun a _ => by rw [back, map_add]; rfl
theorem given_unif [Fintype α] [Nonempty α] (P : α → Prop) [Nonempty {a // P a}] :
    given (Common.unif α) P = (Common.unif {a // P a}).map Subtype.val := by
  obtain ⟨a₀, h₀⟩ := ‹Nonempty {a // P a}›
  rw [given, dif_pos ⟨a₀, h₀, by simp⟩]
  ext a
  have hN : (Fintype.card α : ℝ≥0∞) ≠ 0 := by simp
  have hs : ∑' b, {x | P x}.indicator (Common.unif α) b = Fintype.card {a // P a} * (Fintype.card α : ℝ≥0∞)⁻¹ := by
    rw [tsum_fintype, Fintype.card_subtype]
    simp [Set.indicator, ← Finset.sum_filter]
  rw [PMF.filter_apply, hs, PMF.map_apply, tsum_fintype]
  by_cases h : P a
  · rw [Finset.sum_eq_single ⟨a, h⟩ (fun b _ hb => if_neg fun e => hb (Subtype.ext e.symm)) (by simp)]
    simp only [Set.indicator, Set.mem_ofPred_eq, h, if_true, unif_apply]
    rw [ENNReal.mul_inv (by simp) (by simp), inv_inv, mul_left_comm, ENNReal.inv_mul_cancel hN (by simp), mul_one]
  · rw [Finset.sum_eq_zero fun b _ => if_neg fun e : a = b.1 => h (e ▸ b.2)]
    simp [Set.indicator, h]
theorem given_holds [Fintype α] [Nonempty α] {P : α → Prop} (h : ∃ a, P a) {a : α} (ha : a ∈ (given (Common.unif α) P).support) : P a :=
  given_passes (event_ne_zero_iff.2 (h.imp fun _ hb => ⟨hb, by simp⟩)) ha

theorem same_each {n : ℕ} {f f' : Fin n → Prog Q R α} (e : ∀ i, (f i).Same (f' i)) : (each n f).Same (each n f') := by
  induction n with
  | zero => rfl
  | succ n ih => exact (e 0).bind fun _ => (ih fun i => e i.succ).left _
/-- The draws of a loop may be made before it. -/
theorem same_each_draw {n : ℕ} (l : PMF β) (f : Fin n → β → Prog Q R α) :
    (each n fun i => sample l >>= f i).Same (sample (each n fun _ => l) >>= fun a => each n fun i => f i (a i)) := by
  induction n with
  | zero => exact (Prog.Same.sample_pure (Fin.elim0 : Fin 0 → β) fun a => each 0 fun i => f i (a i)).symm
  | succ n ih =>
    rw [Ladder.each_succ]
    refine .trans ?_ (Prog.Same.sample_bind _ _ _).symm
    rw [each_succ, bind_assoc]
    refine .right _ fun b => .trans ?_ (Prog.Same.sample_map _ _ _).symm
    refine .trans (.right _ fun a => ((ih fun i => f i.succ).left _)) ?_
    simp only [bind_assoc]
    exact (Prog.Same.sample_comm _ _ _).symm

end Glaze.Game.Argument
