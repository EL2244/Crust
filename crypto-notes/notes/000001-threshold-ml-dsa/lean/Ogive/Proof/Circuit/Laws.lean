import Ogive.Proof.Circuit.Numerals
import Ogive.Proof.Circuit.Forms
import Common.Ladder.Proof.Convolve
import Common.Tools.Mean
/-! # Uniform draws, and the law of the numbers and masks -/
noncomputable section
namespace Ogive.Wires
open Classical Finset Function Common
open scoped ENNReal
section
variable {α β γ ι : Type} [Fintype α] [Nonempty α] [Fintype β]
theorem mean_bij [Nonempty β] {f : α → β} (h : Bijective f) (g : β → ℝ≥0∞) : mean (unif α) (fun a => g (f a)) = mean (unif β) g :=
  mean_unif_congr (Equiv.ofBijective f h) g
/-- If each shift of f comes from a bijection that keeps G, then f is uniform and independent of G. -/
theorem mean_shift [AddGroup β] {f : α → β} {G : α → γ} (h : ∀ v, ∃ τ : α ≃ α, ∀ a, f (τ a) = f a + v ∧ G (τ a) = G a) (g : γ → β → ℝ≥0∞) :
    mean (unif α) (fun a => g (G a) (f a)) = mean (unif α) fun a => mean (unif β) (g (G a)) := by
  have one (v : β) : mean (unif α) (fun a => g (G a) (f a)) = mean (unif α) fun a => g (G a) (f a + v) := by
    obtain ⟨τ, hτ⟩ := h v
    rw [← mean_unif_equiv τ]; simp only [(hτ _).1, (hτ _).2]
  rw [← mean_const (unif β) (mean _ _), funext one, mean_comm]
  exact congrArg _ (funext fun a => mean_unif_equiv (Equiv.addLeft (f a)) (g (G a)))
/-- One entry of a uniform function may be drawn first. -/
theorem mean_entry {n : ℕ} (i : Fin n) (g : (Fin n → α) → ℝ≥0∞) :
    mean (unif (Fin n → α)) g = mean (unif α) fun a => mean (unif (Fin n → α)) fun v => g (update v i a) := by
  rw [← Ladder.each_unif, mean_each_update _ i]
theorem mean_three (g : (Fin 3 → α) → ℝ≥0∞) :
    mean (unif (Fin 3 → α)) g = mean (unif α) fun c => mean (unif α) fun b => mean (unif α) fun a => g ![a, b, c] := by
  have full (f : Fin 3 → α) (a b c) : update (update (update f 0 a) 1 b) 2 c = ![a, b, c] := by funext g; fin_cases g <;> rfl
  rw [mean_entry 2]; refine congrArg _ (funext fun c => ?_)
  rw [mean_entry 1]; refine congrArg _ (funext fun b => ?_)
  rw [mean_entry 0]; simp only [full, mean_const]
end
variable {J : ℕ}
theorem ext_val {n : ℕ} (x : Fin n → Bits J) (i : Fin n) : ext x i = x i := dif_pos i.2
theorem ext_add {n : ℕ} (x y : Fin n → Bits J) : ext (x + y) = ext x + ext y := funext fun i => by by_cases h : i < n <;> simp [ext, h]
attribute [local irreducible] made

/-- The index, the coin and the chain of each kit, and the masks of the group g. -/
def parts (ρ : Row) (R : Fin 3 → Fin (circuit ρ).rands → Bits J) (g : Fin 3) (b : Fin (circuit ρ).rands → Bits J) :
    (Fin J → Fin (2 ^ ρ.g) × (Fin 80 → Bool) × (Fin ρ.links → Bool)) × (Fin J → ρ.Circle) :=
  (fun n => let x (f : ℕ) := ∑ g', ext (update R g b g') f n
    (Fin.ofNat _ (numeral ρ.g x), fun j => x (ρ.g + j) = 1, fun j => x (ρ.g + 80 + j) = 1), mask ρ (ext b))
theorem parts_bijective {ρ : Row} (h : Form ρ) (R : Fin 3 → Fin (circuit ρ).rands → Bits J) (g : Fin 3) : Bijective (parts ρ R g) := by
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun b b' e => funext fun f => funext fun n => ?_, ?_⟩
  · have sum (b) (f : ℕ) : ∑ g', ext (update R g b g') f n = ext b f n + ∑ g' ∈ univ.erase g, ext (R g') f n := by
      rw [← add_sum_erase _ _ (mem_univ g), update_self]
      exact congrArg _ (sum_congr rfl fun g' hg => by rw [update_of_ne (ne_of_mem_erase hg)])
    have coin {a a' : ZMod 2} (e : decide (a = 1) = decide (a' = 1)) : a = a' := by rw [← bit_eq a, e, bit_eq]
    obtain ⟨e₁, e₂, e₃⟩ : _ ∧ _ ∧ _ := by simpa only [parts, Prod.mk.injEq, sum] using congrFun (congrArg Prod.fst e) n
    have e₄ := congrArg ZMod.val (congrFun (congrArg Prod.snd e) n)
    simp only [parts, mask, ZMod.val_cast_of_lt (numeral_lt _ _), h.masks] at e₄
    rw [← ext_val b, ← ext_val b']
    have lt := f.2.trans_eq h.rands
    generalize f.val = f at *
    by_cases c₁ : f < ρ.g
    · rw [Fin.ext_iff, Fin.val_ofNat, Fin.val_ofNat, Nat.mod_eq_of_lt (numeral_lt _ _), Nat.mod_eq_of_lt (numeral_lt _ _)] at e₁
      exact add_right_cancel (numeral_inj e₁ f c₁)
    by_cases c₂ : f < ρ.g + 80
    · simpa only [show ρ.g + (f - ρ.g) = f by omega, add_left_inj] using coin (congrFun e₂ ⟨f - ρ.g, by omega⟩)
    by_cases c₃ : f < ρ.g + 80 + ρ.links
    · simpa only [show ρ.g + 80 + (f - (ρ.g + 80)) = f by omega, add_left_inj] using coin (congrFun e₃ ⟨f - (ρ.g + 80), by omega⟩)
    · have := numeral_inj e₄ (f - (ρ.g + 80 + ρ.links)) (by omega)
      rwa [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_range', one_mul, Nat.add_sub_cancel' (by omega)] at this
  · simp only [Fintype.card_prod, Fintype.card_pi, Fintype.card_fin, prod_const, card_univ, ZMod.card, Fintype.card_bool, h.rands, Row.G, ← pow_add, ← pow_mul]
    congr 1; ring
theorem draws : Draws := fun ρ h J R g => ext_mean fun φ => by
  have := mean_bij (parts_bijective (forms ρ h) R g) fun p => φ (fun n => ρ.number (p.1 n).1 (p.1 n).2.1 (p.1 n).2.2, p.2)
  rw [mean_map']
  refine this.trans ?_
  simp only [mean_unif_prod, Row.kitLaw, Ladder.pmf_map, Ladder.each_map, Ladder.each_unif, mean_bind', mean_map, mean_pure']
end Ogive.Wires
