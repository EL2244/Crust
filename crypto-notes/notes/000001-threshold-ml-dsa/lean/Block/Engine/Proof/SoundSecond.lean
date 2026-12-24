import Block.Engine.Proof.SoundRing
import Block.Engine.Proof.SoundThird
import Moulin.Proof.Engine.SoundSecond
open Common Moulin.Base
noncomputable section
namespace MoulinBlock.Engine
export Moulin.Engine (Sound.bridge_hit Sound.modOf_dvd Sound.prime_of_not_dvd Sound.rows_hit prime_q)
end MoulinBlock.Engine
namespace MoulinBlock.Engine.Sound
open Classical Finset
open scoped ENNReal
variable {G : Setup}

variable (D : Scene G) (V : Field G → O) (w : Part G → O)
theorem eta_eq (c : Fin 36) (h : c.val < 12) (r : Fin 256) : D.η c r = (D.c2.1 ⟨c, h⟩ r).val := by
  simp only [Scene.η, nth, dif_pos h, dif_pos r.2]
theorem bridge_chance [Fintype (Fin 12 → Fin 256 → Fin (Q - 1 + 1))] (pr : Fin 3 → Fin 256 → ℤ)
    (b : Fin 3 → Fin 728 × Cell ⊕ Fin 8388608 → Fq) : mean (unif (Fin 12 → Fin 256 → Fin (Q - 1 + 1)))
      (fun η => if BadBridge { D with c2 := (η, b) } V w pr then 1 else 0) ≤ 3 / π2 ^ 4 := by
  let ev (i : Fin 3) (η : Fin 12 → Fin 256 → Fin (Q - 1 + 1)) : Prop := (∃ r, ¬ image D V w i r ≡ pr i r [ZMOD modOf i]) ∧
    ∀ k : Fin 4, ∑ r, ((η ⟨4 * i + k, by omega⟩ r).val : ℤ) * (image D V w i r - pr i r) +
      co (mask D V w (Fin.natAdd 6 (⟨4 * i + k, by omega⟩ : Fin 36))) 0 ≡ 0 [ZMOD modOf i]
  have one (i : Fin 3) : mean (unif _) (fun η => if ev i η then 1 else 0) ≤ ((π2 : ℝ≥0∞) ^ 4)⁻¹ := by
    by_cases h : ∃ r, ¬ image D V w i r ≡ pr i r [ZMOD modOf i]
    · obtain ⟨r, hr⟩ := h
      obtain ⟨p, hp, hM, hle, hd⟩ := prime_of_not_dvd i (a := image D V w i r - pr i r) fun e =>
        hr (Int.modEq_iff_dvd.2 e).symm
      have hQ : p ∣ Q - 1 + 1 := by rw [Nat.sub_add_cancel (by norm_num)]; exact hM.trans (modOf_dvd i)
      refine (mean_mono _ fun η _ => ?_).trans ((bridge_hit hp hM hQ i (fun r => image D V w i r - pr i r)
        (fun k => co (mask D V w (Fin.natAdd 6 (⟨4 * i + k, by omega⟩ : Fin 36))) 0) ⟨r, hd⟩).trans (by gcongr))
      split_ifs with a b
      · rfl
      · exact (b a.2).elim
      all_goals exact zero_le
    · exact mean_le _ fun η _ => by rw [if_neg fun e => h e.1]; exact zero_le
  refine (mean_mono _ (g' := fun η => ∑ i, if ev i η then 1 else 0) fun η _ => ?_).trans ?_
  · split_ifs with h
    · obtain ⟨i, h1, h2⟩ := h
      refine le_trans (le_of_eq (if_pos ⟨h1, fun k => ?_⟩).symm)
        (single_le_sum (f := fun i => if ev i η then (1 : ℝ≥0∞) else 0) (fun _ _ => zero_le) (mem_univ i))
      have := h2 ⟨4 * i + k, by omega⟩ (by simp only; omega)
      simp only [eta_eq _ ⟨4 * i + k, by omega⟩ (by simp only; omega)] at this
      exact this
    · exact zero_le
  · rw [mean_sum]
    refine (sum_le_sum fun i _ => one i).trans (le_of_eq ?_)
    rw [sum_const, card_fin, nsmul_eq_mul, div_eq_mul_inv]; rfl
theorem lane_chance [Fintype (Fin 3 → Fin 728 × Cell ⊕ Fin 8388608 → Fq)] (cells : Fin 728 → Cell → Fq)
    (seen : List (Form × Fq)) (η : Fin 12 → Fin 256 → Fin (Q - 1 + 1)) :
    mean (unif (Fin 3 → Fin 728 × Cell ⊕ Fin 8388608 → Fq))
      (fun b => if BadLane { D with c2 := (η, b) } V w cells seen then 1 else 0) ≤ 1 / q ^ 3 := by
  by_cases h : lapse D V w cells seen = 0
  · exact mean_le _ fun b _ => by rw [if_neg fun e => e.1 h]; exact zero_le
  have := Fact.mk prime_q
  have key := rows_hit (AddMonoidHom.id Fq) Function.surjective_id (id : Fin 3 → Fin 3) Function.injective_id _ h
    (laneMask D V w)
  rw [ZMod.card, Fintype.card_fin] at key
  rw [one_div, ← key]
  refine mean_mono _ fun b _ => ?_
  split_ifs with a c
  · rfl
  · exact (c a.2).elim
  all_goals exact zero_le
theorem secondCoin : SecondCoin := fun G D V w pr cells seen => by
  let : Fintype (Coin1 G) := .ofFinite _
  let : Fintype (Fin 12 → Fin 256 → Fin (Q - 1 + 1)) := .ofFinite _
  let : Fintype (Fin 3 → Fin 728 × Cell ⊕ Fin 8388608 → Fq) := .ofFinite _
  rw [odds, mean_flat_three]
  refine mean_le _ fun _ _ => ?_
  refine (mean_mono _ (g' := fun c => (if BadBridge { D with c2 := c } V w pr then 1 else 0) +
    if BadLane { D with c2 := c } V w cells seen then 1 else 0) fun c _ => mean_le _ fun _ _ => ?_).trans ?_
  · split_ifs <;> simp_all
  · rw [mean_add, mean_flat_prod, mean_flat_prod, mean_comm]
    exact add_le_add (mean_le _ fun b _ => bridge_chance D V w pr b) (mean_le _ fun η _ => lane_chance D V w cells seen η)
end MoulinBlock.Engine.Sound
