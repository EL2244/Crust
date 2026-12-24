import MoulinMajority.Proof.PostPlan
import MoulinMajority.Witness.Packed.Lucky
open Common
noncomputable section
namespace MoulinMajority.Packed.Ablation.Game.Fit
open Classical Finset Function Shared.Games Moulin.Proof
variable {G : Setup} {t : Task G}

theorem unlucky_congr (hk : t.slots ≠ 0) {V V' : Dealt} (hf : ∀ n, n / t.slots < (count t false).1 → V false n = V' false n)
    (ht : ∀ n < (count t true).1, V true n = V' true n) : Unlucky t V → Unlucky t V' := by
  have hr : roots t ≤ start t 11 := Find.start_le t
  have hcf : (count t false).1 = rest t false + start t 11 + 24 := by simp [count]
  have hct : top t true + 32 ≤ (count t true).1 := by simp only [top, count, if_true]; omega
  have hch : ∀ n, n ≤ 24 → ch t V true n = ch t V' true n := fun n hn => by
    unfold ch; congr 1; funext c; exact ht _ (by have := c.2; omega)
  rintro (⟨g, hg, s, hs, h⟩ | h | ⟨e, he, h⟩)
  · refine .inl ⟨g, hg, s, hs, ?_⟩
    rw [← hf _ (by rw [Nat.add_comm, Nat.add_mul_div_left _ _ (Nat.pos_of_ne_zero hk), Nat.div_eq_of_lt hs]; omega)]
    exact h
  · exact .inr (.inl (by rw [← hch 8 (by omega)]; exact h))
  · exact .inr (.inr ⟨e, he, by rw [← hch 24 le_rfl]; exact h⟩)

variable (r : ℕ → Broadcast G) (T : Table G)
theorem reply2_dith (ht : Ok t) (δ δ' : Party G → ℕ → Pair) (j : Party G) :
    t.receives 1 0 (Wit.oOf t r T δ j).received = t.receives 1 0 (Wit.oOf t r T δ' j).received := by
  have stage (v : Party G → ℕ → Pair) : t.receives 1 0 (Wit.oOf t r T v j).received = t.receives 1 0 fun b i =>
      if i = j then outputs t (fun i => ((Find.dealSent t i).body (Wit.own₀ T 0 i)).deal b j) else 0 := by
    rw [Wit.oOf, Wit.build_reply2 (show 2 ≤ 17 by omega)]
    show t.receives 1 0 (t.receives 1 ((Wit.build t r T v 1).2 j).received _) = _
    rw [show ((Wit.build t r T v 1).2 j).received = 0 from Task.hands_zero t _ _, Find.hands_hands]
    congr 1; funext b i; split_ifs
    · rw [Wit.due_two ht]
      congr 1; funext i'
      rw [Wit.dealSent_keys (Wit.build_keys t r T v 1 i'), Wit.dealSent_keys (o := Wit.own₀ T v i') (o' := Wit.own₀ T 0 i') rfl]
    · rfl
  rw [stage, stage]

theorem unlucky_dith (ht : Ok t) (δ : Party G → ℕ → Pair) :
    Unlucky t (values t (pointsOf t (Wit.oOf t r T δ))) → Unlucky t (values t (pointsOf t (Wit.oOf t r T 0))) := by
  have hk := ht.packed
  have e : ∀ j ∈ t.parties \ G.corrupt, Find.SameDeal t (Wit.oOf t r T δ j) (Wit.oOf t r T 0 j) := fun j _ =>
    ⟨by rw [Wit.oOf, Wit.oOf, Wit.build_keys, Wit.build_keys]; rfl, reply2_dith r T ht 0 δ j⟩
  refine unlucky_congr hk (fun n hn => ?_) fun n hn => ?_
  · exact (Find.values_congr hk e false (by simpa using hn)).symm
  · exact (Find.values_congr hk e true (by simpa using hn)).symm
end MoulinMajority.Packed.Ablation.Game.Fit
