import Refine.MoulinMajorityFull.Stock.Proof.Size
import Refine.MoulinMajorityFull.Witness.Top.Prem
/-! # The premises at two committees of 67 of 100 -/
noncomputable section
namespace Refine.MoulinMajorityFull.Stock
open Classical Finset Common Shared.Games Moulin.Proof MoulinMajority

theorem mem_all {n : ℕ} (p : Fin n → Prop) (D : DecidablePred p) (j : Fin n) : j ∈ @filter _ p D univ ↔ p j :=
  mem_filter.trans (and_iff_right (mem_univ _))
theorem mem_on (ρ : ℕ) (j : Fin 200) : j ∈ wide.members ρ ↔ j.val / 100 = ρ := mem_all (fun j => wide.committee j = ρ) _ j
theorem mem_C (j : Fin 200) : j ∈ wide.corrupt ↔ j.val % 100 < 33 := mem_all (fun j => j.val % 100 < 33) _ j
theorem counts : ∀ ρ < 2, #(univ.filter fun j : Fin 200 => j.val / 100 = ρ) = 100 ∧
    #(univ.filter fun j : Fin 200 => j.val / 100 = ρ ∧ j.val % 100 < 33) = 33 := by decide +kernel
theorem wide_cards (ρ : ℕ) (h : ρ < 2) : #(wide.members ρ) = 100 ∧ #(wide.members ρ ∩ wide.corrupt) = 33 := by
  obtain ⟨h1, h2⟩ := counts ρ h
  refine ⟨(congrArg card (Finset.ext fun j => ?_)).trans h1, (congrArg card (Finset.ext fun j => ?_)).trans h2⟩
  · exact (mem_on ρ j).trans (mem_all (n := 200) (fun j => j.val / 100 = ρ) _ j).symm
  · exact mem_inter.trans ((and_congr (mem_on ρ j) (mem_C j)).trans
      (mem_all (n := 200) (fun j => j.val / 100 = ρ ∧ j.val % 100 < 33) _ j).symm)
theorem wide_empty (ρ : ℕ) (h : ¬ ρ < 2) : wide.members ρ = ∅ :=
  eq_empty_of_forall_notMem fun j hj => by
    have h1 := (mem_on ρ j).1 hj
    have h2 : j.val < 200 := j.isLt
    omega
theorem wide_ok : wide.Ok := by
  refine ⟨fun j => ⟨by simp [wide], by simp only [wide]; omega⟩, fun ρ => ⟨fun a ha b hb hab => ?_, ?_, ?_⟩⟩
  · have h1 := (mem_on ρ a).1 ha
    have h2 := (mem_on ρ b).1 hb
    have h3 : a.val < b.val := hab
    show a.val % 100 + 1 < b.val % 100 + 1
    omega
  · by_cases h : ρ < 2
    · rw [(wide_cards ρ h).2]; exact show 33 ≤ (67 - 1) / 2 by norm_num
    · rw [wide_empty ρ h]; simp
  · by_cases h : ρ < 2
    · exact .inr ⟨show 3 ≤ 67 by norm_num, by rw [(wide_cards ρ h).1]; exact show 67 ≤ 100 by norm_num, rfl⟩
    · exact .inl (wide_empty ρ h)
theorem wideKit_ok : wideKit.Ok := by
  refine ⟨wide_ok, fun j => ?_, fun _ => rfl, TopWitness.kitB_ok.2.2.2⟩
  have h2 : j.val < 200 := j.isLt
  rw [(wide_cards (wide.committee j) (show j.val / 100 < 2 by omega)).1]
  show j.val % 100 + 1 ≤ 100
  omega
theorem diagonal_le {X : Type} [Fintype X] [Nonempty X] (E : Set (X × X)) (hE : ∀ p ∈ E, p.1 = p.2) (T : ℕ)
    (hT : 2 ^ T ≤ Fintype.card X) : (PMF.uniformOfFintype (X × X)).toOuterMeasure E ≤ .ofReal (1 / 2 ^ T) := by
  refine unif_le E T ?_
  rw [Fintype.card_prod]
  refine Nat.mul_le_mul (card_le_card_of_injOn Prod.fst (fun _ _ => mem_coe.2 (mem_univ _)) fun a ha b hb e => ?_) hT
  exact Prod.ext e ((hE a (mem_filter.1 ha).2).symm.trans (e.trans (hE b (mem_filter.1 hb).2)))
theorem gen_inj (a b : Dig) (h : (TopWitness.kem2.gen a).1 = (TopWitness.kem2.gen b).1) : a = b := by
  simp only [TopWitness.kem2, List.append_cancel_right_eq] at h
  exact List.ofFn_injective h
theorem wide_clash : keyClash wideKit ≤ 1 / 2 ^ 256 :=
  ENNReal.toReal_le_of_le_ofReal (by positivity) (diagonal_le _ (fun p hp => gen_inj p.1 p.2 hp) 256 (by
    simp only [Fintype.card_fun, Fintype.card_fin]; norm_num))
theorem wide_met : WideMet := by
  refine ⟨fun ρ h => ⟨(wide_cards ρ h).1, rfl, (wide_cards ρ h).2⟩, wideKit_ok, TopWitness.kitB_takes,
    ⟨le_rfl, le_rfl, le_rfl, le_rfl, by simp [sent], le_rfl, ?_, TopWitness.caps_big.2.2.2.2.2.2.2⟩, ?_, wide_clash, by simp [own]⟩
  · refine (card_le_univ _).trans ?_
    rw [Fintype.card_fin]; exact show 200 ≤ 2 ^ 20 by norm_num
  · simp only [Reach, sent, wide]
    norm_num
end Refine.MoulinMajorityFull.Stock
