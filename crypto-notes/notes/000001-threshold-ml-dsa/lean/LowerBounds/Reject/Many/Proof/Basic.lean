import LowerBounds.Reject.Many.Statement
import LowerBounds.Reject.Check.Proof.Box
import LowerBounds.Reject.Proof.Local
/-! # Many challenges under exact simulation

The test restricted to each challenge is a test of the single-challenge class. For boxes, move every key part to 0:
the chance of a pass at given responses does not change, and the responses under all challenges are then the nonce. -/
noncomputable section
namespace LowerBounds.Reject.Many
open Classical Common Function Finset
open scoped ENNReal

variable {U R Z : Type} {T K : ℕ}

theorem meanM_finsum {D ι : Type} (s : Finset ι) (p : PMF D) (f : ι → D → ℝ≥0∞) :
    mean p (fun d => ∑ i ∈ s, f i d) = ∑ i ∈ s, mean p (f i) := by
  unfold mean
  simp only [mul_sum]
  exact Summable.tsum_finsetSum fun i _ => ENNReal.summable

theorem manyExact_holds : ManyExact := by
  intro U R Z T K A acc V hacc hkf hland
  have hle : ∀ x k, acc x k ≤ 1 := fun x k => (single_le_sum (fun k _ => zero_le) (mem_univ k)).trans (hacc x)
  unfold passUnder
  rw [meanM_finsum]
  refine sum_le_sum fun k _ => ?_
  have h := (localIsBest_holds U R Z T (fun j => (A j).at k) V).1 (fun x => acc x k) (fun x => hle x k) ?_ ?_
  · exact h
  · intro j x hx
    obtain ⟨G, hG⟩ := hkf j x hx
    exact ⟨G k, fun u hu => hG u hu k⟩
  · intro x hx h0
    exact hland x k hx h0

theorem l1Error_restrict (κ : PMF U) (F : U → Fin K × Z → ℝ≥0∞) (k : Fin K) :
    l1Error κ (fun u z => F u (k, z)) ≤ l1Error κ F := by
  unfold l1Error
  refine le_iInf fun G => (iInf_le _ (fun z => G (k, z))).trans ?_
  refine mean_mono _ fun u _ => ?_
  exact ENNReal.tsum_comp_le_tsum_of_injective
    (fun z z' (h : ((k, z) : Fin K × Z) = (k, z')) => (Prod.ext_iff.1 h).2)
    (fun kz => (F u kz - G kz) + (G kz - F u kz))

theorem l1Restricts_holds : L1Restricts := fun _ _ _ κ F k => l1Error_restrict κ F k

theorem passAt_const (A : Fin T → Party U R Z) (acc : (Fin T → U × R) → ℝ≥0∞) (hkf : KeyFree A acc)
    (u u₀ : Fin T → U) (hu : ∀ i, u i ∈ (A i).key.support) (hu₀ : ∀ i, u₀ i ∈ (A i).key.support) (z : Fin T → Z) :
    passAt A acc u z = passAt A acc u₀ z := by
  have h : ∀ s : Finset (Fin T), passAt A acc (s.piecewise u₀ u) z = passAt A acc u z := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert j s hj ih =>
      rw [piecewise_insert, passAt_update A acc hkf _ (fun i => ?_) j _ (hu₀ j), ih]
      unfold Finset.piecewise
      split_ifs
      exacts [hu₀ i, hu i]
  simpa using (h univ).symm

theorem passRate_le_at (A : Fin T → Party U R Z) (acc : (Fin T → U × R) → ℝ≥0∞) (hkf : KeyFree A acc)
    (u₀ : Fin T → U) (hu₀ : ∀ i, u₀ i ∈ (A i).key.support) : passRate A acc ≤ ∑' z, passAt A acc u₀ z := by
  rw [passRate_eq]
  refine (ENNReal.tsum_le_tsum fun u => ?_ :
    _ ≤ ∑' u : Fin T → U, (∏ i, (A i).key (u i)) * ∑' z, passAt A acc u₀ z).trans ?_
  · by_cases hu : ∀ i, u i ∈ (A i).key.support
    · simp only [passAt_const A acc hkf u u₀ hu hu₀, le_refl]
    · rw [key_prod_zero A u hu, zero_mul, zero_mul]
  · rw [ENNReal.tsum_mul_right, key_mass_one, one_mul]

theorem scale_zero (c : Fin 256 → ℤ) : scale c (0 : Vec 5 ℤ) = 0 := by
  funext i; rw [scale_apply]; simp

theorem boxManyExact_holds : BoxManyExact := by
  intro T K c κ η a acc hc hκ hz ha hacc hkf hland
  let A : Fin K → Fin T → Party (Vec 5 ℤ) (Vec 5 ℤ) (Vec 5 ℤ) := fun k j => boxParty (c k) (κ j) (a j)
  let B : Fin T → Party (Vec 5 ℤ) (Vec 5 ℤ) (Vec 5 ℤ) := fun j => boxParty 0 (κ j) (a j)
  have hle : ∀ k x, acc x k ≤ 1 := fun k x => (single_le_sum (fun k _ => zero_le) (mem_univ k)).trans (hacc x)
  have hk : ∀ k, KeyFree (A k) fun x => acc x k := fun k j x hx => by
    obtain ⟨G, hG⟩ := hkf j x hx
    exact ⟨G k, fun u hu => hG u hu k⟩
  have hl : ∀ k, Lands (A k) (fun x => acc x k) Verifies := fun k x hx h0 => hland x k hx h0
  have h0 : ∀ k i, (0 : Fin T → Vec 5 ℤ) i ∈ (A k i).key.support := fun _ i => hz i
  have hcut : ∀ k j z y, (A k j).cut 0 z y = (B j).cut 0 z y := by
    intro k j z y
    unfold Party.cut
    have e : ∀ c' : Fin 256 → ℤ, y.1 = 0 → (boxParty c' (κ j) (a j)).resp y.1 y.2 = y.2 := fun c' h => by
      show y.2 + scale c' y.1 = y.2
      rw [h, scale_zero, add_zero]
    by_cases h : y.1 = 0
    · simp only [A, B, e _ h]
      rfl
    · rw [if_neg fun h' => h h'.1, if_neg fun h' => h h'.1]
  have hsum : ∀ z, ∑ k, passAt (A k) (fun x => acc x k) 0 z = passAt B (fun x => ∑ k, acc x k) 0 z := by
    intro z
    unfold passAt
    simp only [Pi.zero_apply, hcut, mul_sum]
    exact (Summable.tsum_finsetSum fun i _ => ENNReal.summable).symm
  unfold passUnder
  rw [meanM_finsum, Check.boxFactorAtLargest_holds, ← Check.ceiling_wBox]
  refine (sum_le_sum fun k _ => passRate_le_at (A k) _ (hk k) 0 (h0 k)).trans ?_
  rw [← Summable.tsum_finsetSum fun i _ => ENNReal.summable]
  refine ENNReal.tsum_le_tsum fun z => ?_
  split_ifs with hz
  · by_cases hin : ∀ j i, -(a j : ℤ) + 1 + ((49 * η j : ℕ) : ℤ) ≤ z j i ∧ z j i ≤ a j - ((49 * η j : ℕ) : ℤ)
    · rw [hsum]
      refine (passAt_le_shown B _ hacc 0 z).trans (prod_le_prod' fun j _ => ?_)
      have hw : 2 * a j - 1 + 1 = 2 * a j := by have := ha j; omega
      beta_reduce
      rw [Check.wBox_eq, if_pos (hin j), box_shown, boxInt_apply, hw]
      split_ifs
      · exact le_rfl
      · exact zero_le
    · refine (sum_eq_zero fun k _ => le_antisymm ?_ zero_le).le.trans zero_le
      obtain ⟨j, hj⟩ := not_forall.1 hin
      refine (passAt_le_env (A k) _ (hle k) (hk k) 0 (h0 k) z).trans (prod_eq_zero (mem_univ j) ?_).le
      rw [box_envelope (c k) (hc k) (hκ j) (a j) (ha j), if_neg]
      push_cast at hj
      exact hj
  · exact (sum_eq_zero fun k _ => passAt_out (A k) _ Verifies (hl k) 0 (h0 k) z hz).le

end LowerBounds.Reject.Many
