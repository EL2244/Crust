import LowerBounds.Votes.Statement.Lasting
/-! The chain rule along the order of the parties (Shearer's lemma), and a count over sets of `t` parties. -/
namespace LowerBounds.Votes.Lasting
open Finset LowerBounds.Entropy
variable {Ω α β : Type} [Fintype Ω] {w : Ω → ℝ} {n : ℕ} (K : Fin n → Ω → α)

omit [Fintype Ω] in
theorem det_keys {S T : Finset (Fin n)} (h : S ⊆ T) : Det (keysOf K S) (keysOf K T) := fun ω ω' e => by
  funext i
  by_cases hi : i ∈ S
  · simpa [keysOf, hi, h hi] using congrFun e i
  · simp [keysOf, hi]

theorem Hc_empty (hw : IsProb w) (Y : Ω → β) : Hc w (keysOf K ∅) Y = 0 :=
  Hc_eq_zero_of_det hw fun _ _ _ => by funext i; simp [keysOf]

theorem Hc_insert (hw : IsProb w) (Y : Ω → β) (a : Fin n) (S : Finset (Fin n)) :
    Hc w (keysOf K (insert a S)) Y = Hc w (keysOf K S) Y + Hc w (K a) fun ω => (Y ω, keysOf K S ω) := by
  rw [← Hc_pair hw]
  refine Hc_congr_left hw (fun ω ω' e => ?_) (det_trans (det_pair (fun ω ω' e => ?_) (det_keys K (subset_insert _ _)))
    (det_fst _ _))
  · simp only [Prod.mk.injEq] at e
    funext i
    by_cases hi : i = a
    · simp [keysOf, hi, e.1.1]
    · simpa [keysOf, hi] using congrFun e.1.2 i
  · simpa [keysOf] using congrFun e a

/-- What the key `i` adds to all keys before it. -/
noncomputable def step (w : Ω → ℝ) (Y : Ω → β) (i : Fin n) : ℝ := Hc w (K i) fun ω => (Y ω, keysOf K (Iio i) ω)

theorem step_le (hw : IsProb w) (Y : Ω → β) (S : Finset (Fin n)) : ∑ i ∈ S, step K w Y i ≤ Hc w (keysOf K S) Y := by
  induction S using Finset.induction_on_max with
  | empty => simp [Hc_empty K hw]
  | insert a S h ih =>
    rw [sum_insert fun ha => lt_irrefl _ (h a ha), Hc_insert K hw]
    have : step K w Y a ≤ Hc w (K a) fun ω => (Y ω, keysOf K S ω) := cond_mono hw
      (det_pair (det_fst _ _) (det_trans (det_keys K fun i hi => mem_Iio.2 (h i hi)) (det_snd _ _)))
    linarith

theorem step_eq (hw : IsProb w) (Y : Ω → β) (S : Finset (Fin n)) (hS : ∀ i ∈ S, Iio i ⊆ S) :
    Hc w (keysOf K S) Y = ∑ i ∈ S, step K w Y i := by
  induction S using Finset.induction_on_max with
  | empty => simp [Hc_empty K hw]
  | insert a S h ih =>
    have low : ∀ i ∈ insert a S, ∀ j, j < i → j ∈ S := fun i hi j hj => by
      refine (mem_insert.1 (hS i hi (mem_Iio.2 hj))).resolve_left ?_
      rintro rfl
      rcases mem_insert.1 hi with rfl | hi
      exacts [lt_irrefl _ hj, lt_asymm hj (h i hi)]
    have e : S = Iio a := Subset.antisymm (fun i hi => mem_Iio.2 (h i hi)) fun j hj =>
      low a (mem_insert_self _ _) j (mem_Iio.1 hj)
    rw [sum_insert fun ha => lt_irrefl _ (h a ha), Hc_insert K hw,
      ih fun i hi j hj => low i (mem_insert_of_mem hi) j (mem_Iio.1 hj), add_comm, step, ← e]

theorem subadd (hw : IsProb w) (Y : Ω → β) (S : Finset (Fin n)) : Hc w (keysOf K S) Y ≤ ∑ i ∈ S, Hc w (K i) Y := by
  induction S using Finset.induction_on with
  | empty => simp [Hc_empty K hw]
  | insert a S h ih =>
    rw [sum_insert h, Hc_insert K hw]
    have := submod hw (K a) Y (keysOf K S)
    linarith

/-- If each set of `t` numbers sums to `χ` or more, then `m ≥ t` numbers sum to `m χ / t` or more. -/
theorem sum_ge (d : Fin n → ℝ) (χ : ℝ) (t : ℕ) (ht : 1 ≤ t) (h : ∀ S : Finset (Fin n), S.card = t → χ ≤ ∑ i ∈ S, d i) :
    ∀ (m : ℕ) (A : Finset (Fin n)), A.card = t + m → (t + m : ℝ) * χ ≤ t * ∑ i ∈ A, d i
  | 0, A, hA => by simpa using mul_le_mul_of_nonneg_left (h A hA) (Nat.cast_nonneg t)
  | m + 1, A, hA => by
    obtain ⟨a, ha, hmax⟩ := exists_max_image A d (card_pos.1 (by omega))
    have ih := sum_ge d χ t ht h m (A.erase a) (by rw [card_erase_of_mem ha]; omega)
    obtain ⟨S, hS, hc⟩ := exists_subset_card_eq (s := A) (n := t) (by omega)
    have h1 := (h S hc).trans (sum_le_card_nsmul S d (d a) fun i hi => hmax i (hS hi))
    rw [hc, nsmul_eq_mul] at h1
    rw [← add_sum_erase A d ha]
    push_cast
    linarith

theorem claim_holds : Claim := by
  intro Ω α β γ δ _ w n t K Z X x hw ht htn hind hdet
  set χ := Hc w x fun ω => (Z ω, X ω)
  set Y : Ω → (β × γ) × δ := fun ω => ((Z ω, X ω), x ω)
  have each : ∀ S : Finset (Fin n), S.card = t → χ ≤ ∑ i ∈ S, (Hc w (K i) Z - step K w Y i) := fun S hS => by
    have a1 : Hc w (keysOf K S) (fun ω => (Z ω, X ω)) ≤ Hc w (keysOf K S) Z := submod hw _ _ _
    have a2 : Hc w (fun ω => (keysOf K S ω, x ω)) (fun ω => (Z ω, X ω)) ≤ Hc w (keysOf K S) fun ω => (Z ω, X ω) :=
      Hc_le_of_det hw (det_pair (det_fst _ _) (det_trans (hdet S hS) (det_pair (det_snd _ _) (det_fst _ _))))
    rw [Hc_pair hw] at a2
    have a3 := step_le K hw Y S
    have a4 := subadd K hw Z S
    rw [sum_sub_distrib]
    linarith
  have all := sum_ge _ χ t ht each (n - t) univ (by simp; omega)
  rw [sum_sub_distrib, ← hind, ← step_eq K hw Y univ fun _ _ => subset_univ _, Nat.cast_sub htn] at all
  have b1 : Hc w (keysOf K univ) Z ≤ Hc w (fun ω => (keysOf K univ ω, (x ω, X ω))) Z :=
    Hc_le_of_det hw (det_trans (det_fst _ _) (det_fst _ _))
  rw [Hc_pair hw, Hc_pair hw] at b1
  have b2 : Hc w (keysOf K univ) (fun ω => (Z ω, (x ω, X ω))) = Hc w (keysOf K univ) Y :=
    Hc_congr_right hw (fun ω ω' e => by simp only [Y, Prod.mk.injEq] at e ⊢; tauto)
      fun ω ω' e => by simp only [Y, Prod.mk.injEq] at e ⊢; tauto
  have b3 := Hc_le_H hw X Z
  have t0 : (0 : ℝ) < t := by exact_mod_cast ht
  rw [div_mul_eq_mul_div, div_le_iff₀ t0]
  nlinarith

end LowerBounds.Votes.Lasting
