import Rejected.NttB
open Finset Real
namespace Rejected
noncomputable section
open Classical

attribute [local irreducible] suppIn

theorem one_le_Ssum {a : ℝ} (ha : 0 < a) (T : Finset (Fin 256)) : 1 ≤ Ssum a T := by
  have h0 : (0 : Poly) ∈ suppIn T := Ntt.mem_suppIn.2 fun _ _ => rfl
  have := single_le_sum (f := Ntt.Wp a) (fun d _ => Ntt.Wp_nonneg ha d) h0
  rw [Ntt.Wp_zero] at this
  exact this

namespace Ntt
theorem Delta_eq {q : ℕ} [NeZero q] {I J K : Type} [Fintype I] [Fintype J] [Fintype K] [Zero K] [DecidableEq K]
    (a b : ℝ) (A : J → I → ZMod q) (Φ : K → J → ZMod q) (hΦ : Function.Bijective Φ) (h0 : Φ 0 = 0) :
    Delta a b A = ∑ c ∈ univ.erase (0 : K), W a (Φ c) * W b (app (fun i j => A j i) (Φ c)) := by
  unfold Delta
  refine (Finset.sum_bijective Φ hΦ (fun c => ?_) (fun _ _ => rfl)).symm
  simp only [mem_erase, mem_univ, and_true]
  rw [← h0]
  exact hΦ.1.ne_iff.symm

theorem group {K T : Type} [Fintype K] [Fintype T] [DecidableEq K] [DecidableEq T] (z : K) (e : T) (σ : K → T)
    (hσ : ∀ c, c ≠ z → σ c ≠ e) (f : K → ℝ) (hf : ∀ c, 0 ≤ f c) (H : T → ℝ) (hH : ∀ t, 0 ≤ H t)
    (X : T → Finset K) (hX : ∀ c, c ∈ X (σ c)) (hz : ∀ t, z ∈ X t) :
    ∑ c ∈ univ.erase z, f c * H (σ c) ≤ ∑ t ∈ univ.erase e, (∑ c ∈ X t, f c - f z) * H t := by
  rw [← sum_fiberwise_of_maps_to (s := univ.erase z) (t := univ.erase e) (g := σ)
    (fun c hc => mem_erase.2 ⟨hσ c (mem_erase.1 hc).1, mem_univ _⟩)]
  refine sum_le_sum fun t _ => ?_
  have h1 : ∑ c ∈ (univ.erase z).filter (fun c => σ c = t), f c * H (σ c)
      = (∑ c ∈ (univ.erase z).filter (fun c => σ c = t), f c) * H t := by
    rw [sum_mul]
    exact sum_congr rfl fun c hc => by rw [(mem_filter.1 hc).2]
  rw [h1]
  refine mul_le_mul_of_nonneg_right ?_ (hH t)
  rw [← add_sum_erase _ f (hz t), add_sub_cancel_left]
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun c _ _ => hf c)
  intro c hc
  obtain ⟨h2, h3⟩ := mem_filter.1 hc
  exact mem_erase.2 ⟨(mem_erase.1 h2).1, h3 ▸ hX c⟩

theorem by_card {ι : Type} [Fintype ι] [DecidableEq ι] (f : ℕ → ℝ) :
    ∑ T ∈ univ.erase (∅ : Finset ι), f T.card
      = ∑ r ∈ Icc 1 (Fintype.card ι), (Nat.choose (Fintype.card ι) r : ℝ) * f r := by
  have h := sum_powerset_apply_card f (x := (univ : Finset ι))
  rw [powerset_univ, card_univ, ← add_sum_erase _ _ (mem_univ (∅ : Finset ι)),
    ← add_sum_erase _ _ (mem_range.2 (Nat.succ_pos _))] at h
  simp only [card_empty, Nat.choose_zero_right, one_smul, nsmul_eq_mul, Nat.cast_one, one_mul] at h
  rw [add_left_cancel h]
  refine sum_congr ?_ fun _ _ => rfl
  ext r; simp only [mem_erase, mem_range, mem_Icc]; omega
end Ntt

/-- A first step in bounding the mean. -/
theorem mean_le (k l : ℕ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∑ A : Mat k l, Delta a b (flat A)) / Fintype.card (Mat k l)
      ≤ ∑ T ∈ univ.erase (∅ : Finset (Fin 256)), (Ssum a T ^ k - 1) * (Ssum b T / (q : ℝ) ^ T.card) ^ l := by
  have hc : (0 : ℝ) < Fintype.card (Mat k l) := Nat.cast_pos.2 Fintype.card_pos
  have h1 : ∑ A : Mat k l, Delta a b (flat A) = Fintype.card (Mat k l) * ∑ c ∈ univ.erase (0 : Fin k → Poly),
      (∏ r, Ntt.Wp a (c r)) * (Ssum b (Ntt.supp c) / (q : ℝ) ^ (Ntt.supp c).card) ^ l := by
    rw [sum_congr rfl fun A _ => Ntt.Delta_eq a b (flat A) Ntt.Phi (Ntt.Phi_bijective k) (Ntt.Phi_zero k),
      sum_comm, mul_sum]
    refine sum_congr rfl fun c _ => ?_
    rw [← mul_sum, Ntt.mean_W, Ntt.W_Phi, mul_left_comm]
  rw [h1, mul_div_cancel_left₀ _ hc.ne']
  refine le_trans (Ntt.group (0 : Fin k → Poly) (∅ : Finset (Fin 256)) Ntt.supp ?_
    (fun c => ∏ r, Ntt.Wp a (c r)) (fun c => prod_nonneg fun r _ => Ntt.Wp_nonneg ha _)
    (fun T => (Ssum b T / (q : ℝ) ^ T.card) ^ l)
    (fun T => pow_nonneg (div_nonneg (le_trans zero_le_one (one_le_Ssum hb T)) (pow_nonneg Ntt.q_pos.le _)) _)
    (fun T => Fintype.piFinset fun _ => suppIn T) ?_ ?_) (le_of_eq ?_)
  · intro c hc h
    apply hc
    funext r s
    by_contra h2
    have : s ∈ Ntt.supp c := mem_filter.2 ⟨mem_univ _, r, h2⟩
    rw [h] at this
    exact notMem_empty _ this
  · intro c
    rw [Fintype.mem_piFinset]
    intro r
    rw [Ntt.mem_suppIn]
    intro s hs
    by_contra h2
    exact hs (mem_filter.2 ⟨mem_univ _, r, h2⟩)
  · intro T
    rw [Fintype.mem_piFinset]
    intro r
    exact Ntt.mem_suppIn.2 fun _ _ => rfl
  · refine sum_congr rfl fun T _ => ?_
    have h2 := prod_univ_sum (fun _ : Fin k => suppIn T) (fun _ d => Ntt.Wp a d)
    rw [prod_const, card_univ, Fintype.card_fin] at h2
    have h3 : ∏ r : Fin k, Ntt.Wp a ((0 : Fin k → Poly) r) = 1 := prod_eq_one fun r _ => Ntt.Wp_zero a
    beta_reduce
    rw [← h2, h3]
    rfl

theorem mean_le_of (k l : ℕ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (sa sb : ℕ → ℝ)
    (hsa : ∀ T : Finset (Fin 256), T.Nonempty → Ssum a T ≤ sa T.card)
    (hsb : ∀ T : Finset (Fin 256), T.Nonempty → Ssum b T ≤ sb T.card) :
    (∑ A : Mat k l, Delta a b (flat A)) / Fintype.card (Mat k l)
      ≤ ∑ r ∈ Icc 1 256, (Nat.choose 256 r : ℝ) * ((sa r ^ k - 1) * (sb r / (q : ℝ) ^ r) ^ l) := by
  refine le_trans (mean_le k l ha hb) ?_
  have h := Ntt.by_card (ι := Fin 256) (fun r => (sa r ^ k - 1) * (sb r / (q : ℝ) ^ r) ^ l)
  rw [Fintype.card_fin] at h
  rw [← h]
  refine sum_le_sum fun T hT => ?_
  have hne : T.Nonempty := nonempty_iff_ne_empty.2 (mem_erase.1 hT).1
  have a1 := one_le_Ssum ha T
  have b0 : 0 ≤ Ssum b T := le_trans zero_le_one (one_le_Ssum hb T)
  have hq : (0 : ℝ) ≤ (q : ℝ) ^ T.card := pow_nonneg Ntt.q_pos.le _
  have a2 : Ssum a T ^ k ≤ sa T.card ^ k := pow_le_pow_left₀ (le_trans zero_le_one a1) (hsa T hne) k
  have a3 : 1 ≤ Ssum a T ^ k := one_le_pow₀ a1
  exact mul_le_mul (by linarith)
    (pow_le_pow_left₀ (div_nonneg b0 hq) (div_le_div_of_nonneg_right (hsb T hne) hq) l)
    (pow_nonneg (div_nonneg b0 hq) l) (by linarith)

end
end Rejected
