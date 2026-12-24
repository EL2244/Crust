import MoulinHelped.Proof.MacField
import MoulinHelped.Witness.FastControls.AlgSame
open Moulin MoulinMajority MoulinMajority.Check MoulinHelped.MacField
noncomputable section
namespace MoulinHelped.Fast.Ablation
open Classical Finset Function Shared.Games Moulin.Proof Polynomial

theorem alg_elem4_two (e b : Fp) : MacField.ofCoords ![e, b, 0, 0] = e • (1 : MacField.K) + (AdjoinRoot.root _ : MacField.K) * (b • 1) := by
  rw [elem4_eq, Fin.sum_univ_four]
  simp
theorem noFactor : NoFactor := by
  refine ⟨alg_gateGapF_true, fun α g gv a hα h => ?_, fun α g => ?_⟩
  · rw [sigmaSum, if_pos rfl, mul_eq_zero] at h
    rcases h with h | h
    · exact absurd h hα
    rw [← alg_elem4_two, LinearEquiv.map_eq_zero_iff] at h
    have h0 := congr_fun h 0; have h1 := congr_fun h 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply] at h0 h1
    exact ⟨(sub_eq_zero.1 h0).symm, sub_eq_zero.1 h1⟩
  · simp [sigmaSum]

section Roots
variable {K : Type} [Field K]
def alg_tagPoly (N : ℕ) (ε : K) (c : ℕ → K) : K[X] :=
  Polynomial.C ε + ∑ b ∈ range N, Polynomial.C (c b) * Polynomial.X ^ (b + 1)
theorem alg_eval_tagPoly (N : ℕ) (ε : K) (c : ℕ → K) (r : K) :
    (alg_tagPoly N ε c).eval r = ε + ∑ b ∈ range N, r ^ (b + 1) * c b := by
  rw [alg_tagPoly, eval_add, eval_C, eval_finsetSum]
  congr 1
  refine sum_congr rfl fun b _ => ?_
  rw [eval_mul, eval_C, eval_pow, eval_X, mul_comm]
theorem alg_coeff_tagPoly (N : ℕ) (ε : K) (c : ℕ → K) {b : ℕ} (hb : b < N) : (alg_tagPoly N ε c).coeff (b + 1) = c b := by
  rw [alg_tagPoly, coeff_add, coeff_C, if_neg (Nat.succ_ne_zero b), zero_add, finsetSum_coeff]
  rw [sum_eq_single b (fun k _ hk => by rw [coeff_C_mul_X_pow, if_neg (by omega)]) (fun h => absurd (mem_range.2 hb) h),
    coeff_C_mul_X_pow, if_pos rfl]
theorem alg_natDegree_tagPoly (N : ℕ) (ε : K) (c : ℕ → K) : (alg_tagPoly N ε c).natDegree ≤ N := by
  refine (natDegree_add_le _ _).trans (max_le (by rw [natDegree_C]; exact Nat.zero_le _) ?_)
  refine natDegree_sum_le_of_forall_le _ _ fun b hb => (natDegree_C_mul_X_pow_le _ _).trans ?_
  rw [mem_range] at hb; omega
theorem alg_sub_roots [Fintype K] (N : ℕ) (ε : K) (c : ℕ → K) (hp : alg_tagPoly N ε c ≠ 0) :
    univ.filter (fun x => ε + ∑ b ∈ range N, x ^ (b + 1) * c b = 0) ⊆ (alg_tagPoly N ε c).roots.toFinset := fun x hx => by
  rw [mem_filter] at hx
  rw [Multiset.mem_toFinset, mem_roots hp, IsRoot, alg_eval_tagPoly]; exact hx.2
theorem alg_roots_tagPoly [Fintype K] (N : ℕ) (ε : K) (c : ℕ → K) (b : ℕ) (hb : b < N) (hc : c b ≠ 0) :
    #(univ.filter fun x => ε + ∑ b ∈ range N, x ^ (b + 1) * c b = 0) ≤ N :=
  have hp : alg_tagPoly N ε c ≠ 0 := fun h => hc (by rw [← alg_coeff_tagPoly N ε c hb, h, coeff_zero])
  ((card_le_card (alg_sub_roots N ε c hp)).trans (Multiset.toFinset_card_le _)).trans
    ((card_roots' _).trans (alg_natDegree_tagPoly N ε c))
end Roots
theorem formedAfter : FormedAfter :=
  ⟨alg_tagTestF_false, fun c r => ⟨-∑ b ∈ range 369, r ^ (b + 1) * c b, neg_add_cancel _⟩,
    fun ε c ⟨b, hb, hc⟩ => by convert alg_roots_tagPoly 369 ε c b hb hc; rfl⟩

theorem alg_skip_hide (n : ℕ × ℕ) (v δ : Vals) (b : Kp × MoulinMajority.Kq) :
    skip n (v + cut n δ + cat n 0 (MoulinMajority.narrow b)) = skip n v + MoulinMajority.narrow b := by
  funext i; ext <;> simp [skip, cut, cat]
theorem alg_sums_hide (n : ℕ × ℕ) (r : Kp × MoulinMajority.Kq) (v δ : Vals) (b : Kp × MoulinMajority.Kq) :
    ((∑ k ∈ range n.1, ((v + cut n δ + cat n 0 (MoulinMajority.narrow b)) k).1 • r.1 ^ (k + 1),
      ∑ k ∈ range n.2, ((v + cut n δ + cat n 0 (MoulinMajority.narrow b)) k).2 • r.2 ^ (k + 1)) : Kp × MoulinMajority.Kq) =
    (∑ k ∈ range n.1, (v k).1 • r.1 ^ (k + 1), ∑ k ∈ range n.2, (v k).2 • r.2 ^ (k + 1)) +
    (∑ k ∈ range n.1, (δ k).1 • r.1 ^ (k + 1), ∑ k ∈ range n.2, (δ k).2 • r.2 ^ (k + 1)) := by
  ext <;> simp only [Prod.fst_add, Prod.snd_add, ← sum_add_distrib] <;> refine sum_congr rfl fun k hk => ?_ <;>
    simp [cut, cat, (mem_range.1 hk), add_smul]
theorem alg_moved (n : ℕ × ℕ) (r : Kp × MoulinMajority.Kq) (v : Vals) (d : Fp) (hn : 0 < n.1) :
    fitSumB false n r (v + ofP (Pi.single 0 d)) = fitSumB false n r v + MoulinMajority.narrow (d • r.1, 0) := by
  simp only [fitSumB, Bool.false_eq_true, if_false, zero_add]
  have hs : ∑ k ∈ range n.1, (Pi.single 0 d : ℕ → Fp) k • r.1 ^ (k + 1) = d • r.1 := by
    rw [sum_eq_single 0 (fun k _ hk => by rw [Pi.single_eq_of_ne hk, zero_smul]) (fun h => absurd (mem_range.2 hn) h)]
    simp
  rw [← MoulinMajority.narrow_add]; congr 1; ext
  · simp only [Pi.add_apply, Prod.fst_add, ofP, add_smul, sum_add_distrib, hs]
  · simp [ofP]
theorem noBlind : NoBlind := by
  refine ⟨alg_fitSumB_true, alg_handingF_true, fun n r v δ => ?_, fun n r v d hn hr hd h => ?_⟩
  · refine ⟨-(∑ k ∈ range n.1, (δ k).1 • r.1 ^ (k + 1), ∑ k ∈ range n.2, (δ k).2 • r.2 ^ (k + 1)), ?_⟩
    unfold fitSum; rw [alg_skip_hide, MoulinMajority.wide_add, MoulinMajority.wide_narrow, alg_sums_hide]; congr 1; abel
  · rw [alg_moved n r v d hn, add_eq_left] at h
    have h0 := narrow_injective (h.trans narrow_zero.symm)
    exact smul_ne_zero hd hr (congr_arg Prod.fst h0)
end MoulinHelped.Fast.Ablation
