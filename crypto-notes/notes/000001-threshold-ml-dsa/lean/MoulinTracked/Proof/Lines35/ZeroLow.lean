import MoulinTracked.Proof.Lines35.Close
import MoulinTracked.Proof.Lines35.Expand
import MoulinTracked.Proof.Lines35.LibNamesHpB
import MoulinTracked.Proof.Lines35.LibNamesYD
import MoulinTracked.Proof.Lines35.ZeroData

open MeasureTheory Finset
open scoped Classical Nat

namespace MoulinTracked.Proof.Lines35.Zero

open Moulin.Proof.Renyi Moulin.Proof.Renyi.Ad MoulinTracked.Proof.Signs MoulinTracked.Proof.Signs35 MoulinTracked.Proof.Signs35.Names MoulinTracked.Proof.Signs35.Names.Tab

lemma card_H : Fintype.card (Fin H) = 675840 := Fintype.card_fin _
lemma line_le {K : ℕ} (hK : K ≤ 52) : LineLe lines rho K dm := lines_eq ▸ lineLe rho_sq hK
lemma chq_eq' {r : ℕ} (hr : r ≤ 13) : ((Fintype.card (Fin H)).choose r : ℝ) = chq r := chq_eq r hr
lemma at1_nn (L : List (ℕ × ℕ)) (i : ℕ) : 0 ≤ at1 L i := dy0 _

lemma le_of_sq {a b : ℝ} (h : a ^ 2 ≤ b ^ 2) (hb : 0 ≤ b) : a ≤ b := (abs_le_of_sq_le_sq' h hb).2

lemma normLt_of {g : (Fin H → ℝ) → ℝ} {p : ℕ} (hp : Even p) (h0 : p ≠ 0) {N : ℚ} (h : nrm (γ (Fin H)) p g < N) :
    NormLt (fun _ => g) p N := by
  unfold NormLt moment
  rw [← sum_mul, law.sum_u, one_mul, ← nrm_pow_nat hp h0]
  exact pow_lt_pow_left₀ h (nrm_nonneg _ _) h0

lemma col_sum {i : ℕ} (hi : i < 25) (r0 : ℕ) :
    ∑ r ∈ Icc r0 (2 * i + 4), ((Fintype.card (Fin H)).choose r : ℝ) * √(aRK dm r (2 * i + 4) * Tab.bq (2 * i + 4) r) ≤
      ((∑ r ∈ Icc r0 13, sq2 (2 * i + 4) r : ℚ) : ℝ) := by
  rw [Rat.cast_sum]
  refine sum_le_supp (fun r h h' => ?_) (fun r _ => by exact_mod_cast at1_nn _ _) fun r _ h => ?_
  · rw [aRK_big (by simp only [mem_Icc] at h h'; omega) (by omega)]; simp
  · have hr' := (mem_Icc.1 h).2
    have c := rc (c_sq i hi r (by omega))
    push_cast at c
    refine le_of_sq ?_ (by exact_mod_cast at1_nn _ _)
    rw [mul_pow, Real.sq_sqrt (mul_nonneg (aRK_nonneg _ _ _) (bq0 _ _)), chq_eq' hr']
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (aRK_tab hr' (show 2 * i + 4 ≤ 52 by omega))
      (bq0 (2 * i + 4) r)) (sq_nonneg (chq r : ℝ))
    linarith

theorem zero_col {K : ℕ} (hK : K ∈ evens 4 52) : NormLt (fun _ => zeroCol K) 2 (zN K) := by
  obtain ⟨h1, j, hj⟩ := mem_filter.1 hK
  obtain ⟨i, hi, rfl⟩ : ∃ i < 25, K = 2 * i + 4 := ⟨j - 2, by have := mem_Icc.1 h1; omega, by have := mem_Icc.1 h1; omega⟩
  have hb : BetaLe V (2 * i + 4) fun r => (Tab.bq (2 * i + 4) r : ℝ) := by
    have := betaLe (U := V) V_flat (i + 2) (by omega)
    rwa [show 2 * (i + 2) = 2 * i + 4 by ring] at this
  obtain ⟨z1, z2⟩ := zeroL2 lines V rho (2 * i + 4) _ dm (R1.dbarP R1.pPRO) V_flat rho_pos.ne' (by omega) hb
    (line_le (by omega))
  have c := rcl (c_zN i hi)
  refine normLt_of even_two two_ne_zero (lt_of_le_of_lt ?_ c)
  rw [← Real.sqrt_sq (nrm_nonneg _ _), nrm2_sq]
  unfold zeroCol
  split_ifs with h
  · simp only [← zero_sub_row (K := 2 * i + 4) (by omega) h]
    exact (z2 (dbar_avg (by omega) h)).trans (col_sum hi 2)
  · simp only [← zero_deg (K := 2 * i + 4) (by omega)]
    exact z1.trans (col_sum hi 1)

lemma ent_nn (row : List (ℕ × ℕ)) (i : ℕ) : 0 ≤ ent row i := by unfold ent; positivity

lemma term_le {τ : ℝ} (h0 : 0 < τ) {n : ℕ} (hn : 1 ≤ n) :
    (((evn n : ℝ) - 1) * (70711 / 100000) * τ) ^ n / n ! ≤ (2 * τ) ^ n := by
  have h1 : (evn n : ℝ) ≤ n + 1 := by exact_mod_cast (by unfold evn; omega : evn n ≤ n + 1)
  have h2 : (1 : ℝ) ≤ evn n := by exact_mod_cast (by unfold evn; omega : 1 ≤ evn n)
  have h3 : (n : ℝ) ^ n / n ! ≤ Real.exp 1 ^ n := by
    rw [← Real.exp_nat_mul, mul_one]; exact Real.pow_div_factorial_le_exp _ (Nat.cast_nonneg n) n
  have h4 := Real.exp_one_lt_d9
  calc _ ≤ ((n : ℝ) * (70711 / 100000 * τ)) ^ n / n ! := by
        rw [mul_assoc]
        exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg (by linarith) (by positivity))
          (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) n) (by positivity)
    _ = (n : ℝ) ^ n / n ! * (70711 / 100000 * τ) ^ n := by rw [mul_pow]; ring
    _ ≤ Real.exp 1 ^ n * (70711 / 100000 * τ) ^ n := by gcongr
    _ ≤ _ := by rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by nlinarith) n

lemma lam_ok {p J : ℕ} (hp : 1 ≤ p) {row : List (ℕ × ℕ)} (h : LamQ p J row) :
    LamOK (Fintype.card (Fin H)) J p (ent row 3) := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := h
  have t0 : (0 : ℝ) < ent row 0 := by exact_mod_cast h0
  have t1 := rcl h1; have x1 := rc h2; have e5 := rc h5
  have he := (exp_tay4 (x := 675840 * ent row 1 / (32 * p)) (by have := ent_nn row 1; positivity) h3).trans (rc h4)
  unfold xq at x1
  push_cast at t1 x1 e5 he
  rw [card_H]
  refine lamOK_of (τ := ent row 0) (x := ent row 1) (E := (ent row 2 : ℝ) ^ (32 * p)) (by exact_mod_cast ent_nn row 3) t0
    (le_trans ?_ x1) ?_ (by exact_mod_cast e5)
  · set τ : ℝ := (ent row 0 : ℝ)
    set f : ℕ → ℝ := fun n => if n < 2 then 0 else (((evn n : ℝ) - 1) * (70711 / 100000) * τ) ^ n / n ! with hf
    have f0 : ∀ n, 0 ≤ f n := fun n => by
      simp only [hf]; split_ifs
      · exact le_rfl
      · have : (1 : ℝ) ≤ evn n := by exact_mod_cast (by unfold evn; omega : 1 ≤ evn n)
        have : (0 : ℝ) ≤ evn n - 1 := by linarith
        positivity
    calc ∑ n ∈ range (p * J + 1), f n ≤ ∑ n ∈ range (12 + (p * J + 1)), f n :=
          sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (by omega)) fun n _ _ => f0 n
      _ = ∑ n ∈ range 12, f n + ∑ n ∈ range (p * J + 1), f (12 + n) := sum_range_add _ _ _
      _ ≤ _ := by
          refine add_le_add (le_of_eq (sum_congr rfl fun n _ => by simp only [hf, evn]; split_ifs <;> push_cast <;> rfl)) ?_
          calc _ ≤ ∑ n ∈ range (p * J + 1), (2 * τ) ^ 12 * (2 * τ) ^ n := sum_le_sum fun n _ => by
                simp only [hf]; rw [if_neg (by omega), ← pow_add]; exact term_le t0 (by omega)
            _ ≤ (2 * τ) ^ 12 * (1 - 2 * τ)⁻¹ := by
                rw [← mul_sum]
                exact mul_le_mul_of_nonneg_left ((hasSum_geometric_of_lt_one (by positivity) t1).summable.sum_le_tsum _
                  (fun n _ => by positivity) |>.trans_eq (tsum_geometric_of_lt_one (by positivity) t1)) (by positivity)
            _ = _ := (div_eq_mul_inv _ _).symm
  · have hp' : (0 : ℝ) < p := by exact_mod_cast hp
    rw [show ((675840 : ℕ) : ℝ) * ent row 1 = ((32 * p : ℕ) : ℝ) * (675840 * ent row 1 / (32 * p)) by
      push_cast; field_simp, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le he _

noncomputable def e1 (k : ℕ) : ℝ := √(eq1 k)

lemma eq1_nn (k : ℕ) : 0 ≤ eq1 k := by unfold eq1; split_ifs; exacts [ent_nn _ _, le_rfl]
lemma bq1_nn (r n : ℕ) : 0 ≤ bq1 r n := by unfold bq1; split_ifs; exacts [ent_nn _ _, le_rfl]
lemma e1_sq (k : ℕ) : e1 k ^ 2 = eq1 k := Real.sq_sqrt (by exact_mod_cast eq1_nn k)
lemma e1_low : ∀ k < 4, e1 k = 0 := fun k hk => by rw [e1, (c_e k (by omega)).2 hk]; simp

lemma e1_le (a : Fin H) (k : ℕ) (h1 : 1 ≤ k) (hk : k ≤ 52) : |lc lines rho a ∅ k| / √(k ! : ℝ) ≤ e1 k ^ 2 := by
  have c := rc (c_e k (by omega)).1
  push_cast at c
  rw [e1_sq]
  refine le_of_sq (le_trans ?_ c) (by exact_mod_cast eq1_nn k)
  rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg _), ← dm_sq hk]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) ((line_le le_rfl).le a k h1 hk) 2) (Nat.cast_nonneg _)

lemma e1_tab : ∀ r ≤ 13, ∀ n ≤ 52, aRK e1 r n ≤ (bq1 r n : ℝ) :=
  aRK_le (A := fun r n => (bq1 r n : ℝ)) (fun n hn => by
      have := rc (c_b.1 n (by omega)); split_ifs at this ⊢ <;> simpa using this)
    fun r hr n hn => by
      have := rc (c_b.2 r hr n (by omega)); push_cast at this; simpa only [e1_sq] using this

lemma rows_le {p J r0 : ℕ} (hp : Even p) (h0 : p ≠ 0) (hJ : J ≤ 26) {Lam : ℝ} (hL : LamOK (Fintype.card (Fin H)) J p Lam) :
    nrm (γ (Fin H)) p (fun y => ∑ r ∈ Icc r0 (2 * J), row r (2 * J) y) ≤
      Lam * ((∑ r ∈ Icc r0 13, chq r * bq1 r (2 * J) : ℚ) : ℝ) := by
  have h := zero_l1 lines V_flat rho (r0 := r0) hp h0 hL (e1_low 0 (by norm_num)) fun a k h1 hk => e1_le a k h1 (by omega)
  rw [funext (Gen.GP_rows lines V rho r0 (2 * J))] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ hL.1)
  push_cast
  refine sum_le_supp (fun r h h' => ?_) (fun r h => ?_) fun r _ h => ?_
  · rw [aRK_zero e1_low (by simp only [mem_Icc] at h h'; omega), mul_zero]
  · rw [← chq_eq' (mem_Icc.1 h).2]; exact mul_nonneg (Nat.cast_nonneg _) (by exact_mod_cast bq1_nn _ _)
  · rw [← chq_eq' (mem_Icc.1 h).2]
    exact mul_le_mul_of_nonneg_left (e1_tab r (mem_Icc.1 h).2 _ (by omega)) (Nat.cast_nonneg _)

lemma mem_deg {K : ℕ} (hK : 1 ≤ K) (r : NNReal) : MemLp (fun y => row 1 K y + rows2 K y) r (γ (Fin H)) := by
  rw [← funext (zero_deg hK)]; exact (wickS0 (Fin H)).memLp _ r

lemma deg_le' {p J : ℕ} (hp : Even p) (h0 : p ≠ 0) (h2 : 2 ≤ J) (hJ : J ≤ 26) {Lam : ℝ}
    (hL : LamOK (Fintype.card (Fin H)) J p Lam) :
    nrm (γ (Fin H)) p (fun y => row 1 (2 * J) y + rows2 (2 * J) y) ≤ Lam * (wq J : ℝ) := by
  unfold wq
  split_ifs with h
  · have m2 : MemLp (rows2 (2 * J)) (p : NNReal) (γ (Fin H)) := by
      rw [← funext (zero_sub_row (K := 2 * J) (by omega) (by omega))]; exact (wickS0 (Fin H)).memLp _ _
    have m1 : MemLp (row 1 (2 * J)) (p : NNReal) (γ (Fin H)) := by
      have := (mem_deg (K := 2 * J) (by omega) p).sub m2
      rwa [show ((fun y => row 1 (2 * J) y + rows2 (2 * J) y) - rows2 (2 * J)) = row 1 (2 * J) from
        funext fun y => add_sub_cancel_right _ _] at this
    have t := L4P.nrm_sum_le (γ (Fin H)) p (by omega) (univ : Finset Bool)
      (fun b => if b then row 1 (2 * J) else rows2 (2 * J)) fun b _ => by cases b <;> simpa
    simp only [Fintype.sum_bool, if_true, Bool.false_eq_true, if_false] at t
    have r1 := row_l1 V_flat (show 1 ≤ J by omega) hp h0 hL (R1.dbarP R1.pPRO)
    rw [← funext (row_one (K := 2 * J) (by omega) (by omega)), card_H] at r1
    have c := rc (c_d1 J (by omega) h2)
    push_cast at c
    have d1 : |R1.dbarP R1.pPRO (2 * J)| / √((2 * J)! : ℝ) ≤ dq1 J := by
      refine le_of_sq (le_trans (le_of_eq ?_) c) (by exact_mod_cast at1_nn _ _)
      rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg _), sq_abs, R1.dbarP_sq _ (by norm_num [R1.pPRO]) _ (by omega)]
    have r2 := rows_le (r0 := 2) hp h0 hJ hL
    have r3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left d1 (show (0 : ℝ) ≤ (675840 : ℕ) by positivity)) hL.1
    rw [Rat.cast_add, Rat.cast_mul, mul_add]
    exact t.trans (add_le_add (r1.trans (r3.trans_eq (by norm_num))) r2)
  · refine le_trans (le_of_eq ?_) (rows_le (r0 := 1) hp h0 hJ hL)
    congr 1
    funext y
    rw [← sum_Ioc_add_eq_sum_Icc (show 1 ≤ 2 * J by omega), add_comm]
    rfl

lemma base_lt {p : ℕ} (hp : Even p) (h0 : p ≠ 0) {T : List (List (ℕ × ℕ))} {N : ℚ}
    (hT : ∀ i < 25, LamQ p (i + 2) (T.getD i [])) (hN : ∑ i ∈ range 25, ent (T.getD i []) 3 * wq (i + 2) < N) :
    NormLt (fun _ => base52) p N := by
  refine normLt_of hp h0 (lt_of_le_of_lt ?_ (rcl hN))
  have e : base52 = fun y => ∑ i ∈ range 25, (row 1 (2 * (i + 2)) y + rows2 (2 * (i + 2)) y) := by
    funext y
    rw [base52, show evens 4 52 = (range 25).image fun i => 2 * (i + 2) by decide,
      sum_image fun a _ b _ h => by simpa using h]
  rw [e]
  push_cast
  exact (L4P.nrm_sum_le _ p (by omega) _ _ fun i _ => mem_deg (by omega) p).trans (sum_le_sum fun i hi =>
    deg_le' hp h0 (by omega) (by have := mem_range.1 hi; omega) (lam_ok (by omega) (hT i (mem_range.1 hi))))

theorem base_30 : NormLt (fun _ => base52) 30 (632686 / 2 ^ 41) := base_lt (by decide) (by decide) c_lam30
  (c_n30.trans_eq (by norm_num [Tab.dy, n30]))

theorem base_48 : NormLt (fun _ => base52) 48 (799271 / 2 ^ 40) := base_lt (by decide) (by decide) c_lam48
  (c_n48.trans_eq (by norm_num [Tab.dy, n48]))

end MoulinTracked.Proof.Lines35.Zero
