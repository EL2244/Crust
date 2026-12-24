import Common.Coins.Statement
import Common.Tools.Mean
import Common.Tools.Product
/-! # Few bad coins: the proof, by an exponential moment and a union bound -/
noncomputable section
namespace Common.Coins
open Classical Finset
open scoped ENNReal
variable {A C V Y : Type} [Fintype A] [Fintype C] [Fintype V] [Nonempty C] [Nonempty V]

theorem mean_prod {κ : Type} [Fintype κ] [DecidableEq κ] (F : κ → V → ℝ≥0∞) :
    mean (unif (κ → V)) (fun g => ∏ k, F k (g k)) = ∏ k, mean (unif V) (F k) := by
  unfold mean
  rw [← Subgaussian.tsum_pi (B := fun _ : κ => V) fun k v => unif V v * F k v]
  refine tsum_congr fun g => ?_
  rw [prod_mul_distrib]
  congr 1
  simp [ENNReal.inv_pow]

theorem share_le_one (bad : Y → V → Prop) (y : Y) : share bad y ≤ 1 :=
  mean_le_one _ fun _ => by split_ifs <;> simp

theorem moment (bad : Y → V → Prop) (y : Y) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    mean (unif V) (fun v => ENNReal.ofReal (Real.exp (if bad y v then t else 0))) ≤
      .ofReal (Real.exp ((share bad y).toReal * t + t ^ 2)) := by
  have hb : share bad y ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (share_le_one bad y)
  have hb1 : (share bad y).toReal ≤ 1 := by
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top (share_le_one bad y)
  have he : Real.exp t - 1 ≤ t + t ^ 2 := by
    have := Real.abs_exp_sub_one_sub_id_le (x := t) (by rwa [abs_of_nonneg h0])
    linarith [le_abs_self (Real.exp t - 1 - t)]
  have he0 : 0 ≤ Real.exp t - 1 := by linarith [Real.add_one_le_exp t]
  have e : (fun v => ENNReal.ofReal (Real.exp (if bad y v then t else 0))) =
      fun v => ENNReal.ofReal (Real.exp t - 1) * (if bad y v then 1 else 0) + 1 := by
    funext v
    split_ifs
    · rw [mul_one, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add he0 zero_le_one]; simp
    · simp
  rw [e, mean_add_const, mean_mul]
  show ENNReal.ofReal _ * share bad y + 1 ≤ _
  rw [← ENNReal.ofReal_toReal hb, ← ENNReal.ofReal_mul he0, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_add (mul_nonneg he0 ENNReal.toReal_nonneg) zero_le_one, ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
  refine ENNReal.ofReal_le_ofReal (le_trans ?_ (Real.add_one_le_exp _))
  have hn : 0 ≤ (share bad y).toReal := ENNReal.toReal_nonneg
  nlinarith [mul_le_mul_of_nonneg_right he hn, sq_nonneg t]

theorem tail (bad : Y → V → Prop) (x : A × Y) {δ : ℝ} (h0 : 0 ≤ δ) (h2 : δ ≤ 2) :
    mean (unif (A × C → V)) (fun g => ind (share bad x.2 + .ofReal δ < part bad g x)) ≤
      .ofReal (Real.exp (-(Fintype.card C * δ ^ 2 / 4))) := by
  set β := (share bad x.2).toReal with hβ
  set M : ℝ := (Fintype.card C : ℝ) with hM
  have hMpos : 0 < M := by rw [hM]; exact_mod_cast Fintype.card_pos
  have hb : share bad x.2 ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (share_le_one bad x.2)
  let F : A × C → V → ℝ≥0∞ := fun k v => .ofReal (Real.exp (if k.1 = x.1 then (if bad x.2 v then δ / 2 else 0) else 0))
  have key : ∀ g : A × C → V, share bad x.2 + .ofReal δ < part bad g x →
      ENNReal.ofReal (Real.exp (δ / 2 * (M * (β + δ)))) ≤ ∏ k, F k (g k) := by
    intro g hg
    rw [← ENNReal.ofReal_prod_of_nonneg fun _ _ => (Real.exp_pos _).le, ← Real.exp_sum]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    have hs : ∑ k : A × C, (if k.1 = x.1 then (if bad x.2 (g k) then δ / 2 else 0) else 0) =
        δ / 2 * ∑ c : C, (if bad x.2 (g (x.1, c)) then (1 : ℝ) else 0) := by
      rw [Fintype.sum_prod_type, sum_eq_single x.1 (fun a _ ha => by simp [ha]) (by simp), mul_sum]
      exact sum_congr rfl fun c _ => by split_ifs <;> simp_all
    rw [hs]
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    have hp : part bad g x = .ofReal ((∑ c : C, (if bad x.2 (g (x.1, c)) then (1 : ℝ) else 0)) / M) := by
      unfold part
      rw [mean_unif, ENNReal.ofReal_div_of_pos hMpos, hM, ENNReal.ofReal_natCast,
        ENNReal.ofReal_sum_of_nonneg fun _ _ => by split_ifs <;> simp]
      congr 1
      exact sum_congr rfl fun c _ => by split_ifs <;> simp
    rw [hp, ← ENNReal.ofReal_toReal hb, ← ENNReal.ofReal_add ENNReal.toReal_nonneg h0] at hg
    have := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (add_nonneg ENNReal.toReal_nonneg h0)).1 hg
    rw [lt_div_iff₀ hMpos] at this
    linarith
  have hm : mean (unif (A × C → V)) (fun g => ∏ k, F k (g k)) ≤ .ofReal (Real.exp (M * (β * (δ / 2) + (δ / 2) ^ 2))) := by
    rw [mean_prod]
    calc ∏ k, mean (unif V) (F k)
        ≤ ∏ k : A × C, ENNReal.ofReal (Real.exp (if k.1 = x.1 then β * (δ / 2) + (δ / 2) ^ 2 else 0)) := by
          refine prod_le_prod' fun k _ => ?_
          by_cases hk : k.1 = x.1
          · simp only [F, if_pos hk]; exact moment bad x.2 (by linarith) (by linarith)
          · simp only [F, if_neg hk]; exact mean_le _ fun _ _ => le_rfl
      _ = _ := by
          rw [← ENNReal.ofReal_prod_of_nonneg fun _ _ => (Real.exp_pos _).le, ← Real.exp_sum, Fintype.sum_prod_type,
            sum_eq_single x.1 (fun a _ ha => by simp [ha]) (by simp)]
          simp [hM, mul_add]
  have hc : (0 : ℝ) < Real.exp (δ / 2 * (M * (β + δ))) := Real.exp_pos _
  have := (mul_le_mul_right (mean_ind_mono _ fun g _ => key g) _).trans ((markov _ _ _).trans hm)
  rw [mul_comm, ← ENNReal.le_div_iff_mul_le (.inl (by simpa using hc)) (.inl ENNReal.ofReal_ne_top),
    ← ENNReal.ofReal_div_of_pos hc, ← Real.exp_sub] at this
  refine this.trans (le_of_eq ?_)
  congr 2; ring

theorem claim_holds : Claim := by
  intro A C V Y _ _ _ _ _ _ bad choose δ h0 h2
  have h : luck bad choose ≤ mean (unif (A × C → V)) fun g => (mean (choose g) (fun x => share bad x.2) + .ofReal δ) +
      ind (∃ x ∈ (univ : Finset (A × Y)), share bad x.2 + .ofReal δ < part bad g x) := by
    refine mean_mono _ fun g _ => ?_
    by_cases hg : ∃ x ∈ (univ : Finset (A × Y)), share bad x.2 + .ofReal δ < part bad g x
    · rw [ind_pos hg]
      exact le_add_left (mean_le_one _ fun _ => mean_le_one _ fun _ => by split_ifs <;> simp)
    · rw [ind_neg hg, add_zero, ← mean_add_const]
      exact mean_mono _ fun x _ => not_lt.1 fun hx => hg ⟨x, mem_univ _, hx⟩
  refine h.trans ?_
  rw [mean_add, mean_add_const]
  refine add_le_add le_rfl ((mean_ind_exists_le _ _ _).trans ((sum_le_sum fun x _ => tail bad x h0 h2).trans ?_))
  simp [mul_assoc]

theorem moment2 (bad : Y → V → Prop) (y : Y) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    mean (unif V) (fun v => ENNReal.ofReal (Real.exp (if bad y v then t else 0))) ≤
      .ofReal (Real.exp ((share bad y).toReal * (t + t ^ 2))) := by
  have hb : share bad y ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (share_le_one bad y)
  have he : Real.exp t - 1 ≤ t + t ^ 2 := by
    have := Real.abs_exp_sub_one_sub_id_le (x := t) (by rwa [abs_of_nonneg h0])
    linarith [le_abs_self (Real.exp t - 1 - t)]
  have he0 : 0 ≤ Real.exp t - 1 := by linarith [Real.add_one_le_exp t]
  have e : (fun v => ENNReal.ofReal (Real.exp (if bad y v then t else 0))) =
      fun v => ENNReal.ofReal (Real.exp t - 1) * (if bad y v then 1 else 0) + 1 := by
    funext v
    split_ifs
    · rw [mul_one, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add he0 zero_le_one]; simp
    · simp
  rw [e, mean_add_const, mean_mul]
  show ENNReal.ofReal _ * share bad y + 1 ≤ _
  rw [← ENNReal.ofReal_toReal hb, ← ENNReal.ofReal_mul he0, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_add (mul_nonneg he0 ENNReal.toReal_nonneg) zero_le_one, ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
  refine ENNReal.ofReal_le_ofReal (le_trans ?_ (Real.add_one_le_exp _))
  have hn : 0 ≤ (share bad y).toReal := ENNReal.toReal_nonneg
  nlinarith [mul_le_mul_of_nonneg_right he hn]
theorem tail2 (bad : Y → V → Prop) (x : A × Y) {δ t : ℝ} (h0 : 0 ≤ δ) (t0 : 0 ≤ t) (t1 : t ≤ 1) :
    mean (unif (A × C → V)) (fun g => ind (.ofReal (1 + t) * share bad x.2 + .ofReal δ < part bad g x)) ≤
      .ofReal (Real.exp (-(t * Fintype.card C * δ))) := by
  set β := (share bad x.2).toReal with hβ
  set M : ℝ := (Fintype.card C : ℝ) with hM
  have hMpos : 0 < M := by rw [hM]; exact_mod_cast Fintype.card_pos
  have hb : share bad x.2 ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (share_le_one bad x.2)
  have hβ0 : 0 ≤ β := ENNReal.toReal_nonneg
  let F : A × C → V → ℝ≥0∞ := fun k v => .ofReal (Real.exp (if k.1 = x.1 then (if bad x.2 v then t else 0) else 0))
  have key : ∀ g : A × C → V, .ofReal (1 + t) * share bad x.2 + .ofReal δ < part bad g x →
      ENNReal.ofReal (Real.exp (t * (M * ((1 + t) * β + δ)))) ≤ ∏ k, F k (g k) := by
    intro g hg
    rw [← ENNReal.ofReal_prod_of_nonneg fun _ _ => (Real.exp_pos _).le, ← Real.exp_sum]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    have hs : ∑ k : A × C, (if k.1 = x.1 then (if bad x.2 (g k) then t else 0) else 0) =
        t * ∑ c : C, (if bad x.2 (g (x.1, c)) then (1 : ℝ) else 0) := by
      rw [Fintype.sum_prod_type, sum_eq_single x.1 (fun a _ ha => by simp [ha]) (by simp), mul_sum]
      exact sum_congr rfl fun c _ => by split_ifs <;> simp_all
    rw [hs]
    refine mul_le_mul_of_nonneg_left ?_ t0
    have hp : part bad g x = .ofReal ((∑ c : C, (if bad x.2 (g (x.1, c)) then (1 : ℝ) else 0)) / M) := by
      unfold part
      rw [mean_unif, ENNReal.ofReal_div_of_pos hMpos, hM, ENNReal.ofReal_natCast,
        ENNReal.ofReal_sum_of_nonneg fun _ _ => by split_ifs <;> simp]
      congr 1
      exact sum_congr rfl fun c _ => by split_ifs <;> simp
    have h1t : 0 ≤ 1 + t := by linarith
    rw [hp, ← ENNReal.ofReal_toReal hb, ← ENNReal.ofReal_mul h1t,
      ← ENNReal.ofReal_add (mul_nonneg h1t ENNReal.toReal_nonneg) h0] at hg
    have := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (add_nonneg (mul_nonneg h1t ENNReal.toReal_nonneg) h0)).1 hg
    rw [lt_div_iff₀ hMpos] at this
    linarith
  have hm : mean (unif (A × C → V)) (fun g => ∏ k, F k (g k)) ≤ .ofReal (Real.exp (M * (β * (t + t ^ 2)))) := by
    rw [mean_prod]
    calc ∏ k, mean (unif V) (F k)
        ≤ ∏ k : A × C, ENNReal.ofReal (Real.exp (if k.1 = x.1 then β * (t + t ^ 2) else 0)) := by
          refine prod_le_prod' fun k _ => ?_
          by_cases hk : k.1 = x.1
          · simp only [F, if_pos hk]; exact moment2 bad x.2 t0 t1
          · simp only [F, if_neg hk]; exact mean_le _ fun _ _ => le_rfl
      _ = _ := by
          rw [← ENNReal.ofReal_prod_of_nonneg fun _ _ => (Real.exp_pos _).le, ← Real.exp_sum, Fintype.sum_prod_type,
            sum_eq_single x.1 (fun a _ ha => by simp [ha]) (by simp)]
          simp [hM, mul_add]
  have hc : (0 : ℝ) < Real.exp (t * (M * ((1 + t) * β + δ))) := Real.exp_pos _
  have := (mul_le_mul_right (mean_ind_mono _ fun g _ => key g) _).trans ((markov _ _ _).trans hm)
  rw [mul_comm, ← ENNReal.le_div_iff_mul_le (.inl (by simpa using hc)) (.inl ENNReal.ofReal_ne_top),
    ← ENNReal.ofReal_div_of_pos hc, ← Real.exp_sub] at this
  refine this.trans (le_of_eq ?_)
  congr 2; ring
theorem claim2 [Fintype Y] (bad : Y → V → Prop) (choose : (A × C → V) → PMF (A × Y)) {δ t : ℝ} (h0 : 0 ≤ δ) (t0 : 0 ≤ t) (t1 : t ≤ 1) :
    luck bad choose ≤ .ofReal (1 + t) * fair bad choose + .ofReal δ +
      Fintype.card A * Fintype.card Y * .ofReal (Real.exp (-(t * Fintype.card C * δ))) := by
  have h : luck bad choose ≤ mean (unif (A × C → V)) fun g => (.ofReal (1 + t) * mean (choose g) (fun x => share bad x.2) + .ofReal δ) +
      ind (∃ x ∈ (univ : Finset (A × Y)), .ofReal (1 + t) * share bad x.2 + .ofReal δ < part bad g x) := by
    refine mean_mono _ fun g _ => ?_
    by_cases hg : ∃ x ∈ (univ : Finset (A × Y)), .ofReal (1 + t) * share bad x.2 + .ofReal δ < part bad g x
    · rw [ind_pos hg]
      exact le_add_left (mean_le_one _ fun _ => mean_le_one _ fun _ => by split_ifs <;> simp)
    · rw [ind_neg hg, add_zero, ← mean_mul, ← mean_add_const]
      exact mean_mono _ fun x _ => not_lt.1 fun hx => hg ⟨x, mem_univ _, hx⟩
  refine h.trans ?_
  rw [mean_add, mean_add_const, mean_mul]
  refine add_le_add le_rfl ((mean_ind_exists_le _ _ _).trans ((sum_le_sum fun x _ => tail2 bad x h0 t0 t1).trans ?_))
  simp [mul_assoc]
theorem small' {a y c : ℝ} (hy0 : 0 ≤ y) (ha : a ≤ 2 ^ (520 : ℝ)) (hy : y ≤ 2 ^ (2 ^ 47 : ℝ))
    (hc : 2 ^ 48 ≤ c) : a * y * Real.exp (-c) ≤ 1 / 2 ^ 231 := by
  have he : Real.exp (-c) ≤ (2 : ℝ) ^ (-(2 ^ 48) : ℝ) := by
    rw [Real.rpow_def_of_pos two_pos]
    refine Real.exp_le_exp.2 ?_
    have h2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    have h3 : Real.log 2 * 2 ^ 48 ≤ 1 * 2 ^ 48 := mul_le_mul_of_nonneg_right h2 (by positivity)
    linarith
  have p : ∀ x : ℝ, (0 : ℝ) ≤ 2 ^ x := fun x => Real.rpow_nonneg two_pos.le x
  calc _ ≤ (2 : ℝ) ^ (520 : ℝ) * 2 ^ (2 ^ 47 : ℝ) * 2 ^ (-(2 ^ 48) : ℝ) :=
        mul_le_mul (mul_le_mul ha hy hy0 (p _)) he (Real.exp_pos _).le (mul_nonneg (p _) (p _))
    _ = 2 ^ (520 + 2 ^ 47 + -(2 ^ 48) : ℝ) := by rw [Real.rpow_add two_pos, Real.rpow_add two_pos]
    _ ≤ 2 ^ (-((231 : ℕ) : ℝ)) := Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
    _ = _ := by rw [Real.rpow_neg two_pos.le, Real.rpow_natCast, one_div]

set_option exponentiation.threshold 600 in
theorem use230 (A C V Y : Type) [Fintype A] [Fintype C] [Fintype V] [Fintype Y] [Nonempty C] [Nonempty V]
  (bad : Y → V → Prop) (choose : (A × C → V) → PMF (A × Y))
  (hA : Fintype.card A ≤ 2 ^ 520) (hY : (Fintype.card Y : ℝ) ≤ 2 ^ (2 ^ 47 : ℝ)) (hC : 2 ^ 512 ≤ Fintype.card C) :
  luck bad choose ≤ fair bad choose + .ofReal (1 / 2 ^ 230) := by
  refine (claim_holds A C V Y bad choose (1 / 2 ^ 231) (by norm_num) (by norm_num)).trans ?_
  rw [add_assoc]
  refine add_le_add le_rfl ?_
  have hA' : (Fintype.card A : ℝ) ≤ 2 ^ (520 : ℝ) := by
    rw [show (520 : ℝ) = (520 : ℕ) by norm_num, Real.rpow_natCast]; exact_mod_cast hA
  have hC' : (2 : ℝ) ^ 512 ≤ Fintype.card C := by exact_mod_cast hC
  have h1 : (2 : ℝ) ^ 48 ≤ Fintype.card C * (1 / 2 ^ 231 : ℝ) ^ 2 / 4 :=
    le_trans (by norm_num) (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hC' (sq_nonneg _)) (by norm_num))
  have hall := small' (Nat.cast_nonneg _) hA' hY h1
  have n1 : (0 : ℝ) ≤ Fintype.card A := Nat.cast_nonneg _
  have n2 : (0 : ℝ) ≤ Fintype.card Y := Nat.cast_nonneg _
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul n1, ← ENNReal.ofReal_mul (mul_nonneg n1 n2),
    ← ENNReal.ofReal_add (by norm_num) (mul_nonneg (mul_nonneg n1 n2) (Real.exp_pos _).le)]
  exact ENNReal.ofReal_le_ofReal ((add_le_add le_rfl hall).trans (by norm_num))
theorem row_wins (C V : Type) [Fintype C] [Fintype V] [Nonempty C] [Nonempty V] :
    luck (A := Unit) (fun (y : C → V) (v : V) => v ∈ Set.range y) (fun g => pure ((), fun c => g ((), c))) = 1 ∧
    fair (A := Unit) (fun (y : C → V) (v : V) => v ∈ Set.range y) (fun g => pure ((), fun c => g ((), c))) ≤
      (Fintype.card C : ℝ≥0∞) / Fintype.card V := by
  constructor
  · refine le_antisymm (mean_le_one _ fun _ => mean_le_one _ fun _ => mean_le_one _ fun _ => by split_ifs <;> simp)
      (le_mean _ fun g _ => le_mean _ fun x hx => le_mean _ fun c _ => ?_)
    obtain rfl := (PMF.mem_support_pure_iff _ _).1 hx
    simp
  · refine mean_le _ fun _ _ => mean_le _ fun x _ => ?_
    unfold share
    rw [mean_unif]
    refine ENNReal.div_le_div_right ?_ _
    calc _ ≤ ∑ a : V, ∑ c : C, (if x.2 c = a then (1 : ℝ≥0∞) else 0) := by
          refine Finset.sum_le_sum fun a _ => ?_
          split_ifs with h
          · obtain ⟨c, hc⟩ := h
            exact le_trans (by simp [hc]) (Finset.single_le_sum (f := fun c => if x.2 c = a then (1 : ℝ≥0∞) else 0)
              (fun _ _ => by positivity) (Finset.mem_univ c))
          · positivity
      _ = _ := by rw [Finset.sum_comm]; simp

theorem tables_hold : Tables := by
  intro A C V Y _ _ _ _ _ _ bad δ h0 h2
  rw [← mean_ind]
  refine (mean_ind_mono (E' := fun g => ∃ x ∈ (univ : Finset (A × Y)), share bad x.2 + .ofReal δ < part bad g x) _
    fun g _ ⟨x, hx⟩ => ⟨x, mem_univ _, hx⟩).trans ((mean_ind_exists_le _ _ _).trans ((sum_le_sum fun x _ => tail bad x h0 h2).trans ?_))
  simp [mul_assoc]

theorem seen_wins : SeenWins := by
  intro C V _ _ _ _
  constructor
  · refine le_antisymm (mean_le_one _ fun _ => mean_le_one _ fun _ => mean_le_one _ fun _ => by split_ifs <;> simp)
      (le_mean _ fun g _ => le_mean _ fun c _ => le_mean _ fun y hy => ?_)
    obtain rfl := (PMF.mem_support_pure_iff _ _).1 hy
    simp
  · intro y
    unfold share mean
    rw [tsum_eq_single y]
    · simp
    · intro b hb; simp [hb]
end Common.Coins
