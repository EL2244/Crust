import Common.Tools.Entropy
import Common.Tools.Norm
import PackedResponses.Statement.Listings
import PackedResponses.Proof.Bayes
/-! # The new steps of Theorem 2 -/
set_option linter.unusedSectionVars false
noncomputable section
namespace PackedResponses.Proof
open Classical Finset Function Common
open scoped ENNReal

theorem freshShift : FreshShift := by
  intro Choice β _ read hc hr
  let p := unif (Fin (8 + 1))
  let ρ : Fin (8 + 1) → Fq := fun a => ((-4 + a.val : ℤ) : Fq)
  have hp := interval_residue (-4) (w := 8) (by norm_num) (by norm_num)
  calc _ ≤ mean (unif Mat) fun A => 2 ^ 48 * (Entropy.eps + Entropy.eps⁻¹ * Entropy.clash p ρ A) := by
        refine mean_mono _ fun A _ => iSup₂_le fun w x => ?_
        rw [← mean_ind, boxInt, mean_map', unif_pi]
        refine le_trans (mean_ind_mono _ fun v _ hv => hv.imp fun k e => ⟨mem_univ k, e⟩) ((mean_ind_exists_le univ _
          fun k (v : Fin (5 * 256) → Fin (8 + 1)) => read A k (w + A.app fun i => ρ (v i)) = x).trans ?_)
        refine (sum_le_card_nsmul _ _ _ fun k _ => Entropy.le_of_sq (Entropy.sq_le_pair _ _
          (fun v v' : Fin (5 * 256) → Fin (8 + 1) => Entropy.Short (A.app ((fun i => ρ (v i)) - fun i => ρ (v' i)))) fun v v' h h' i => ?_)
          Entropy.eps_ne_zero Entropy.eps_ne_top).trans ?_
        · have := size_le_iff_abs.1 (hr A k _ _ (h.trans h'.symm)) i
          rw [add_sub_add_left_eq_sub, ← app_sub] at this
          exact ⟨_, this.trans (by norm_num), (ZMod.coe_valMinAbs _).symm⟩
        · rw [nsmul_eq_mul]; exact mul_le_mul_left (by exact_mod_cast hc) _
    _ ≤ 2 ^ 48 * 2⁻¹ ^ 1000 := by
        rw [mean_mul, mean_add, mean_const, mean_mul]
        exact mul_le_mul_right ((add_le_add le_rfl (mul_le_mul_right (Entropy.mean_clash p ρ hp) _)).trans Entropy.numbers) _
    _ < 1 / 2 ^ 830 := by
        rw [show 1000 = 48 + (830 + 122) from rfl, pow_add, ← mul_assoc, ← mul_pow, ENNReal.mul_inv_cancel (by simp) (by simp),
          one_pow, one_mul, pow_add, one_div, ENNReal.inv_pow]
        conv_rhs => rw [← mul_one (2⁻¹ ^ 830)]
        exact ENNReal.mul_lt_mul_right (by simp) (by simp) (pow_lt_one₀ zero_le (by simp) (by norm_num))

theorem prod_getD (l : List ℝ≥0∞) (h : ∀ x ∈ l, 1 ≤ x) (s : Finset ℕ) : ∏ k ∈ s, l.getD k 1 ≤ l.prod := by
  have one k : 1 ≤ l.getD k 1 := by
    rw [List.getD_eq_getElem?_getD]
    cases e : l[k]? with
    | none => rfl
    | some x => exact h x (List.mem_of_getElem? e)
  calc _ ≤ ∏ k ∈ s ∪ range l.length, l.getD k 1 := prod_le_prod_of_subset_of_one_le' subset_union_left fun k _ _ => one k
    _ = ∏ k ∈ range l.length, l.getD k 1 := (prod_subset subset_union_right fun k _ hk =>
        List.getD_eq_default _ _ (by simpa using hk)).symm
    _ = l.prod := by
        rw [← Fin.prod_univ_eq_prod_range (fun k => l.getD k 1), ← Fin.prod_univ_getElem]
        exact prod_congr rfl fun k _ => List.getD_eq_getElem _ _ k.2
theorem stakes : Stakes := by
  intro I V ν stake r h1 hr r1 A n hA
  suffices ∀ log : List ℝ≥0∞, (∀ x ∈ log, 1 ≤ x) → mean (lawWith (fun i log => (fun v => (v, log ++ [stake i v])) <$> ν i) A log)
      (fun x => ∏ k ∈ x.1, x.2.getD k 1) ≤ log.prod * r ^ n by simpa using this [] (by simp)
  induction A generalizing n with
  | ret s => exact fun log h => (mean_pure ..).trans_le ((prod_getD log h s).trans (le_mul_of_one_le_right' (one_le_pow₀ r1)))
  | draw p k ih => exact fun log h => (mean_bind ..).trans_le (mean_le _ fun b _ => ih b n (hA b) log h)
  | ask i k ih =>
    intro log h
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hA.1
    rw [lawWith, mean_bind, mean_map']
    refine (mean_mono _ fun v _ => ih v n (hA.2 v) _ fun x hx => ?_).trans ?_
    · rcases List.mem_append.1 hx with hx | hx
      exacts [h x hx, List.mem_singleton.1 hx ▸ h1 i v]
    · simp only [List.prod_append, List.prod_singleton, mul_right_comm _ (stake i _), mean_mul]
      rw [Bool.toNat_true, pow_succ, ← mul_assoc]
      exact mul_le_mul_right (hr i) _

theorem index_law {J : ℕ} {r : ℝ≥0∞} (h : J * r ≤ 1) : index J r 0 = 1 - J * r ∧ ∀ ℓ : Fin J, index J r ℓ.succ = r := by
  simp only [← mean_ind_eq, index, mean_bind, mean_biased, min_eq_left h]
  rcases J.eq_zero_or_pos with rfl | J0
  · simp [ind]
  simp only [J0, and_true, dif_pos, Bool.false_eq_true, false_and, dif_neg, not_false_eq_true, mean_map', mean_pure']
  refine ⟨by simp [ind], fun ℓ => ?_⟩
  rw [ind_neg (Fin.succ_ne_zero ℓ).symm, mul_zero, add_zero]
  simp only [Fin.succ_inj, mean_ind_eq, unif_apply, Fintype.card_fin]
  rw [mul_right_comm, ENNReal.mul_inv_cancel (by simpa using J0.ne') (by simp), one_mul]
theorem mean_index {J : ℕ} {r : ℝ≥0∞} (h : J * r ≤ 1) (ℓ : Fin J) (a b : ℝ≥0∞) :
    mean (index J r) (fun e => if e = ℓ.succ then a else b) = r * a + (1 - r) * b := by
  have e : (fun e : Fin (J + 1) => if e = ℓ.succ then a else b) = fun e => a * ind (e = ℓ.succ) + b * ind (¬ e = ℓ.succ) := by
    funext e; by_cases c : e = ℓ.succ <;> simp [ind, c]
  have one := mean_ind_add_not (index J r) (· = ℓ.succ)
  rw [mean_ind_eq, (index_law h).2] at one
  have rt : r ≠ ⊤ := fun t => by simp [t] at one
  rw [e, mean_add, mean_mul, mean_mul, mean_ind_eq, (index_law h).2, ENNReal.eq_sub_of_add_eq rt ((add_comm _ _).trans one),
    mul_comm a, mul_comm b]
theorem coins_claim : Coins := by
  intro J h p p1 cap
  have all : coins h p (fun _ => true) = p ^ h := by simp [coins, each_apply, biased, min_eq_left p1]
  have rest : (coins h p).toOuterMeasure {b | ∃ i, b i = false} = 1 - p ^ h := by
    have := event_compl (coins h p) {fun _ => true}
    rw [PMF.toOuterMeasure_apply_singleton, all] at this
    rw [← ENNReal.eq_sub_of_add_eq (ENNReal.pow_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top p1)) ((add_comm _ _).trans this)]
    congr 1; ext b; simp [funext_iff]
  have split (ℓ : Fin J) (φ ψ : (Fin h → Bool) → ℝ≥0∞) : mean (index J (p ^ h)) (fun e => mean (coinsAt h p ℓ.succ e)
      (if e = ℓ.succ then φ else ψ)) = p ^ h * φ (fun _ => true) + mean (coins h p) fun b => ind (∃ i, b i = false) * ψ b := by
    rw [← mul_given, rest, ← mean_index cap ℓ]
    refine congrArg _ (funext fun e => ?_)
    unfold coinsAt
    split_ifs <;> simp
  refine ⟨index_law cap, fun β past => ext_mean fun φ => ?_, fun ℓ i => ?_⟩
  · simp only [mean_bind, mean_map']
    rw [mean_comm]
    refine congrArg _ (funext fun x => ?_)
    have := split x.2 (fun b => φ (x, b)) fun b => φ (x, b)
    simp only [ite_self] at this
    rw [this, ← all, ← mean_ind_eq, ← mean_mul_const, ← mean_add]
    refine congrArg _ (funext fun b => ?_)
    by_cases c : b = fun _ => true
    · simp [c, ind]
    · rw [ind_neg c, ind_pos (by simpa [funext_iff] using c), zero_mul, zero_add, one_mul]
  · intro joint
    have one (e₀ : Fin (J + 1)) : joint.toOuterMeasure {x | x.1 = e₀} = index J (p ^ h) e₀ := by
      rw [← mean_ind, ← mean_ind_eq]; simp only [joint, mean_bind, mean_map', mean_const]
    rw [one, one, (index_law cap).1, (index_law cap).2]
    refine ⟨?_, rfl⟩
    have := split ℓ (fun _ => 0) fun b => ind (b = fun j => decide (j ≠ i))
    rw [← mean_ind]
    simp only [joint, mean_bind, mean_map']
    rw [mean_congr _ (g' := fun e => mean (coinsAt h p ℓ.succ e) (if e = ℓ.succ then fun _ => 0 else
      fun b => ind (b = fun j => decide (j ≠ i)))) fun e _ => by by_cases c : e = ℓ.succ <;> simp [c, ind], this, mul_zero, zero_add,
      mean_congr _ (g' := fun b => ind (b = fun j => decide (j ≠ i))) fun b _ => by
        by_cases c : b = fun j => decide (j ≠ i)
        · rw [ind_pos ⟨i, by simp [c]⟩, one_mul]
        · rw [ind_neg c, mul_zero], mean_ind_eq, coins, each_apply, ← mul_prod_erase _ _ (mem_univ i),
      prod_congr rfl (g := fun _ => p) fun j hj => by simp [biased, (mem_erase.1 hj).1, min_eq_left p1], prod_const,
      card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' i.pos
    simp [biased, min_eq_left p1, pow_succ]; ring

section
variable {S V : Type} [Fintype S] [Nonempty S] [Fintype V] [Nonempty V] (pick : Tuple S V → Option (Fin 8))
/-- The picked value. -/
def picked (t : Tuple S V) : Option V := (pick t).map t.2.2
theorem mean_trial (v : V) (φ : Tuple S V → ℝ≥0∞) : mean (trial v) (fun x => ind (pick x.2 = some x.1) * φ x.2) =
    (Fintype.card V / 8) * mean (unif (Tuple S V)) fun t => ind (picked pick t = some v) * φ t := by
  have one (i : Fin 8) (g : (Fin 8 → V) → ℝ≥0∞) : mean (unif (Fin 8 → V)) (fun c => g (update c i v)) =
      Fintype.card V * mean (unif (Fin 8 → V)) fun c => ind (c i = v) * g c := by
    rw [unif_pi, mean_each_update _ i fun c => ind (c i = v) * g c]
    simp only [update_self]
    rw [mean_congr (unif V) (g' := fun a => mean (each 8 fun _ => unif V) (fun c => g (update c i v)) * ind (a = v)) fun a _ => by
      by_cases c : a = v <;> simp [c, ind], mean_mul, mean_ind_eq, unif_apply, mul_left_comm,
      ENNReal.mul_inv_cancel (by simp) (by simp), mul_one]
  have two (i : Fin 8) : mean (unif (Tuple S V)) (fun t => ind (pick (t.1, t.2.1, update t.2.2 i v) = some i) *
      φ (t.1, t.2.1, update t.2.2 i v)) = Fintype.card V *
      mean (unif (Tuple S V)) fun t => ind (t.2.2 i = v) * (ind (pick t = some i) * φ t) := by
    simp only [mean_unif_prod (α := S), mean_unif_prod (α := Fin 256), ← mean_mul]
    refine congrArg _ (funext fun s => congrArg _ (funext fun b => ?_))
    rw [one i fun c => ind (pick (s, b, c) = some i) * φ (s, b, c), ← mean_mul]
  rw [trial, mean_map', mean_unif_prod (α := Fin 8), mean_unif (α := Fin 8), sum_congr rfl fun i _ => two i, ← mul_sum, ← mean_sum,
    Fintype.card_fin, ENNReal.mul_div_right_comm]
  refine congrArg _ (congrArg _ (funext fun t => ?_))
  unfold picked
  cases pick t <;> simp [ind]
theorem rate_eq (v : V) : (trial v).toOuterMeasure {x | pick x.2 = some x.1} =
    (Fintype.card V / 8) * (unif (Tuple S V)).toOuterMeasure {t | picked pick t = some v} := by
  simpa only [mul_one, mean_ind] using mean_trial pick v fun _ => 1
theorem card_ne : (Fintype.card V / 8 : ℝ≥0∞) ≠ 0 ∧ (Fintype.card V / 8 : ℝ≥0∞) ≠ ⊤ :=
  ⟨by simp, ENNReal.div_ne_top (by simp) (by simp)⟩
theorem late_eq {v : V} (h : (unif (Tuple S V)).toOuterMeasure {t | picked pick t = some v} ≠ 0) :
    late pick v = given (unif _) fun t => picked pick t = some v := ext_mean fun φ => by
  refine (ENNReal.mul_right_inj (mul_ne_zero (card_ne (V := V)).1 h) (ENNReal.mul_ne_top card_ne.2 (event_ne_top _ _))).1 ?_
  rw [mul_assoc _ _ (mean (given _ _) _), mul_given, ← mean_trial, ← rate_eq, late, mean_map', mul_given]
end
theorem lateTrial : LateTrial := by
  refine ⟨?_, fun S V _ _ _ _ pick => ?_⟩
  · have a : (1 - 1 / 2 ^ 11 : ℝ) ^ 2 ^ 19 ≤ Real.exp (-(1 / 2 ^ 11)) ^ 2 ^ 19 :=
      pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (-(1 / 2 ^ 11))]) _
    rw [← Real.exp_nat_mul] at a
    refine a.trans_lt ?_
    rw [show (1 / 2 ^ 369 : ℝ) = Real.exp (-((369 : ℕ) * Real.log 2)) by
      rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log two_pos, one_div]]
    exact Real.exp_lt_exp.2 (by have := Real.log_two_lt_d9; push_cast; linarith)
  intro rate
  refine ⟨ext_mean fun φ => ?_, ?_, fun filter h v hv => ?_⟩
  · conv_rhs => rw [← bind_given_key (unif _) (picked pick), mean_bind, mean_map]
    have none : mean (unif (Tuple S V)) (fun t => ind (picked pick t = none) * φ t) = mean (unif (Tuple S V)) fun t =>
        ind (picked pick t = none) * mean (given (unif _) fun x => picked pick x = none) φ := by
      rw [← mul_given, ← mul_given, mean_const]
    have split (g : Tuple S V → ℝ≥0∞) : mean (unif (Tuple S V)) g = mean (unif _) (fun t => ind (picked pick t = .none) * g t) +
        mean (unif _) fun t => ind (¬ picked pick t = .none) * g t := by
      rw [← mean_add]; congr 1; funext t; rw [← add_mul, ind_add_ind_not, one_mul]
    rw [mean_bind, split, split fun t => mean (given _ _) φ]
    congr 1
    · refine Eq.trans (congrArg _ (funext fun t => ?_)) (none.trans (congrArg _ (funext fun t => ?_)))
      · cases e : pick t <;> simp [picked, e, ind]
      · by_cases c : picked pick t = .none
        exacts [by rw [c], by rw [ind_neg c, zero_mul, zero_mul]]
    · refine congrArg _ (funext fun t => ?_)
      cases e : pick t with
      | none => simp [picked, e, ind]
      | some i =>
        have : picked pick t = some (t.2.2 i) := by simp [picked, e]
        rw [this, Option.elim_some, late_eq pick (event_ne_zero_iff.2 ⟨t, this, PMF.mem_support_uniformOfFintype t⟩)]
  · calc _ = ∑ v, (rate v)⁻¹ * (unif (Tuple S V)).toOuterMeasure {t | picked pick t = some v} := by
          simp only [← mean_ind, ← mean_mul]
          rw [← mean_sum]
          refine congrArg _ (funext fun t => ?_)
          cases e : pick t <;> simp [picked, e, ind]
      _ ≤ ∑ _v : V, (Fintype.card V / 8 : ℝ≥0∞)⁻¹ := sum_le_sum fun v _ => by
          rw [show rate v = _ from rate_eq pick v, ENNReal.mul_inv (.inl card_ne.1) (.inl card_ne.2), mul_assoc]
          exact mul_le_of_le_one_right' (ENNReal.inv_mul_le_one _)
      _ = 8 := by
          rw [sum_const, card_univ, nsmul_eq_mul, ENNReal.inv_div (.inl (by simp)) (.inl (by simp)),
            ENNReal.mul_div_cancel (by simp) (by simp)]
  · show _ ≤ (trial v).toOuterMeasure _
    rw [← mean_ind, trial, mean_map']
    refine le_trans ?_ (mean_mono _ (g := fun x => ind (x.1 = 0) * ind (x.2.2.1 = 0)) fun x _ => ?_)
    · simp only [mean_unif_prod (α := Fin 8), mean_unif_prod (α := S), mean_unif_prod (α := Fin 256), mean_const, mean_mul,
        mean_mul_const, mean_ind_eq, unif_apply, Fintype.card_fin]
      rw [← ENNReal.mul_inv (.inl (by simp)) (.inl (by simp)), one_div]
      norm_num
    · obtain ⟨i, s, b, c⟩ := x
      by_cases a : i = 0 ∧ b = 0
      · obtain ⟨rfl, rfl⟩ := a
        rw [ind_pos (h s _ 0 (by simpa using hv) (by simp))]
        exact mul_le_one' (ind_le_one _) (ind_le_one _)
      · rcases not_and_or.1 a with a | a <;> simp [ind_neg a]

theorem beyondCap : BeyondCap := by
  intro Ω μ J E r hJ hr
  have J1 : (0 : ℝ) < J - 1 := by have : (2 : ℝ) ≤ J := by exact_mod_cast hJ
                                  linarith
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (one_le_two.trans hJ)
  have key : ∑ ℓ, μ.toOuterMeasure (E ℓ) ≤ 1 + n * μ.toOuterMeasure {ω | ∃ ℓ ℓ', ℓ ≠ ℓ' ∧ ω ∈ E ℓ ∧ ω ∈ E ℓ'} := by
    simp only [← mean_ind_set]
    rw [← mean_sum, ← mean_mul, add_comm (1 : ℝ≥0∞), ← mean_add_const]
    refine mean_mono _ fun ω _ => ?_
    by_cases c : ω ∈ {ω | ∃ ℓ ℓ', ℓ ≠ ℓ' ∧ ω ∈ E ℓ ∧ ω ∈ E ℓ'}
    · rw [ind_pos c, mul_one]
      exact (sum_le_card_nsmul _ _ 1 fun _ _ => ind_le_one _).trans (by simp)
    · refine le_trans ?_ le_add_self
      by_cases e : ∃ ℓ, ω ∈ E ℓ
      · obtain ⟨ℓ, h⟩ := e
        rw [sum_eq_single ℓ (fun ℓ' _ ne => ind_neg fun h' => c ⟨ℓ', ℓ, ne, h', h⟩) (by simp)]
        exact ind_le_one _
      · rw [sum_eq_zero fun ℓ _ => ind_neg fun h => e ⟨ℓ, h⟩]; exact zero_le
  have t := ENNReal.mul_ne_top (ENNReal.natCast_ne_top n) (event_ne_top μ {ω | ∃ ℓ ℓ', ℓ ≠ ℓ' ∧ ω ∈ E ℓ ∧ ω ∈ E ℓ'})
  have := toReal_le_add ENNReal.one_ne_top t key
  rw [ENNReal.toReal_sum fun _ _ => event_ne_top _ _, ENNReal.toReal_mul] at this
  have s := sum_le_sum fun ℓ (_ : ℓ ∈ univ) => hr ℓ
  rw [div_le_iff₀ J1]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ENNReal.toReal_one, ENNReal.toReal_natCast] at s this
  push_cast at *
  linarith
end PackedResponses.Proof
