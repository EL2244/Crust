import LowerBounds.Aggregate.Salt.Statement
import LowerBounds.Aggregate.Proof.Tools
/-! # Proof of the salt bound -/
noncomputable section
namespace LowerBounds.Aggregate.Salt
open Classical Function Finset LowerBounds.Oracle

theorem programmed_off {X Y : Type} (G : X → Y) {l : List (X × Y)} {x : X} (h : ∀ p ∈ l, p.1 ≠ x) :
    programmed G l x = G x := by
  rw [programmed, List.find?_eq_none.2 fun p hp => by simpa using h p hp]; rfl

theorem hit_holds : Hit := by
  intro X Y A _ _ n M q δ ε ζ s β h u
  refine (h.simulates u).trans (add_le_add ((Pr_mono fun z hz => ?_).trans (h.unforged u)) le_rfl)
  rw [run_eq (H := programmed z.2.1 (M.simulated u z).2) _ fun x hx =>
    programmed_off _ fun p hp e => hz.2 x hx (e ▸ h.own u z p hp)]
  exact hz.1

variable {X Y A : Type} [Fintype X] [Fintype Y] {n : ℕ} (M : Merge X Y A n)

omit [Fintype X] [Fintype Y] in
/-- A fixed list of at most `q` points meets the points of all nodes of `U` with probability at most `(q s)^|U|`. -/
theorem Pr_all {q : ℕ} {s : ℝ} (s0 : 0 ≤ s) (ω : M.Ω) (G : X → Y) (hs : M.Salted s ω G) (l : List X)
    (hl : l.length ≤ q) (U : Finset (Fin n)) :
    (Pr fun r : Fin n → M.R => ∀ u ∈ U, ∃ x ∈ l, x ∈ M.points (M.obj u ω G r) G) ≤ (q * s) ^ #U := by
  induction U using Finset.induction_on_max with
  | empty => simpa using Pr_le_one _
  | insert v U hv ih =>
    have one : ∀ r, (Pr fun ρ => ∃ x ∈ l, x ∈ M.points (M.obj v ω G (update r v ρ)) G) ≤ q * s := fun r => by
      refine (Pr_mono (F := fun ρ => ∃ y ∈ l.toFinset, y ∈ M.points (M.obj v ω G (update r v ρ)) G)
        fun ρ ⟨y, h1, h2⟩ => ⟨y, List.mem_toFinset.2 h1, h2⟩).trans ((Pr_exists _ _).trans
        ((sum_le_card_nsmul _ _ s fun y _ => hs v r y).trans ?_))
      rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (List.toFinset_card_le _).trans hl) s0
    have qs : 0 ≤ (q : ℝ) * s := by positivity
    rw [card_insert_of_notMem fun e => lt_irrefl _ (hv v e), pow_succ, (Lens.at v).Pr_set]
    refine le_trans (Ex_mono (h := fun r =>
      (if ∀ u ∈ U, ∃ x ∈ l, x ∈ M.points (M.obj u ω G r) G then 1 else 0) * (q * s)) fun r => ?_) ?_
    · simp only [Lens.at, forall_mem_insert]
      split_ifs with hU
      · exact (Pr_mono fun ρ e => e.1).trans ((one r).trans_eq (one_mul _).symm)
      · refine (Pr_mono (F := fun _ => False) fun ρ e => hU fun u hu => ?_).trans (by rw [Pr_false, zero_mul])
        simpa only [M.order u v (hv u hu)] using e.2 u hu
    · rw [Ex_mul_const]
      refine mul_le_mul_of_nonneg_right (le_trans (le_of_eq ?_) ih) qs
      rw [Pr_eq_Ex]; congr!

theorem size_holds : Size := by
  intro X Y A _ _ _ _ n M q k δ ε ζ s β h s0 hk
  let Miss : Fin n → M.Coins → Prop := fun u z =>
    M.Misses z.1 z.2.1 (M.root z.1 z.2.1 z.2.2.1) (M.obj u z.1 z.2.1 z.2.2.1)
  let cnt : M.Coins → ℝ := fun z => ∑ u, if Miss u z then 1 else 0
  have many : (Pr fun z => (k + 1 : ℝ) ≤ cnt z) ≤ n * (ε + ζ) / (k + 1) := by
    refine (Pr_markov (fun z => sum_nonneg fun _ _ => by split_ifs <;> norm_num) (by positivity)).trans
      (div_le_div_of_nonneg_right ?_ (by positivity))
    rw [Ex_sum]
    refine (sum_le_sum fun u _ => (Pr_eq_Ex (Miss u)).symm.trans_le (hit_holds M q δ ε ζ s β h u)).trans (by simp [mul_add])
  let l : Lens M.Coins (Fin n → M.R) := ⟨fun z => z.2.2.1, fun z r => (z.1, z.2.1, r, z.2.2.2), by simp, by simp, by simp⟩
  have found : (Pr fun z : M.Coins => M.Salted s z.1 z.2.1 ∧ ∃ a, ∃ U ∈ powersetCard (n - k) (univ : Finset (Fin n)), ∀ u ∈ U,
      ∃ x ∈ asked z.2.1 (M.ver z.1 a), x ∈ M.points (M.obj u z.1 z.2.1 z.2.2.1) z.2.1) ≤
      Fintype.card A * (n.choose k * (q * s) ^ (n - k)) := l.Pr_le fun z => by
    by_cases hg : M.Salted s z.1 z.2.1
    swap
    · exact (Pr_mono (F := fun _ => False) fun r e => hg e.1).trans (by rw [Pr_false]; positivity)
    refine (Pr_mono fun r ⟨_, a, e⟩ => ⟨a, mem_univ a, e⟩).trans ((Pr_exists univ _).trans ?_)
    rw [← nsmul_eq_mul, ← card_univ]
    refine sum_le_card_nsmul _ _ _ fun a _ => (Pr_exists _ _).trans ?_
    refine (sum_le_card_nsmul _ _ ((q * s) ^ (n - k)) fun U hU => ?_).trans (le_of_eq ?_)
    · rw [← (mem_powersetCard.1 hU).2]; exact Pr_all M s0 z.1 z.2.1 hg _ (h.calls _ _ _) U
    · rw [card_powersetCard, card_univ, Fintype.card_fin, Nat.choose_symm hk, nsmul_eq_mul]
  have key := (Pr_mono (E := fun z : M.Coins => (M.ver z.1 (M.root z.1 z.2.1 z.2.2.1)).run z.2.1 = true) fun z hz => ?_).trans
    ((Pr_or _ _).trans (add_le_add many ((Pr_or _ _).trans (add_le_add h.salted found))))
  · linarith [h.complete]
  refine or_iff_not_imp_left.2 fun hc => or_iff_not_imp_left.2 fun hg => ⟨not_not.1 hg, M.root z.1 z.2.1 z.2.2.1, ?_⟩
  have c1 : #{u | Miss u z} ≤ k := by
    have : cnt z = #{u | Miss u z} := sum_boole _ _
    rw [this, not_le] at hc
    exact Nat.lt_succ_iff.1 (by exact_mod_cast hc)
  have c2 : n - k ≤ #{u | ¬ Miss u z} := by
    have := card_filter_add_card_filter_not (s := univ) fun u => Miss u z
    rw [card_univ, Fintype.card_fin] at this; omega
  obtain ⟨U, hU, hc⟩ := exists_subset_card_eq c2
  refine ⟨U, mem_powersetCard.2 ⟨subset_univ _, hc⟩, fun u hu => ?_⟩
  by_contra e
  exact (mem_filter.1 (hU hu)).2 ⟨hz, fun x hx hp => e ⟨x, hx, hp⟩⟩

/-- One term of the binomial theorem for `(1/128 + 127/128)^n`. -/
theorem choose_le (n k : ℕ) (hk : k ≤ n) : (n.choose k : ℝ) ≤ 128 ^ k * (128 / 127) ^ (n - k) := by
  have h := add_pow (1 / 128 : ℝ) (127 / 128) n
  have h1 := single_le_sum (f := fun m => (1 / 128 : ℝ) ^ m * (127 / 128) ^ (n - m) * n.choose m)
    (fun m _ => by positivity) (mem_range.2 (Nat.lt_succ_of_le hk))
  rw [← h, show (1 / 128 + 127 / 128 : ℝ) = 1 by norm_num, one_pow] at h1
  have e : (128 : ℝ) ^ k * (128 / 127) ^ (n - k) * ((1 / 128) ^ k * (127 / 128) ^ (n - k)) = 1 := by
    rw [mul_mul_mul_comm, ← mul_pow, ← mul_pow]; norm_num
  calc (n.choose k : ℝ) = 128 ^ k * (128 / 127) ^ (n - k) * ((1 / 128) ^ k * (127 / 128) ^ (n - k) * n.choose k) := by
        rw [← mul_assoc, e, one_mul]
    _ ≤ _ := mul_le_of_le_one_right (by positivity) h1

theorem to_bits {p b : ℝ} {c : ℕ} (hp : 0 < p) (h : p ≤ c * 2 ^ (-b)) : b - Real.logb 2 (1 / p) ≤ Real.logb 2 c := by
  have t : (0 : ℝ) < 2 ^ (-b) := by positivity
  have hc : (0 : ℝ) < c := (mul_pos_iff_of_pos_right t).1 (hp.trans_le h)
  have := Real.logb_le_logb_of_le (b := 2) (by norm_num) hp h
  rw [Real.logb_mul hc.ne' t.ne', Real.logb_rpow (by norm_num) (by norm_num)] at this
  rw [one_div, Real.logb_inv]; linarith

theorem bits_holds : Bits := by
  intro X Y A _ _ _ _ n M δ ε ζ β
  have pw : ∀ lam c : ℕ, (((2 ^ c : ℕ) : ℝ) * (1 / 2 ^ lam)) = 2 ^ (-((lam : ℝ) - c)) := fun lam c => by
    rw [neg_sub, Real.rpow_sub (by norm_num), Real.rpow_natCast, Real.rpow_natCast]; push_cast; ring
  have qs : (((2 ^ 30 : ℕ) : ℝ) * (1 / 2 ^ 256)) = 2 ^ (-226 : ℝ) := (pw 256 30).trans (by norm_num)
  refine ⟨fun lam c h hp => to_bits hp ?_, fun h h0 hp => to_bits hp ?_⟩
  · have := size_holds M _ 0 δ ε ζ _ β h (by positivity) (Nat.zero_le n)
    rw [pw, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), neg_mul] at this
    simpa only [Nat.cast_zero, zero_add, div_one, Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero] using this
  · have hk : n / 128 ≤ n := Nat.div_le_self _ _
    have s := size_holds M _ (n / 128) δ ε ζ _ β h (by positivity) hk
    have k1 : (n : ℝ) ≤ 128 * ((n / 128 : ℕ) + 1) := by
      have : n ≤ 128 * (n / 128 + 1) := by omega
      exact_mod_cast this
    have k2 : 128 * ((n / 128 : ℕ) : ℝ) ≤ n := by
      have : 128 * (n / 128) ≤ n := by omega
      exact_mod_cast this
    have a : n * (ε + ζ) / ((n / 128 : ℕ) + 1) ≤ 128 * (ε + ζ) := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    refine le_trans (by linarith) (s.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)))
    have r : (128 / 127 : ℝ) ≤ 2 ^ (0.0114 : ℝ) := by
      rw [Real.le_rpow_iff_log_le (by norm_num) (by norm_num)]
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 128 / 127 by norm_num)
      have := Real.log_two_gt_d9
      norm_num at *; linarith
    refine (mul_le_mul_of_nonneg_right ((choose_le n _ hk).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by norm_num) r _) (by positivity))) (by positivity)).trans ?_
    rw [qs, show (128 : ℝ) = 2 ^ (7 : ℝ) by norm_num, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num),
      ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    rw [Nat.cast_sub hk]
    linarith
end LowerBounds.Aggregate.Salt
