import LowerBounds.LocalRounds.Proof.Hull
/-! # Schedules that meet the points, and schedules outside the model that go under them -/
noncomputable section
namespace LowerBounds.LocalRounds.Witness
open Common Finset
open scoped Classical ENNReal NNReal
variable {O : Type}

theorem total_le (X : Prices O) (S : Schedule O) (c Φ : ℕ → State O → ℝ≥0∞)
    (h : ∀ r s, c r s + X.next S r s (Φ (r + 1)) ≤ Φ r s) :
    ∑' r, mean (X.state S r) (fun s => s.elim 0 (c r)) ≤ Φ 0 ⟨[], []⟩ := by
  have step : ∀ N, ∑ r ∈ range N, mean (X.state S r) (fun s => s.elim 0 (c r)) +
      mean (X.state S N) (fun s => s.elim 0 (Φ N)) ≤ Φ 0 ⟨[], []⟩ := by
    intro N
    induction N with
    | zero => simp [Prices.state]
    | succ N ih =>
      refine le_trans ?_ ih
      rw [sum_range_succ, add_assoc, Prices.mean_state_succ, ← Prices.mean_elim_add]
      gcongr
      exact mean_mono _ fun s _ => by cases s; exacts [le_rfl, h _ _]
  exact ENNReal.tsum_le_of_sum_range_le fun N => le_self_add.trans (step N)

/-- Reveal `n` attempts, answer `n'` of them in the next round, and call a hit once it shows. -/
def block (X : Prices O) (n n' : ℕ) : Schedule O := fun r s =>
  if h : ∃ (k : ℕ) (o : O), s.old[k]? = some o ∧ X.hit o then ⟨0, ∅, {h.choose}⟩
  else if Even r then ⟨n, ∅, ∅⟩ else ⟨0, (range n').image (s.old.length + ·), ∅⟩

theorem hit_iff (X : Prices O) (l : List O) : (∃ (k : ℕ) (o : O), l[k]? = some o ∧ X.hit o) ↔ ∃ o ∈ l, X.hit o := by
  simp only [List.mem_iff_getElem?]; tauto

theorem block_le (X : Prices O) (hX : X.Fit) {n n' : ℕ} (hn : 1 ≤ n) (l : n' ≤ n) (a μ J : ℝ≥0)
    (hJ : (J : ℝ) = a * (X.point n n').2 + μ * (X.point n n').1) :
    ∑' r, mean (X.state (block X n n') r) (fun s => s.elim 0 fun s => a * X.spent s (block X n n' r s) + μ) ≤ J := by
  set S := block X n n'
  set K : ℝ≥0 := μ + a * X.call
  set Φ₀ : State O → ℝ≥0∞ := fun s => if s.new = [] then (if ∃ o ∈ s.old, X.hit o then K else J) else ⊤
  refine (total_le X S _ (fun r s => if Even r then Φ₀ s else a * X.spent s (S r s) + μ + X.next S r s Φ₀) fun r s => ?_).trans
    (by simp [Φ₀])
  by_cases hr : Even r
  swap
  · simp only [hr, Nat.even_add_one, not_false_eq_true, if_true, if_false]; rfl
  have hr' : ¬ Even (r + 1) := by simp [Nat.even_add_one, hr]
  simp only [hr, hr', if_true, if_false]
  obtain ⟨L, new⟩ := s
  by_cases hnew : new = []
  swap
  · simp [Φ₀, hnew]
  subst hnew
  by_cases h : ∃ (k : ℕ) (o : O), L[k]? = some o ∧ X.hit o
  · have e : S r ⟨L, []⟩ = ⟨0, ∅, {h.choose}⟩ := dif_pos h
    rw [Prices.next, e, if_pos (.inr ⟨_, mem_singleton_self _, h.choose_spec⟩)]
    simp [Φ₀, (hit_iff X L).1 h, Prices.spent, K, add_comm]
  have e : S r ⟨L, []⟩ = ⟨n, ∅, ∅⟩ := (dif_neg h).trans (if_pos hr)
  have h' : ¬ ∃ o ∈ L, X.hit o := fun f => h ((hit_iff X L).2 f)
  set E : Finset (Fin n) := univ.filter fun i => i < n'
  have hE : #E = n' := by simp [E, Fin.card_filter_val_lt, l]
  have img : (range n').image (L.length + ·) = E.image fun i : Fin n => L.length + i := by
    ext k; simp only [mem_image, mem_range, E, mem_filter, mem_univ, true_and]
    exact ⟨fun ⟨i, hi, e⟩ => ⟨⟨i, by omega⟩, hi, e⟩, fun ⟨i, hi, e⟩ => ⟨i, hi, e⟩⟩
  have look : ∀ (v : Fin n → O) (i : Fin n), (L ++ List.ofFn v)[L.length + i]? = some (v i) := fun v i => by
    rw [List.getElem?_append_right (by omega)]; simp
  have inner : ∀ v : Fin n → O, a * X.spent ⟨L, List.ofFn v⟩ (S (r + 1) ⟨L, List.ofFn v⟩) + μ +
      X.next S (r + 1) ⟨L, List.ofFn v⟩ Φ₀ ≤ μ + a * ∑ i ∈ E, (X.eager (v i) : ℝ≥0∞) +
      mean (each 0 fun _ => X.draw) fun v' => ind (∀ i ∈ E, ¬ X.hit (v i)) *
        if (∃ i, X.hit (v i)) ∨ ∃ i, X.hit (v' i) then K else J := by
    intro v
    have e' : S (r + 1) ⟨L, List.ofFn v⟩ = ⟨0, E.image fun i : Fin n => L.length + i, ∅⟩ := by
      rw [← img]; exact (dif_neg h).trans (if_neg hr')
    refine add_le_add (le_of_eq ?_) ?_
    · rw [e', add_comm, Prices.spent, sum_image fun i _ j _ h => Fin.ext (by simpa using h)]
      simp
    · rw [Prices.next, e']
      split_ifs with hs
      · exact zero_le
      refine mean_mono _ fun v' _ => le_of_eq ?_
      rw [ind_pos fun i hi hh => hs (.inl ⟨_, mem_image_of_mem _ hi, _, look v i, hh⟩), one_mul]
      have : (∃ o ∈ L ++ List.ofFn v, X.hit o) ↔ ∃ i, X.hit (v i) := by
        simp only [List.mem_append, List.mem_ofFn, or_and_right, exists_or, h', false_or]
        exact ⟨fun ⟨_, ⟨i, e⟩, hh⟩ => ⟨i, e ▸ hh⟩, fun ⟨i, hh⟩ => ⟨_, ⟨i, rfl⟩, hh⟩⟩
      simp only [Φ₀, this, List.ofFn_zero, if_true, IsEmpty.exists_iff, or_false]
      split_ifs <;> rfl
  have hs : ¬ X.Signs ⟨L, []⟩ ⟨n, ∅, ∅⟩ := by simp [Prices.Signs]
  rw [Prices.next, e, if_neg hs]
  simp only [List.append_nil]
  refine (add_le_add_right (mean_mono _ fun v _ => inner v) _).trans ?_
  rw [mean_add, mean_add, mean_const, mean_mul, mean_sum, X.block_mean, sum_congr rfl fun i _ => X.mean_one i fun o => X.eager o,
    sum_const, nsmul_eq_mul, ← Prices.meanEager, ← ENNReal.ofReal_toReal hX.2.2, hE]
  have hle := X.h_mono l
  have hh := X.h_pos hX.1 hn
  have h0 : 0 ≤ 1 - X.p := sub_nonneg.2 X.p_le_one
  have hp : 0 ≤ (K : ℝ) * ((1 - X.p) ^ n' - (1 - X.p) ^ (n + 0)) :=
    mul_nonneg K.coe_nonneg (by simp only [Prices.h] at hle; rw [add_zero]; linarith)
  simp only [Φ₀, h', if_true, if_false, Prices.spent, sum_empty, card_empty, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_natCast]
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  have e2 : (J : ℝ) * X.h n = a * (X.attempt * n + X.meanEager.toReal * n' + X.call * (X.h n - X.h n')) +
      μ * (2 + X.h n - X.h n') := by rw [hJ, Prices.point]; field_simp
  simp only [Prices.h] at e2
  simp only [K]; push_cast; linear_combination -e2

/-- Witness: each point is met, so the hull cannot be raised. -/
theorem met (X : Prices O) (hX : X.Fit) {n n' : ℕ} (hn : 1 ≤ n) (l : n' ≤ n) : ∃ S : Schedule O, Blind S ∧
    X.rounds (pure ()) (fun _ => S) ≤ .ofReal (X.point n n').1 ∧ X.cost (pure ()) (fun _ => S) ≤ .ofReal (X.point n n').2 := by
  have hle := X.h_mono l
  have hh := X.h_pos hX.1 hn
  obtain ⟨R, eR⟩ := CanLift.prf (β := ℝ≥0) (X.point n n').1 (div_nonneg (by linarith) hh.le)
  obtain ⟨C, eC⟩ := CanLift.prf (β := ℝ≥0) (X.point n n').2
    (div_nonneg (add_nonneg (by positivity) (mul_nonneg X.call.coe_nonneg (by linarith))) hh.le)
  refine ⟨block X n n', fun r s s' e => by simp only [block, e], ?_, ?_⟩
  · simpa [Prices.rounds, ← eR] using block_le X hX hn l 0 1 R (by simp [eR])
  · simpa [Prices.cost, ← eC] using block_le X hX hn l 1 0 C (by simp [eC])

/-- Witness: prices near those at 17 signers fit. An attempt costs 2,465 bytes and hits with chance 0.009. A call costs 4,480
bytes, and so does an eager answer if the own flag is set, which has chance 0.773. -/
theorem fits : ∃ X : Prices (Fin 1000), X.Fit ∧ X.p = 0.009 ∧ X.attempt = 2465 ∧ X.call = 4480 ∧
    X.meanEager = 4480 * (773 / 1000) := by
  have cnt : ∀ k ≤ 1000, mean (unif (Fin 1000)) (fun v => ind ((v : ℕ) < k)) = k / 1000 := fun k hk => by
    rw [mean_unif, Fintype.card_fin, Fin.sum_univ_eq_sum_range (fun v => ind (v < k)),
      ← sum_subset (s₁ := range k) (by simpa) fun v _ hv => ind_neg (by simpa using hv),
      sum_congr rfl fun v hv => ind_pos (mem_range.1 hv)]
    simp
  let X : Prices (Fin 1000) := ⟨unif _, fun o => (o : ℕ) < 9, fun o => if (o : ℕ) < 773 then 4480 else 0, 2465, 4480⟩
  have hp : X.p = 0.009 := by rw [Prices.p, chance_eq, cnt 9 (by norm_num), ENNReal.toReal_div]; norm_num
  have hm : X.meanEager = 4480 * (773 / 1000) := by
    have := cnt 773 (by norm_num)
    rw [Nat.cast_ofNat] at this
    rw [← this, ← mean_mul]
    exact mean_congr _ fun o _ => by simp only [X, ind]; split_ifs <;> simp
  refine ⟨X, ⟨by rw [hp]; norm_num, fun o ho => ?_, by rw [hm]; finiteness⟩, hp, rfl, rfl, hm⟩
  simp only [X] at ho ⊢; rw [if_pos (by omega)]

/-- A fair coin as the outcome. -/
def fair (eager attempt call : ℝ≥0) : Prices Bool := ⟨unif Bool, (· = true), fun _ => eager, attempt, call⟩

theorem fair_p (e a c : ℝ≥0) : (fair e a c).p = 1 / 2 := by
  rw [Prices.p, chance_eq, fair, mean_ind_eq, unif_apply]; simp

theorem fair_mean (e a c : ℝ≥0) : (fair e a c).meanEager = e := mean_const (unif Bool) (e : ℝ≥0∞)

theorem one_toss (g : List Bool → ℝ≥0∞) :
    mean (each 1 fun _ => unif Bool) (fun v => g (List.ofFn v)) = (g [true] + g [false]) / 2 := by
  have := (fair 0 0 0).mean_one (0 : Fin 1) fun o => g [o]
  simp only [fair] at this
  simp only [List.ofFn_succ, List.ofFn_zero, this, mean_unif, Fintype.sum_bool, Fintype.card_bool, Nat.cast_ofNat]

/-- A value for each shape of the list of new attempts. -/
def shape (x y z : ℝ≥0∞) (s : State Bool) : ℝ≥0∞ :=
  match s.new with
  | [] => x
  | [true] => y
  | [false] => z
  | _ => ⊤

theorem half (x y z : ℕ) (h : x + y = 2 * z) : ((x : ℝ≥0∞) + y) / 2 = z := by
  rw [← Nat.cast_add, h, Nat.cast_mul, Nat.cast_ofNat, mul_comm, ENNReal.mul_div_cancel_right (by simp) (by simp)]

/-- Control: a schedule that reads each verdict one round early takes three rounds and two attempts at `p = 1/2`, while cost plus
rounds is at least 16/3 at each point. -/
theorem early_verdicts : ∃ (X : Prices Bool) (S : Schedule Bool), X.Fit ∧ X.rounds (pure ()) (fun _ => S) ≤ 3 ∧
    X.cost (pure ()) (fun _ => S) ≤ 2 ∧ ∀ y ∈ X.points, 16 / 3 ≤ y.2 + y.1 := by
  let S : Schedule Bool := fun _ s => if s.new = [true] then ⟨0, {s.old.length}, ∅⟩ else ⟨1, ∅, ∅⟩
  have nx : ∀ r (s : State Bool) (Φ : State Bool → ℝ≥0∞), (fair 0 1 0).next S r s Φ = if s.new = [true] then 0 else
      (Φ ⟨s.old ++ s.new, [true]⟩ + Φ ⟨s.old ++ s.new, [false]⟩) / 2 := fun r s Φ => by
    by_cases h : s.new = [true]
    · simp [Prices.next, S, h, Prices.Signs, fair]
    · rw [Prices.next, show S r s = ⟨1, ∅, ∅⟩ from if_neg h, if_neg (by simp [Prices.Signs]), if_neg h]
      exact one_toss fun l => Φ ⟨s.old ++ s.new, l⟩
  refine ⟨fair 0 1 0, S, ⟨by simp [fair_p], fun _ _ => le_rfl, by simp [fair_mean]⟩, ?_, ?_, ?_⟩
  · rw [Prices.rounds, mean_pure']
    refine total_le _ S (fun _ _ => 1) (fun _ => shape 3 1 3) fun r ⟨L, new⟩ => ?_
    have := half 1 3 2 rfl
    rcases new with _ | ⟨_ | _, _ | _⟩ <;> simp_all [shape] <;> norm_num
  · rw [Prices.cost, mean_pure']
    refine total_le _ S (fun r s => (fair 0 1 0).spent s (S r s)) (fun _ => shape 2 0 2) fun r ⟨L, new⟩ => ?_
    have := half 0 2 1 rfl
    rw [nx]
    rcases new with _ | ⟨_ | _, _ | _⟩ <;> simp_all [shape, S, Prices.spent, fair] <;> norm_num
  · rintro _ ⟨n, n', hn, l, rfl⟩
    have h1 := (fair 0 1 0).h_mono l
    have h2 := (fair 0 1 0).h_pos (by simp [fair_p]) hn
    have h3 : 16 / 3 * (fair 0 1 0).h n ≤ n + 2 := by
      rw [Prices.h, fair_p]
      rcases (by omega : n = 1 ∨ n = 2 ∨ n = 3 ∨ 4 ≤ n) with rfl | rfl | rfl | h
      iterate 3 norm_num
      have : (4 : ℝ) ≤ n := by exact_mod_cast h
      have : (0 : ℝ) ≤ (1 - 1 / 2) ^ n := by positivity
      linarith
    rw [Prices.point, ← add_div, le_div_iff₀ h2, fair_mean]
    simp only [fair] at *; simp; linarith

/-- Control: let an eager answer cost 1 and a call 100, at `p = 1/2` and free attempts. A schedule that reveals one attempt in each
round and answers it in the next takes three rounds and two answers, while cost plus half the rounds is at least 4 at each
point. -/
theorem cheap_answers : ∃ (X : Prices Bool) (S : Schedule Bool), 0 < X.p ∧ X.meanEager ≠ ⊤ ∧ Blind S ∧
    X.rounds (pure ()) (fun _ => S) ≤ 3 ∧ X.cost (pure ()) (fun _ => S) ≤ 2 ∧ ∀ y ∈ X.points, 4 ≤ y.2 + 1 / 2 * y.1 := by
  let S : Schedule Bool := fun _ s => ⟨1, {s.old.length}, ∅⟩
  have nx : ∀ r (s : State Bool) (Φ : State Bool → ℝ≥0∞), (fair 1 0 100).next S r s Φ = if s.new[0]? = some true then 0 else
      (Φ ⟨s.old ++ s.new, [true]⟩ + Φ ⟨s.old ++ s.new, [false]⟩) / 2 := fun r s Φ => by
    have : (fair 1 0 100).Signs s (S r s) ↔ s.new[0]? = some true := by
      simp [Prices.Signs, S, fair, List.getElem?_append_right]
    rw [Prices.next]; simp only [this]
    split_ifs; exacts [rfl, one_toss fun l => Φ ⟨s.old ++ s.new, l⟩]
  refine ⟨fair 1 0 100, S, by simp [fair_p], by simp [fair_mean], fun r s s' e => by simp only [S, e], ?_, ?_, ?_⟩
  · rw [Prices.rounds, mean_pure']
    refine total_le _ S (fun _ _ => 1) (fun _ => shape 3 1 3) fun r ⟨L, new⟩ => ?_
    have := half 1 3 2 rfl
    rcases new with _ | ⟨_ | _, _ | _⟩ <;> simp_all [shape] <;> norm_num
  · rw [Prices.cost, mean_pure']
    refine total_le _ S (fun r s => (fair 1 0 100).spent s (S r s)) (fun _ => shape 2 1 3) fun r ⟨L, new⟩ => ?_
    have := half 1 3 2 rfl
    rw [nx]
    rcases new with _ | ⟨_ | _, _ | _⟩ <;> simp_all [shape, S, Prices.spent, fair] <;> norm_num
  · rintro _ ⟨n, n', hn, l, rfl⟩
    have h2 := (fair 1 0 100).h_pos (by simp [fair_p]) hn
    have h3 : 4 * (fair 1 0 100).h n ≤ n' + 100 * ((fair 1 0 100).h n - (fair 1 0 100).h n') +
        1 / 2 * (2 + (fair 1 0 100).h n - (fair 1 0 100).h n') := by
      have h1 := (fair 1 0 100).h_mono l
      have h4 := (fair 1 0 100).h_le_one n
      rcases le_or_gt 3 n' with h | h
      · have : (3 : ℝ) ≤ n' := by exact_mod_cast h
        linarith
      rcases l.eq_or_lt with rfl | l'
      · rw [Prices.h, fair_p]; interval_cases n' <;> norm_num
      · have h5 := (fair 1 0 100).h_mono (Nat.succ_le_of_lt l')
        rw [Prices.h, fair_p] at h5
        rw [show (fair 1 0 100).h n' = 1 - (1 - 1 / 2) ^ n' by rw [Prices.h, fair_p]]
        interval_cases n' <;> norm_num at h5 ⊢ <;> linarith
    rw [Prices.point, ← mul_div_assoc, ← add_div, le_div_iff₀ h2, fair_mean]
    simp only [fair] at *; simpa using h3

end LowerBounds.LocalRounds.Witness
