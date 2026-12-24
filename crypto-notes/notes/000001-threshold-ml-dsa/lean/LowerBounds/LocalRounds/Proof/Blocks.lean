import LowerBounds.LocalRounds.Proof.Tools
/-! # Attempts against rounds

Before each odd round, value a state as if the verdicts of the last round had shown: a call if some attempt hit, and a new
start if none did. Two rounds cost at least what this value falls. -/
noncomputable section
namespace LowerBounds.LocalRounds
open Common Finset
open scoped Classical ENNReal NNReal
namespace Prices
variable {O : Type} (X : Prices O)

theorem mean_one {a : ℕ} (i : Fin a) (g : O → ℝ≥0∞) : mean (each a fun _ => X.draw) (fun v => g (v i)) = mean X.draw g := by
  rw [mean_each_update _ i]; simp

theorem p_le_one : X.p ≤ 1 := chance_le_one _ _

theorem mean_miss {a : ℕ} (e : Finset (Fin a)) :
    mean (each a fun _ => X.draw) (fun v => ind (∀ i ∈ e, ¬ X.hit (v i))) = .ofReal ((1 - X.p) ^ #e) := by
  have : ∀ v : Fin a → O, ind (∀ i ∈ e, ¬ X.hit (v i)) = ∏ i, ind (i ∈ e → ¬ X.hit (v i)) := fun v => by
    by_cases h : ∀ i ∈ e, ¬ X.hit (v i)
    · rw [ind_pos h, prod_eq_one fun i _ => ind_pos (h i)]
    · rw [ind_neg h]; push Not at h; obtain ⟨i, hi, hh⟩ := h
      exact (prod_eq_zero (mem_univ i) (ind_neg fun f => f hi hh)).symm
  simp only [this]
  rw [Gauss.mean_each_prod (fun _ => X.draw) fun i o => ind (i ∈ e → ¬ X.hit o),
    ← prod_subset (subset_univ e) fun j _ hj => by simp [hj], ENNReal.ofReal_pow (by linarith [X.p_le_one]), ← prod_const]
  refine prod_congr rfl fun i hi => ?_
  rw [p, ← chance_not, ofReal_chance]; simp [hi]

theorem block_mean {a a' : ℕ} (e : Finset (Fin a)) (K J : ℝ≥0) :
    mean (each a fun _ => X.draw) (fun v => mean (each a' fun _ => X.draw) fun v' => ind (∀ i ∈ e, ¬ X.hit (v i)) *
      if (∃ i, X.hit (v i)) ∨ ∃ i, X.hit (v' i) then K else J) =
    .ofReal (K * ((1 - X.p) ^ #e - (1 - X.p) ^ (a + a')) + J * (1 - X.p) ^ (a + a')) := by
  have h0 : 0 ≤ 1 - X.p := by linarith [X.p_le_one]
  have h1 : 1 - X.p ≤ 1 := by linarith [chance_nonneg X.draw X.hit, show X.p = chance X.draw X.hit from rfl]
  have hle : (1 - X.p) ^ (a + a') ≤ (1 - X.p) ^ #e :=
    pow_le_pow_of_le_one h0 h1 ((card_le_univ e).trans (by simp))
  have both : mean (each a fun _ => X.draw) (fun v => mean (each a' fun _ => X.draw) fun v' =>
      ind (∀ i ∈ (univ : Finset (Fin a)), ¬ X.hit (v i)) * ind (∀ i ∈ (univ : Finset (Fin a')), ¬ X.hit (v' i))) =
      .ofReal ((1 - X.p) ^ (a + a')) := by
    simp only [mean_mul, mean_miss, mean_mul_const, card_univ, Fintype.card_fin]
    rw [← ENNReal.ofReal_mul (by positivity), pow_add]
  have key : mean (each a fun _ => X.draw) (fun v => mean (each a' fun _ => X.draw) fun v' => ind (∀ i ∈ e, ¬ X.hit (v i)) *
      if (∃ i, X.hit (v i)) ∨ ∃ i, X.hit (v' i) then K else J) + K * .ofReal ((1 - X.p) ^ (a + a')) =
      K * .ofReal ((1 - X.p) ^ #e) + J * .ofReal ((1 - X.p) ^ (a + a')) := by
    rw [← both, ← mean_miss, ← mean_mul, ← mean_mul, ← mean_mul, ← mean_add, ← mean_add]
    refine mean_congr _ fun v _ => ?_
    rw [← mean_mul, ← mean_mul, ← mean_add, ← mean_const (each a' fun _ => X.draw) (K * ind _), ← mean_add]
    refine mean_congr _ fun v' _ => ?_
    by_cases h : (∃ i, X.hit (v i)) ∨ ∃ i, X.hit (v' i)
    · have : ind (∀ i ∈ (univ : Finset (Fin a)), ¬ X.hit (v i)) * ind (∀ i ∈ (univ : Finset (Fin a')), ¬ X.hit (v' i)) = 0 := by
        rw [← ind_and]; exact ind_neg fun ⟨f, f'⟩ => h.elim (fun ⟨i, g⟩ => f i (mem_univ _) g) fun ⟨i, g⟩ => f' i (mem_univ _) g
      rw [this, if_pos h, mul_zero, mul_zero, mul_comm]
    · push Not at h
      rw [if_neg (by simp [h]), ind_pos fun i _ => h.1 i, ind_pos fun i _ => h.1 i, ind_pos fun i _ => h.2 i]
      simp [add_comm]
  refine (ENNReal.add_left_inj (a := K * .ofReal ((1 - X.p) ^ (a + a'))) (ENNReal.mul_ne_top ENNReal.coe_ne_top
    ENNReal.ofReal_ne_top)).1 (key.trans ?_)
  have : 0 ≤ (K : ℝ) * ((1 - X.p) ^ #e - (1 - X.p) ^ (a + a')) := mul_nonneg K.2 (by linarith)
  simp only [← ENNReal.ofReal_coe_nnreal]
  rw [← ENNReal.ofReal_mul K.coe_nonneg, ← ENNReal.ofReal_mul K.coe_nonneg, ← ENNReal.ofReal_mul J.coe_nonneg,
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1; ring

variable (S : Schedule O)
/-- The mean of a value of the next state, with 0 if this round signs. -/
def next (r : ℕ) (s : State O) (Φ : State O → ℝ≥0∞) : ℝ≥0∞ :=
  if X.Signs s (S r s) then 0 else mean (each (S r s).reveal fun _ => X.draw) fun v => Φ ⟨s.old ++ s.new, List.ofFn v⟩

theorem mean_state_succ (r : ℕ) (Φ : State O → ℝ≥0∞) :
    mean (X.state S (r + 1)) (fun s => s.elim 0 Φ) = mean (X.state S r) fun s => s.elim 0 fun s => X.next S r s Φ := by
  rw [state, mean_bind]
  refine mean_congr _ fun s _ => ?_
  rcases s with _ | s
  · simp
  · simp only [next, Option.elim]; split_ifs <;> simp

theorem call_le_spent (hc : ∀ o, X.hit o → X.call ≤ X.eager o) {s : State O} {q : Request} (h : X.Signs s q) :
    X.call ≤ X.spent s q := by
  rcases h with ⟨k, hk, o, e, ho⟩ | ⟨k, hk, -⟩
  · refine le_trans ?_ (le_add_self.trans le_self_add)
    refine le_trans ?_ (single_le_sum (f := fun k => ((s.old ++ s.new)[k]?).elim 0 X.eager) (fun _ _ => zero_le) hk)
    simpa [e] using hc o ho
  · refine le_trans ?_ le_add_self
    exact le_mul_of_one_le_right zero_le (by exact_mod_cast card_pos.2 ⟨k, hk⟩)

theorem after_hit (hc : ∀ o, X.hit o → X.call ≤ X.eager o) (μ : ℝ≥0) (r : ℕ) {s : State O} {Ψ : State O → ℝ≥0∞}
    (hΨ : ∀ l, ((μ + X.call : ℝ≥0) : ℝ≥0∞) ≤ Ψ ⟨s.old ++ s.new, l⟩) :
    ((μ + X.call : ℝ≥0) : ℝ≥0∞) ≤ X.spent s (S r s) + μ + X.next S r s Ψ := by
  unfold next
  split_ifs with h
  · rw [add_zero, add_comm]; exact_mod_cast add_le_add_left (X.call_le_spent hc h) μ
  · exact (le_mean _ fun v _ => hΨ _).trans le_add_self

/-- The value of a state before an odd round. -/
def worth (μ J : ℝ≥0) (s : State O) : ℝ≥0∞ := if ∃ o ∈ s.old ++ s.new, X.hit o then (μ + X.call : ℝ≥0) else J

theorem two_rounds (hX : X.Fit) (hS : Blind S) {μ J : ℝ≥0} (hJ : ∀ n n', n' ≤ n → (J : ℝ) ≤ X.attempt * n +
      X.meanEager.toReal * n' + (μ + X.call) * (X.h n - X.h n') + 2 * μ + (1 - X.h n) * J) (r : ℕ) (s : State O) :
    X.worth μ J s ≤ X.spent s (S r s) + μ +
      X.next S r s fun s' => X.spent s' (S (r + 1) s') + μ + X.next S (r + 1) s' (X.worth μ J) := by
  by_cases h : ∃ o ∈ s.old ++ s.new, X.hit o
  · rw [worth, if_pos h]
    refine X.after_hit S hX.2.1 μ r fun l => X.after_hit S hX.2.1 μ (r + 1) fun l' => ?_
    obtain ⟨o, ho, hh⟩ := h
    rw [worth, if_pos ⟨o, by simp only [List.mem_append] at ho ⊢; tauto, hh⟩]
  rw [worth, if_neg h]
  have no : ∀ k o, (s.old ++ s.new)[k]? = some o → ¬ X.hit o := fun k o e hh => h ⟨o, List.mem_of_getElem? e, hh⟩
  have hs : ¬ X.Signs s (S r s) := by
    rintro (⟨k, -, o, e, hh⟩ | ⟨k, -, o, e, hh⟩)
    · exact no k o e hh
    · exact h ⟨o, List.mem_append_left _ (List.mem_of_getElem? e), hh⟩
  rw [next, if_neg hs]
  set L := s.old ++ s.new
  set a := (S r s).reveal
  set q := S (r + 1) ⟨L, []⟩
  set e : Finset (Fin a) := univ.filter fun i => L.length + i ∈ q.eager
  have look : ∀ (v : Fin a → O) (i : Fin a), (L ++ List.ofFn v)[L.length + i]? = some (v i) := fun v i => by
    rw [List.getElem?_append_right (by omega)]; simp
  have inner : ∀ v : Fin a → O, (X.attempt * q.reveal + μ : ℝ≥0∞) + ∑ i ∈ e, (X.eager (v i) : ℝ≥0∞) +
      mean (each q.reveal fun _ => X.draw) (fun v' => ind (∀ i ∈ e, ¬ X.hit (v i)) *
        if (∃ i, X.hit (v i)) ∨ ∃ i, X.hit (v' i) then (μ + X.call : ℝ≥0) else J) ≤
      X.spent ⟨L, List.ofFn v⟩ (S (r + 1) ⟨L, List.ofFn v⟩) + μ + X.next S (r + 1) ⟨L, List.ofFn v⟩ (X.worth μ J) := by
    intro v
    have eq : S (r + 1) ⟨L, List.ofFn v⟩ = q := hS _ _ _ rfl
    refine add_le_add ?_ ?_
    · rw [eq, add_right_comm]
      have : X.attempt * q.reveal + ∑ i ∈ e, X.eager (v i) ≤ X.spent ⟨L, List.ofFn v⟩ q := by
        refine le_trans (add_le_add_right ?_ _) le_self_add
        rw [show ∑ i ∈ e, X.eager (v i) = ∑ i ∈ e, ((L ++ List.ofFn v)[L.length + i]?).elim 0 X.eager from
            sum_congr rfl fun i _ => by rw [look]; rfl,
          ← sum_image (g := fun i : Fin a => L.length + i) (f := fun k => ((L ++ List.ofFn v)[k]?).elim 0 X.eager)
            fun i _ j _ h => Fin.ext (by simpa using h)]
        exact sum_le_sum_of_subset fun k hk => by
          obtain ⟨i, hi, rfl⟩ := mem_image.1 hk; exact (mem_filter.1 hi).2
      gcongr; exact_mod_cast this
    · by_cases hm : ∀ i ∈ e, ¬ X.hit (v i)
      · have : ¬ X.Signs ⟨L, List.ofFn v⟩ q := by
          rintro (⟨k, hk, o, ek, hh⟩ | ⟨k, -, o, ek, hh⟩)
          · rcases lt_or_ge k L.length with l | l
            · exact no k o (by rwa [List.getElem?_append_left l] at ek) hh
            · have l2 : k < L.length + a := by simpa using (List.getElem?_eq_some_iff.1 ek).1
              obtain ⟨i, rfl⟩ : ∃ i : Fin a, k = L.length + i := ⟨⟨k - L.length, by omega⟩, by simp; omega⟩
              rw [look] at ek; cases ek
              exact hm i (mem_filter.2 ⟨mem_univ _, hk⟩) hh
          · exact no k o ek hh
        rw [next, eq, if_neg this]
        refine mean_mono _ fun v' _ => le_of_eq ?_
        rw [ind_pos hm, one_mul, worth]
        have : (∃ o ∈ L ++ List.ofFn v ++ List.ofFn v', X.hit o) ↔ (∃ i, X.hit (v i)) ∨ ∃ i, X.hit (v' i) := by
          simp only [List.mem_append, List.mem_ofFn, or_and_right, exists_or]
          constructor
          · rintro ((⟨o, ho, hh⟩ | ⟨o, ⟨i, rfl⟩, hh⟩) | ⟨o, ⟨i, rfl⟩, hh⟩)
            exacts [absurd ⟨o, ho, hh⟩ h, .inl ⟨i, hh⟩, .inr ⟨i, hh⟩]
          · rintro (⟨i, hh⟩ | ⟨i, hh⟩)
            exacts [.inl (.inr ⟨_, ⟨i, rfl⟩, hh⟩), .inr ⟨_, ⟨i, rfl⟩, hh⟩]
        simp only [this]; split_ifs <;> rfl
      · simp [ind_neg hm]
  refine le_trans ?_ (add_le_add (add_le_add (show (X.attempt * a : ℝ≥0∞) ≤ _ from by
    exact_mod_cast (le_self_add.trans le_self_add : X.attempt * a ≤ X.spent s (S r s))) le_rfl) (mean_mono _ fun v _ => inner v))
  rw [mean_add, mean_add, mean_const, mean_sum, block_mean, sum_congr rfl fun i _ => X.mean_one i fun o => X.eager o, sum_const,
    nsmul_eq_mul, ← meanEager, ← ENNReal.ofReal_toReal hX.2.2]
  have h0 : 0 ≤ 1 - X.p := by linarith [X.p_le_one]
  have hle : (1 - X.p) ^ (a + q.reveal) ≤ (1 - X.p) ^ #e :=
    pow_le_pow_of_le_one h0 (by linarith [hX.1]) ((card_le_univ e).trans (by simp))
  have hp : 0 ≤ ((μ + X.call : ℝ≥0) : ℝ) * ((1 - X.p) ^ #e - (1 - X.p) ^ (a + q.reveal)) := mul_nonneg (NNReal.coe_nonneg _) (by linarith)
  simp only [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_natCast]
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ((hJ (a + q.reveal) #e ((card_le_univ e).trans (by simp))).trans (le_of_eq ?_))
  simp only [Prices.h]; push_cast; ring

theorem mean_elim_add (p : PMF (Option (State O))) (f g : State O → ℝ≥0∞) :
    mean p (fun s => s.elim 0 fun s => f s + g s) = mean p (fun s => s.elim 0 f) + mean p fun s => s.elim 0 g := by
  rw [← mean_add]; exact mean_congr _ fun s _ => by cases s <;> simp

theorem one_schedule (hX : X.Fit) (hS : Blind S) {μ J : ℝ≥0} (hJ : ∀ n n', n' ≤ n → (J : ℝ) ≤ X.attempt * n +
      X.meanEager.toReal * n' + (μ + X.call) * (X.h n - X.h n') + 2 * μ + (1 - X.h n) * J)
    (hR : ∑' r, mean (X.state S r) (fun s => s.elim 0 fun _ => 1) ≠ ⊤) :
    (J : ℝ≥0∞) ≤ ∑' r, mean (X.state S r) (fun s => s.elim 0 fun s => X.spent s (S r s)) +
      μ * ∑' r, mean (X.state S r) fun s => s.elim 0 fun _ => 1 := by
  set c : ℕ → ℝ≥0∞ := fun r => mean (X.state S r) fun s => s.elim 0 fun s => X.spent s (S r s) + μ
  set live : ℕ → ℝ≥0∞ := fun r => mean (X.state S r) fun s => s.elim 0 fun _ => 1
  have step : ∀ N, (J : ℝ≥0∞) ≤ ∑ r ∈ range (2 * N), c r + mean (X.state S (2 * N)) fun s => s.elim 0 (X.worth μ J) := by
    intro N
    induction N with
    | zero => simp [state, worth]
    | succ N ih =>
      refine ih.trans ?_
      rw [show 2 * (N + 1) = 2 * N + 1 + 1 by ring, sum_range_succ, sum_range_succ, add_assoc, add_assoc, mean_state_succ]
      simp only [c]
      rw [← mean_elim_add, mean_state_succ, ← mean_elim_add]
      gcongr
      exact mean_mono _ fun s _ => by cases s; exacts [le_rfl, X.two_rounds S hX hS hJ _ _]
  have total : ∑' r, c r = ∑' r, mean (X.state S r) (fun s => s.elim 0 fun s => X.spent s (S r s)) + μ * ∑' r, live r := by
    rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
    refine tsum_congr fun r => ?_
    simp only [c, live]
    rw [mean_elim_add, ← mean_mul]
    congr 1; exact mean_congr _ fun s _ => by cases s <;> simp
  rw [← total]
  have lim : Filter.Tendsto (fun N => ∑' r, c r + (μ + X.call + J : ℝ≥0) * live (2 * N)) Filter.atTop (nhds (∑' r, c r)) := by
    have h1 := (ENNReal.tendsto_atTop_zero_of_tsum_ne_top hR).comp
      (Filter.tendsto_id.const_mul_atTop' (show 0 < 2 by norm_num))
    have h2 := ENNReal.Tendsto.const_mul (a := (μ + X.call + J : ℝ≥0)) h1 (.inr ENNReal.coe_ne_top)
    simpa using h2.const_add (∑' r, c r)
  refine ge_of_tendsto' lim fun N => (step N).trans (add_le_add (ENNReal.sum_le_tsum _) ?_)
  simp only [live]
  rw [← mean_mul]
  refine mean_mono _ fun s _ => ?_
  rcases s with _ | s
  · simp
  · simp only [Option.elim, worth, mul_one]
    split_ifs
    · exact_mod_cast le_self_add
    · exact_mod_cast le_add_self

theorem h_pos (hp : 0 < X.p) {n : ℕ} (hn : 1 ≤ n) : 0 < X.h n :=
  sub_pos.2 (pow_lt_one₀ (by linarith [X.p_le_one]) (by linarith) (by omega))

end Prices

theorem ne_top_of_mean {α : Type} {p : PMF α} {g : α → ℝ≥0∞} (h : mean p g ≠ ⊤) {a : α} (ha : a ∈ p.support) : g a ≠ ⊤ :=
  fun e => h (top_unique (le_trans (by rw [e, ENNReal.mul_top ha]) (ENNReal.le_tsum (f := fun a => p a * g a) a)))

theorem lines_holds : ClaimLines := by
  intro O Ω X coins S μ J hX hS hR hJ
  rcases le_total J 0 with h0 | h0
  · simp [ENNReal.ofReal_of_nonpos h0]
  lift J to ℝ≥0 using h0
  rw [ENNReal.ofReal_coe_nnreal, Prices.cost, Prices.rounds, ← mean_mul, ← mean_add]
  refine le_mean _ fun ω hω => X.one_schedule (S ω) hX (hS ω) (fun n n' l => ?_) (ne_top_of_mean hR hω)
  rcases n.eq_zero_or_pos with rfl | hn
  · obtain rfl : n' = 0 := by omega
    simp [Prices.h]
  have hh := X.h_pos hX.1 hn
  have := mul_le_mul_of_nonneg_right (hJ _ ⟨n, n', hn, l, rfl⟩) hh.le
  simp only [Prices.point, add_mul, mul_assoc, div_mul_cancel₀ _ hh.ne'] at this
  linarith

end LowerBounds.LocalRounds
