import LowerBounds.LocalRounds.Proof.Tools
/-! # Two rounds carry many responses

A value is heavy if it has a mass of at least `2^-320` given the public values and the string. Named pairs seldom hold a true
piece that is not heavy, and a short string seldom makes many pieces heavy. -/
noncomputable section
namespace LowerBounds.LocalRounds
open Common Finset
open scoped Classical ENNReal NNReal
namespace Design
variable {n : ℕ} (D : Design n)

/-- The state of the signer. -/
def own (σ : D.Pub) : PMF ((Fin n → D.Piece) × D.Coins) := (D.pieces σ).bind fun x => (D.coins σ x).map (x, ·)

theorem mean_run (g : D.Run → ℝ≥0∞) :
    mean D.run g = mean D.pub fun σ => mean (D.own σ) fun a => mean (D.rest σ) fun r => g ⟨σ, a.1, a.2, r⟩ := by
  simp [run, own]

theorem mean_own (σ : D.Pub) (g : (Fin n → D.Piece) → ℝ≥0∞) : mean (D.own σ) (fun a => g a.1) = mean (D.pieces σ) g := by
  simp [own]

theorem mem_piece {σ : D.Pub} {a} (ha : a ∈ (D.own σ).support) (j : Fin n) : a.1 j ∈ (D.piece σ j).support := by
  simp only [own, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at ha
  obtain ⟨x, hx, c, -, rfl⟩ := ha
  exact (PMF.mem_support_map_iff _ _ _).2 ⟨x, hx, rfl⟩

/-- The mass of a string. -/
def massM (σ : D.Pub) (m : List Bool) : ℝ≥0∞ := mean (D.own σ) fun a => ind (D.msg σ a.1 a.2 = m)
/-- The joint mass of a string and a value of a piece. -/
def massJ (σ : D.Pub) (m : List Bool) (j : Fin n) (v : D.Piece) : ℝ≥0∞ :=
  mean (D.own σ) fun a => ind (D.msg σ a.1 a.2 = m ∧ a.1 j = v)
/-- The value is heavy, given the string. -/
def Heavy (σ : D.Pub) (m : List Bool) (j : Fin n) (v : D.Piece) : Prop := D.massM σ m ≤ 2 ^ 320 * D.massJ σ m j v

theorem tsum_massM (σ : D.Pub) : ∑' m, D.massM σ m = 1 := by
  unfold massM; rw [← mean_tsum]
  refine (mean_congr _ fun a _ => ?_).trans (mean_const _ 1)
  simpa using tsum_ind_eq (D.msg σ a.1 a.2) True

theorem tsum_massJ (σ : D.Pub) (m : List Bool) (j : Fin n) : ∑' v, D.massJ σ m j v = D.massM σ m := by
  unfold massJ massM; rw [← mean_tsum]
  exact mean_congr _ fun a _ => tsum_ind_eq _ _

theorem massM_ne_zero {σ : D.Pub} {a} (ha : a ∈ (D.own σ).support) : D.massM σ (D.msg σ a.1 a.2) ≠ 0 := fun h =>
  (mean_ind_eq_zero _ _).1 h a ha rfl

theorem count_heavy {σ : D.Pub} {m : List Bool} (hm : D.massM σ m ≠ 0) (j : Fin n) :
    ∑' v, ind (D.Heavy σ m j v) ≤ 2 ^ 320 := by
  have ht : D.massM σ m ≠ ⊤ := mean_ind_ne_top _ _
  rw [← ENNReal.mul_le_mul_iff_left hm ht, ← ENNReal.tsum_mul_right]
  calc ∑' v, ind (D.Heavy σ m j v) * D.massM σ m ≤ ∑' v, 2 ^ 320 * D.massJ σ m j v := ENNReal.tsum_le_tsum fun v => by
        by_cases h : D.Heavy σ m j v
        · rw [ind_pos h, one_mul]; exact h
        · simp [ind_neg h]
    _ = _ := by rw [ENNReal.tsum_mul_left, tsum_massJ]

/-- A named pair holds a true piece that is not heavy. -/
def Lucky (σ : D.Pub) (a : (Fin n → D.Piece) × D.Coins) (r : D.Rest) : Prop :=
  ∃ p ∈ D.names σ (D.msg σ a.1 a.2) r,
    p.2 = D.first (a.1 p.1) + D.others σ r p.1 + D.known σ p.1 ∧ ¬ D.Heavy σ (D.msg σ a.1 a.2) p.1 (a.1 p.1)

theorem lucky_le (hF : D.Fixes) (hN : D.Few) (σ : D.Pub) (r : D.Rest) :
    mean (D.own σ) (fun a => ind (D.Lucky σ a r)) ≤ (2 ^ 64)⁻¹ := by
  have one : ∀ m (p : Fin n × D.Z), mean (D.own σ) (fun a => ind (D.msg σ a.1 a.2 = m ∧
      p.2 = D.first (a.1 p.1) + D.others σ r p.1 + D.known σ p.1 ∧ ¬ D.Heavy σ m p.1 (a.1 p.1))) ≤ (2 ^ 320)⁻¹ * D.massM σ m := by
    intro m p
    by_cases h : ∃ v ∈ (D.piece σ p.1).support, p.2 = D.first v + D.others σ r p.1 + D.known σ p.1 ∧ ¬ D.Heavy σ m p.1 v
    · obtain ⟨v, hv, e, hl⟩ := h
      refine (mean_ind_mono _ (E' := fun a => D.msg σ a.1 a.2 = m ∧ a.1 p.1 = v) fun a ha h => ⟨h.1, ?_⟩).trans ?_
      · exact hF σ p.1 (D.mem_piece ha _) hv (add_right_cancel (add_right_cancel (h.2.1.symm.trans e)))
      · rw [← ENNReal.div_eq_inv_mul, ENNReal.le_div_iff_mul_le (by simp) (by simp), mul_comm]
        exact (not_le.1 hl).le
    · rw [(mean_ind_eq_zero _ _).2 fun a ha h' => h ⟨_, D.mem_piece ha _, h'.2⟩]; exact zero_le
  calc _ ≤ mean (D.own σ) fun a => ∑' m, ∑ p ∈ D.names σ m r, ind (D.msg σ a.1 a.2 = m ∧
        p.2 = D.first (a.1 p.1) + D.others σ r p.1 + D.known σ p.1 ∧ ¬ D.Heavy σ m p.1 (a.1 p.1)) :=
        mean_mono _ fun a _ => by
          refine le_trans ?_ (ENNReal.le_tsum (D.msg σ a.1 a.2))
          simp only [true_and]
          exact ind_exists_mem_le _ _
    _ = ∑' m, ∑ p ∈ D.names σ m r, mean (D.own σ) fun a => ind (D.msg σ a.1 a.2 = m ∧
        p.2 = D.first (a.1 p.1) + D.others σ r p.1 + D.known σ p.1 ∧ ¬ D.Heavy σ m p.1 (a.1 p.1)) := by
        rw [mean_tsum]; exact tsum_congr fun m => mean_sum ..
    _ ≤ ∑' m, (2 ^ 64)⁻¹ * D.massM σ m := ENNReal.tsum_le_tsum fun m => by
        refine (sum_le_sum fun p _ => one m p).trans ?_
        rw [sum_const, nsmul_eq_mul, ← mul_assoc]
        gcongr
        calc (#(D.names σ m r) : ℝ≥0∞) * (2 ^ 320)⁻¹ ≤ 2 ^ 256 * (2 ^ 320)⁻¹ := by
              gcongr; exact_mod_cast hN σ m r
          _ = (2 ^ 64)⁻¹ := by
              rw [show (320 : ℕ) = 256 + 64 from rfl, pow_add, ENNReal.mul_inv (by simp) (by simp), ← mul_assoc,
                ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]
    _ = _ := by rw [ENNReal.tsum_mul_left, tsum_massM, mul_one]

/-- The attempts whose true piece is heavy. -/
def heavy (σ : D.Pub) (a : (Fin n → D.Piece) × D.Coins) : Finset (Fin n) :=
  univ.filter fun j => D.Heavy σ (D.msg σ a.1 a.2) j (a.1 j)

theorem one_heavy {σ : D.Pub} {m : List Bool} (hm : D.massM σ m ≠ 0) (j : Fin n) (H : ℝ) :
    mean (D.piece σ j) (fun v => ind (D.Heavy σ m j v ∧ (D.piece σ j v).toReal ≤ 2 ^ (-H))) ≤ .ofReal (2 ^ (320 - H)) := by
  calc _ ≤ ∑' v, ENNReal.ofReal (2 ^ (-H)) * ind (D.Heavy σ m j v) := ENNReal.tsum_le_tsum fun v => by
        beta_reduce
        by_cases h : D.Heavy σ m j v ∧ (D.piece σ j v).toReal ≤ 2 ^ (-H)
        · rw [ind_pos h, ind_pos h.1]
          gcongr
          exact (ENNReal.le_ofReal_iff_toReal_le (PMF.apply_ne_top _ _) (by positivity)).2 h.2
        · simp [ind_neg h]
    _ ≤ ENNReal.ofReal (2 ^ (-H)) * 2 ^ 320 := by rw [ENNReal.tsum_mul_left]; gcongr; exact D.count_heavy hm j
    _ = _ := by
        rw [sub_eq_neg_add, Real.rpow_add two_pos, ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [show (320 : ℝ) = (320 : ℕ) by norm_num, Real.rpow_natCast, ENNReal.ofReal_pow zero_le_two]; simp

theorem term_le {H : ℝ} (hn : 0 < n) (k : ℕ) :
    (n.choose k : ℝ) * (2 ^ (k * net H n - 64) * (2 ^ (320 - H)) ^ k) ≤ 1 / 2 ^ 64 := by
  have h1 : (n.choose k : ℝ) ≤ 2 ^ (Real.logb 2 n * k) := by
    rw [Real.rpow_mul zero_le_two, Real.rpow_logb two_pos (by norm_num) (by exact_mod_cast hn), Real.rpow_natCast]
    exact_mod_cast Nat.choose_le_pow n k
  calc _ ≤ (2 : ℝ) ^ (Real.logb 2 n * k) * (2 ^ (k * net H n - 64) * (2 ^ (320 - H)) ^ k) := by gcongr
    _ = (2 : ℝ) ^ (-(64 : ℕ) : ℝ) := by
        rw [← Real.rpow_mul_natCast zero_le_two, ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
        congr 1; simp only [net]; push_cast; ring
    _ = _ := by rw [Real.rpow_neg zero_le_two, Real.rpow_natCast, one_div]

/-- All pieces are light, and the string is short for the number of heavy pieces. -/
def Short (H : ℝ) (σ : D.Pub) (a : (Fin n → D.Piece) × D.Coins) : Prop :=
  (∀ j, (D.piece σ j (a.1 j)).toReal ≤ 2 ^ (-H)) ∧ ((D.msg σ a.1 a.2).length : ℝ) ≤ #(D.heavy σ a) * net H n - 64

theorem short_le (hA : D.Apart) (hP : D.PrefixFree) (H : ℝ) (σ : D.Pub) :
    mean (D.own σ) (fun a => ind (D.Short H σ a)) ≤ n * (2 ^ 64)⁻¹ := by
  set U : Set (List Bool) := {m | (∃ x c, D.msg σ x c = m) ∧ D.massM σ m ≠ 0}
  have hU : ∀ m ∈ U, ∀ m' ∈ U, m <+: m' → m = m' := by
    rintro _ ⟨⟨x, c, rfl⟩, -⟩ _ ⟨⟨x', c', rfl⟩, -⟩ h; exact hP σ x c x' c' h
  set f : ℕ → ℝ≥0∞ := fun k => (∑' m, ind (m ∈ U ∧ (m.length : ℝ) ≤ k * net H n - 64)) * .ofReal (2 ^ (320 - H)) ^ k
  calc _ ≤ mean (D.own σ) fun a => ∑ S ∈ (univ : Finset (Fin n)).powerset, ∑' m,
        ind (m ∈ U ∧ (m.length : ℝ) ≤ #S * net H n - 64) *
          ∏ j, ind (j ∈ S → D.Heavy σ m j (a.1 j) ∧ (D.piece σ j (a.1 j)).toReal ≤ 2 ^ (-H)) :=
        mean_mono _ fun a ha => by
          by_cases h : D.Short H σ a
          · refine le_trans ?_ (single_le_sum (fun _ _ => zero_le) (mem_powerset.2 (subset_univ (D.heavy σ a))))
            refine le_trans ?_ (ENNReal.le_tsum (D.msg σ a.1 a.2))
            rw [ind_pos h, ind_pos ⟨⟨⟨_, _, rfl⟩, D.massM_ne_zero ha⟩, h.2⟩, one_mul,
              prod_eq_one fun j _ => ind_pos fun hj => ⟨(mem_filter.1 hj).2, h.1 j⟩]
          · simp [ind_neg h]
    _ ≤ ∑ S ∈ (univ : Finset (Fin n)).powerset, f #S := by
        rw [mean_sum]
        refine sum_le_sum fun S _ => ?_
        rw [mean_tsum]
        simp only [f]
        rw [← ENNReal.tsum_mul_right]
        refine ENNReal.tsum_le_tsum fun m => ?_
        rw [mean_mul]
        by_cases hm : m ∈ U ∧ (m.length : ℝ) ≤ #S * net H n - 64
        · gcongr
          rw [D.mean_own σ fun x => ∏ j, ind (j ∈ S → D.Heavy σ m j (x j) ∧ (D.piece σ j (x j)).toReal ≤ 2 ^ (-H)), hA σ,
            Gauss.mean_each_prod (D.piece σ) fun j v => ind (j ∈ S → D.Heavy σ m j v ∧ (D.piece σ j v).toReal ≤ 2 ^ (-H)),
            ← prod_const, ← prod_subset (subset_univ S) fun j _ hj => by simp [hj]]
          exact prod_le_prod' fun j hj => by simpa [hj] using D.one_heavy hm.1.2 j H
        · simp [ind_neg hm]
    _ = ∑ k ∈ range (n + 1), n.choose k • f k := by rw [sum_powerset_apply_card]; simp
    _ ≤ n * (2 ^ 64)⁻¹ := by
        have f0 : f 0 = 0 := by
          simp only [f]
          rw [tsum_congr (g := fun _ => 0) fun m => ind_neg fun h => by
            have := h.2; have := Nat.cast_nonneg (α := ℝ) m.length; simp at *; linarith]
          simp
        rw [sum_range_succ', f0, smul_zero, add_zero]
        refine (sum_le_sum (g := fun _ => (2 ^ 64)⁻¹) fun k hk => ?_).trans (by simp)
        have hn : 0 < n := by have := mem_range.1 hk; omega
        calc n.choose (k + 1) • f (k + 1)
            ≤ (n.choose (k + 1) : ℝ≥0∞) * (.ofReal (2 ^ ((k + 1 : ℕ) * net H n - 64)) * .ofReal (2 ^ (320 - H)) ^ (k + 1)) := by
              rw [nsmul_eq_mul]; simp only [f]; gcongr; exact count_strings U hU _
          _ = .ofReal ((n.choose (k + 1) : ℝ) * (2 ^ ((k + 1 : ℕ) * net H n - 64) * (2 ^ (320 - H)) ^ (k + 1))) := by
              rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast,
                ENNReal.ofReal_pow (by positivity)]
          _ ≤ .ofReal (1 / 2 ^ 64) := ENNReal.ofReal_le_ofReal (term_le hn _)
          _ = _ := by rw [one_div, ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow zero_le_two]; simp

end Design

theorem bytes_holds : ClaimBytes := by
  intro n D H ε π ⟨hA, hL, hF, hP, hN, hR⟩ hπ hH hb
  set g : D.Run → ℝ≥0∞ := fun w => .ofReal (1 - (1 - π) ^ (((D.msg w.σ w.x w.c).length + 64) / net H n))
  have ha : 1 - π ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hπ.2], by linarith [hπ.1]⟩
  have key : mean D.run (fun w => ind (D.Signs w)) ≤ mean D.run fun w => ind (D.Lucky w.σ (w.x, w.c) w.r) +
      (∑ j, ind (2 ^ (-H) < (D.piece w.σ j (w.x j)).toReal) + ind (D.Short H w.σ (w.x, w.c)) + g w) := by
    rw [D.mean_run, D.mean_run]
    refine mean_mono _ fun σ _ => mean_mono _ fun a _ => ?_
    rw [mean_add]
    refine (mean_mono _ (g' := fun r => ind (D.Lucky σ a r) + ind (∃ j ∈ D.heavy σ a, D.B σ a.1 a.2 r j)) fun r _ => ?_).trans ?_
    · refine (ind_mono ?_).trans (ind_or_le _ _)
      rintro ⟨p, hp, e, hB⟩
      by_cases h : D.Heavy σ (D.msg σ a.1 a.2) p.1 (a.1 p.1)
      · exact .inr ⟨p.1, mem_filter.2 ⟨mem_univ _, h⟩, hB⟩
      · exact .inl ⟨p, hp, e, h⟩
    rw [mean_add]
    gcongr
    simp only [g, mean_const]
    by_cases h1 : ∃ j, 2 ^ (-H) < (D.piece σ j (a.1 j)).toReal
    · obtain ⟨j, hj⟩ := h1
      refine (mean_ind_le_one _ _).trans (le_trans ?_ (le_self_add.trans le_self_add))
      exact (ind_pos hj).ge.trans (single_le_sum (f := fun j => ind (2 ^ (-H) < (D.piece σ j (a.1 j)).toReal))
        (fun _ _ => zero_le) (mem_univ j))
    by_cases h2 : D.Short H σ a
    · exact (mean_ind_le_one _ _).trans ((ind_pos h2).ge.trans (le_add_self.trans le_self_add))
    refine le_trans ?_ le_add_self
    rw [← ofReal_chance]
    refine ENNReal.ofReal_le_ofReal ((chance_some_le _ _ hπ.2 (hR σ a.1 a.2).1 (hR σ a.1 a.2).2 _).trans ?_)
    have h3 : (#(D.heavy σ a) : ℝ) ≤ ((D.msg σ a.1 a.2).length + 64) / net H n := by
      rw [le_div_iff₀ hH]
      by_contra h
      exact h2 ⟨fun j => not_lt.1 fun l => h1 ⟨j, l⟩, by linarith [not_le.1 h]⟩
    rw [← Real.rpow_natCast]
    linarith [Real.rpow_le_rpow_of_exponent_ge' ha.1 ha.2 (Nat.cast_nonneg _) h3]
  have hε : 0 ≤ n * ε := by
    rcases n.eq_zero_or_pos with rfl | hn
    · simp
    · exact mul_nonneg (Nat.cast_nonneg _) ((chance_nonneg _ _).trans (hL ⟨0, hn⟩))
  have e1 : mean D.run (fun w => ind (D.Lucky w.σ (w.x, w.c) w.r)) ≤ (2 ^ 64)⁻¹ := by
    rw [D.mean_run]
    refine mean_le _ fun σ _ => ?_
    rw [mean_comm]
    exact mean_le _ fun r _ => D.lucky_le hF hN σ r
  have e2 : mean D.run (fun w => ∑ j, ind (2 ^ (-H) < (D.piece w.σ j (w.x j)).toReal)) ≤ .ofReal (n * ε) := by
    rw [mean_sum]
    refine (sum_le_sum (g := fun _ => .ofReal ε) fun j _ => ?_).trans ?_
    · rw [← ofReal_chance]; exact ENNReal.ofReal_le_ofReal (hL j)
    · rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]; simp
  have e3 : mean D.run (fun w => ind (D.Short H w.σ (w.x, w.c))) ≤ n * (2 ^ 64)⁻¹ := by
    rw [D.mean_run]
    refine mean_le _ fun σ _ => ?_
    simp only [mean_const]
    exact D.short_le hA hP H σ
  have e4 : mean D.run g ≤ .ofReal (1 - (1 - π) ^ ((D.bits.toReal + 64) / net H n)) :=
    mean_concave D.run (fun w => (D.msg w.σ w.x w.c).length) ha hH hb
  have h5 : (1 - π) ^ ((D.bits.toReal + 64) / net H n) ≤ 1 := Real.rpow_le_one ha.1 ha.2 (by positivity)
  rw [mean_add, mean_add, mean_add] at key
  rw [chance_eq]
  refine ENNReal.toReal_le_of_le_ofReal (by unfold bound; positivity) (key.trans ?_)
  have e6 : ((2 : ℝ≥0∞) ^ 64)⁻¹ = .ofReal (1 / 2 ^ 64) := by
    rw [one_div, ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow zero_le_two]; simp
  calc _ ≤ ((2 : ℝ≥0∞) ^ 64)⁻¹ + (ENNReal.ofReal (n * ε) + n * ((2 : ℝ≥0∞) ^ 64)⁻¹ +
        ENNReal.ofReal (1 - (1 - π) ^ ((D.bits.toReal + 64) / net H n))) := by
        gcongr
    _ = _ := by
        rw [e6, ← ENNReal.ofReal_natCast n, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_add hε (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by linarith), ← ENNReal.ofReal_add (by positivity) (by
            have : 0 ≤ (n : ℝ) * (1 / 2 ^ 64) := by positivity
            linarith)]
        congr 1; unfold bound; ring

end LowerBounds.LocalRounds
