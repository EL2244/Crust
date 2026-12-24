import LowerBounds.Rounds.Proof.FreshRows
/-! The birthday bound and the level of ML-DSA-65 on the whole oracle. -/
noncomputable section
namespace LowerBounds.Rounds
open Classical Function Finset LowerBounds.Oracle

theorem fresh_birthday_proof : FreshBirthday := by
  intro Ω S V M W Y C Z Cl _ _ _ _ _ _ _ _ _ Q K L m m' A Λ T lo hi hlo hB hK hm hξ
  constructor
  · intro ν π s H
    simp only [Whole.birthday, Tree.tr_bind, Tree.tr_map, Tree.tr_all, List.length_append, List.length_flatten,
      List.map_ofFn, List.sum_ofFn, comp_apply, Tree.tr, List.length_cons, List.length_nil]
    refine add_le_add ?_ (by simp)
    calc _ ≤ ∑ _i : Fin m, L := sum_le_sum fun i _ => Λ.calls s _ _
      _ = m * L := by simp
  have hP : (0 : ℝ) < Fintype.card Cl := by exact_mod_cast Fintype.card_pos
  have hKr : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hmr : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have v₀ : V := A.view ((A.setup (Classical.arbitrary Ω)).run fun _ => Classical.arbitrary Y)
  have hhi := (hB v₀).hi_nonneg
  have hlh : lo ≤ hi := let c := (A.fmt v₀).chal (Classical.arbitrary Y); (hB v₀ c).1.trans (hB v₀ c).2
  set r : ℝ := 1 - m * K * hi / Fintype.card Cl with hr
  have hr0 : 0 ≤ r := by rw [hr, sub_nonneg, div_le_one hP]; exact hξ
  have hr1 : r ≤ 1 := by rw [hr]; exact sub_le_self _ (by positivity)
  set c : ℝ := lo / hi * (1 - r ^ m') / K with hc
  have a0 : 0 ≤ lo / hi := div_nonneg hlo hhi
  have a1 : lo / hi ≤ 1 := div_le_one_of_le₀ hlh hhi
  have b0 : 0 ≤ 1 - r ^ m' := sub_nonneg.2 (pow_le_one₀ hr0 hr1)
  have b1 : 1 - r ^ m' ≤ 1 := sub_le_self _ (pow_nonneg hr0 _)
  have c0 : 0 ≤ c := by positivity
  have c1 : c ≤ 1 := div_le_one_of_le₀ ((mul_le_one₀ a1 b0 b1).trans hKr) (by linarith)
  set o : ℝ := (m - 1) * K * L * hi / 2 with ho
  have o0 : 0 ≤ o := by have : (0 : ℝ) ≤ m - 1 := by linarith
                        positivity
  let p : (Fin m ⊕ Fin m' → M) → ℝ := fun ν => avg fun i : Fin m => ends (Λ.loc ν) T.loc (ν (.inl i))
  let bad : (Fin m ⊕ Fin m' → M) → ℝ := fun ν => avg fun ω => avg fun H : M → W → Y => avg fun H' : M → W → Y =>
    ind (Bad Λ ν ω H H')
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have each : ∀ ν : Fin m ⊕ Fin m' → M, c * (p ν - o) - bad ν - ind (¬Injective ν) ≤
      avg fun x : (Fin m' → Cl) × Ω × (M → W → Y) => ind (A.Wins (Whole.birthday Λ T ν x.1) x.2.1 x.2.2) := by
    intro ν
    have bad0 : 0 ≤ bad ν := avg_nonneg fun _ => avg_nonneg fun _ => avg_nonneg fun _ => ind_nonneg
    by_cases hν : Injective ν
    swap
    · have : p ν ≤ 1 := avg_le fun i => ends_le_one _ _ _
      rw [ind_pos hν]
      refine le_trans ?_ (avg_nonneg fun _ => ind_nonneg)
      nlinarith
    rw [ind_neg (not_not.2 hν), sub_zero]
    have h := (birthday_proof _ _ M W Y C Z Cl (A.loc ν) K L m m' (Λ.loc ν) T.loc (ν ∘ .inl) (ν ∘ .inr) lo hi (p ν)
      (by rw [Sum.elim_comp_inl_inr]; exact hν) hlo (fun v => hB v.1) hK hm hξ
      (by simp only [p, avg, Fintype.card_fin, comp_apply]; rw [mul_div_cancel₀ _ (by linarith)])).2
    have e : c * (p ν - o) = lo / hi * (1 - r ^ m') * (p ν - o) / K := by rw [hc]; ring
    rw [e, sub_le_iff_le_add]
    refine h.trans ?_
    rw [success, pr_eq, avg_prod, avg_prod (α := Fin m' → Cl), ← avg_const (α := Fin m' → Cl) (bad ν), ← avg_add]
    refine avg_mono fun π => ?_
    rw [avg_prod, avg_prod (α := Ω), avg_prod (α := Ω), ← avg_add]
    refine avg_mono fun ω => ?_
    rw [avg_mix ν fun H => ind (A.Wins (Whole.birthday Λ T ν π) ω H), ← avg_add]
    refine avg_mono fun H => ?_
    rw [← avg_add]
    exact avg_mono fun H' => ind_le_add fun hw hb => wins_of_loc Λ T ν π ω H H' hb hw
  have hp : Whole.ends Λ T - (m + m' + 1) * Q / Fintype.card M ≤ avg p := by
    simp only [p]
    rw [avg_comm]
    exact le_avg fun i => ends_loc Λ T i
  have hb : avg bad ≤ (m + m') * (Q + m * L) / Fintype.card M := by
    simp only [bad]
    rw [avg_comm]
    refine avg_le fun ω => ?_
    rw [avg_comm]
    refine avg_le fun H => ?_
    rw [avg_comm]
    exact avg_le fun H' => bad_le Λ ω H H'
  have hcol := collide_le (M := M) (ι := Fin m ⊕ Fin m')
  simp only [Fintype.card_sum, Fintype.card_fin, Nat.cast_add] at hcol
  have := avg_mono each
  simp only [avg_sub, avg_mul_left, avg_const] at this
  rw [Whole.success, pr_eq, avg_prod]
  refine le_trans ?_ this
  have e1 : lo / hi * (1 - r ^ m') * (Whole.ends Λ T - (m + m' + 1) * Q / Fintype.card M - o) / K =
      c * (Whole.ends Λ T - (m + m' + 1) * Q / Fintype.card M - o) := by rw [hc]; ring
  have e2 : ((m : ℝ) + m') * (m + m' + Q + m * L) / Fintype.card M =
      (m + m') * (Q + m * L) / Fintype.card M + (m + m') * (m + m') / Fintype.card M := by ring
  rw [e1, e2]
  linarith [mul_le_mul_of_nonneg_left (sub_le_sub_right hp o) c0]

theorem le_of_sq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b :=
  (pow_le_pow_iff_left₀ ha hb two_ne_zero).1 h

set_option exponentiation.threshold 600 in
/-- The arithmetic of the level: the terms over `|M|` are lost in the room between $2^{225.35}$ and $2^{225.4}$. -/
theorem fresh_arith {K L P B N p Q m₀ m e s b : ℝ} {n : ℕ} (hK : 1 ≤ K) (hKL : K ≤ L) (hP : 1 ≤ P) (hp : 0 < p)
    (he : p ≤ e) (he1 : e ≤ 1) (hQ0 : 0 ≤ Q) (hQ : Q ≤ 2 ^ 100) (hN : 2 ^ 512 ≤ N) (hB : 2 ^ 225 ≤ B) (h0 : 0 < m₀)
    (hsq : m₀ ^ 2 * (K * L) = P * B) (h1 : m₀ ≤ m) (h2 : m < m₀ + 1) (h3 : P * B / (m * K) ≤ n)
    (h4 : n < P * B / (m * K) + 1) (hbits : K * L * P / p ^ 2 ≤ b) (hb : b ≤ 2 ^ 156)
    (hup : 16 * b * B < (0.985 * 2 ^ 192) ^ 2)
    (hs : (1 - 1 / 1000) / B / ((1 + 1 / 1000) / B) * (1 - (1 - m * K * ((1 + 1 / 1000) / B) / P) ^ n) *
      (e - (m + n + 1) * Q / N - (m - 1) * K * L * ((1 + 1 / 1000) / B) / 2) / K -
      (m + n) * (m + n + Q + m * L) / N ≤ s) : 2 * Q + m * L + n < 2 ^ 192 * s := by
  have hK0 : 0 < K := by linarith
  have hL1 : 1 ≤ L := hK.trans hKL
  have hL0 : 0 < L := by linarith
  have hB0 : 0 < B := lt_of_lt_of_le (by positivity) hB
  have hN0 : 0 < N := lt_of_lt_of_le (by positivity) hN
  have hm : 0 < m := h0.trans_le h1
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hΓ : 4 * (m₀ * K * L / p) < 0.985 * 2 ^ 192 := by
    refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
    calc (4 * (m₀ * K * L / p)) ^ 2 = 16 * (m₀ ^ 2 * (K * L) * (K * L) / p ^ 2) := by ring
      _ = 16 * (K * L * P / p ^ 2) * B := by rw [hsq]; ring
      _ ≤ 16 * b * B := by gcongr
      _ < _ := hup
  have hΓ' : m₀ * K * L ≤ 2 ^ 190 * p := by
    rw [← div_le_iff₀ hp]; linarith [show (0.985 : ℝ) * 2 ^ 192 ≤ 4 * 2 ^ 190 by norm_num]
  have hW : m₀ * L ≤ 2 ^ 190 := by
    have a : m₀ * L * 1 ≤ m₀ * L * K := mul_le_mul_of_nonneg_left hK (by positivity)
    have b : (2 : ℝ) ^ 190 * p ≤ 2 ^ 190 * 1 := mul_le_mul_of_nonneg_left (he.trans he1) (by positivity)
    linarith
  have hWlo : 2 ^ 112 ≤ m₀ * L := by
    refine le_of_sq (by positivity) (by positivity) ?_
    have a : m₀ ^ 2 * (K * L) ≤ m₀ ^ 2 * (L * L) := by gcongr
    have b : 1 * B ≤ P * B := by gcongr
    calc ((2 : ℝ) ^ 112) ^ 2 ≤ 2 ^ 225 := by norm_num
      _ ≤ (m₀ * L) ^ 2 := by nlinarith
  have hx : m₀ * K * L ≤ 0.3 * B * (0.999 * p) := by
    have : (2 : ℝ) ^ 190 ≤ 0.3 * 2 ^ 225 * 0.999 := by norm_num
    nlinarith
  have h13 := round_le hP hB0 (he.trans he1) h0 hsq (by nlinarith) h2
  have hcalls := calls_le (m' := n) hL0 h0 h1 h13 (by
    have : P * B / (m * K) = m₀ ^ 2 * L / m := by rw [← hsq]; field_simp
    linarith)
  have hmL : m ≤ m * L := by nlinarith
  have hC : 2 * Q + m * L + n ≤ 2 ^ 192 := by
    linarith [show 2 * (2 : ℝ) ^ 100 + (2.07 * 2 ^ 190 + 1) ≤ 2 ^ 192 by norm_num]
  have hplo : 1 / 2 ^ 78 ≤ p := by
    refine le_of_sq (by positivity) hp.le ?_
    have a : 1 ≤ K * L * P := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hK hL1) hP
    rw [div_le_iff₀ (by positivity)] at hbits
    have b : b * p ^ 2 ≤ 2 ^ 156 * p ^ 2 := by gcongr
    rw [div_pow, one_pow, div_le_iff₀ (by positivity)]
    linarith [show ((2 : ℝ) ^ 78) ^ 2 = 2 ^ 156 by norm_num, mul_comm (p ^ 2) ((2 : ℝ) ^ 156),
      congrArg (p ^ 2 * ·) (show ((2 : ℝ) ^ 78) ^ 2 = 2 ^ 156 by norm_num)]
  have e1 : (m + n + 1) * Q / N ≤ 0.001 * p := by
    calc (m + n + 1) * Q / N ≤ (2 ^ 192 + 1) * 2 ^ 100 / 2 ^ 512 := by gcongr; linarith
      _ ≤ 0.001 * (1 / 2 ^ 78) := by norm_num
      _ ≤ _ := by gcongr
  set Cc := 2 * Q + m * L + n with hCc
  have hC0 : 0 < Cc := by positivity
  have e2 : (m + n) * (m + n + Q + m * L) / N ≤ Cc * (1 / 2 ^ 319) := by
    calc (m + n) * (m + n + Q + m * L) / N ≤ Cc * (2 * 2 ^ 192) / 2 ^ 512 := by gcongr <;> linarith
      _ = _ := by rw [mul_div_assoc]; norm_num
  have hf : 0 ≤ (1 - 1 / 1000) / B / ((1 + 1 / 1000) / B) * (1 - (1 - m * K * ((1 + 1 / 1000) / B) / P) ^ n) := by
    have r1 := rate_le (θ := 1 / 1000) hK0 hB0 h0 le_rfl hsq hm h13 (le_trans (by norm_num) hWlo)
    refine mul_nonneg (by positivity) (sub_nonneg.2 (pow_le_one₀ ?_ (sub_le_self _ (by positivity))))
    rw [sub_nonneg, div_le_one (by linarith)]; exact r1
  have hc := cost_arith (Q := 2 * Q) (p := 0.999 * p) (s := s + Cc * (1 / 2 ^ 319)) hK0 hL0 hP hB0 (by positivity)
    (by linarith) (by norm_num) le_rfl (by positivity) h0 hsq h1 h2 h3 h4 hx
    (by linarith [show 1000 * (2 * (2 : ℝ) ^ 100 + 1) ≤ 2 ^ 112 by norm_num])
    (le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (show _ ≤ e - (m + n + 1) * Q / N - (m - 1) * K * L * ((1 + 1 / 1000) / B) / 2 by linarith) hf) hK0.le)
      (by linarith))
  have hg : 4 * (m₀ * K * L / (0.999 * p)) ≤ 0.99 * 2 ^ 192 := by
    have : m₀ * K * L / (0.999 * p) = m₀ * K * L / p / 0.999 := by field_simp
    rw [this, ← mul_div_assoc, div_le_iff₀ (by norm_num)]
    exact hΓ.le.trans (by norm_num)
  have hpos : 0 < s + Cc * (1 / 2 ^ 319) := by
    by_contra hn
    have := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 4 * (m₀ * K * L / (0.999 * p)) by positivity) (not_lt.1 hn)
    linarith
  have h5 := hc.trans (mul_le_mul_of_nonneg_right hg hpos.le)
  have h6 : (0.99 : ℝ) * 2 ^ 192 * (1 / 2 ^ 319) ≤ 0.001 := by norm_num
  have h7 := mul_le_mul_of_nonneg_left h6 hC0.le
  generalize (2 : ℝ) ^ 192 = a at *
  generalize (1 : ℝ) / 2 ^ 319 = d at *
  linarith

set_option exponentiation.threshold 6000 in
theorem room65 : 16 * (2 : ℝ) ^ (154.6 : ℝ) * ballSize 49 < (0.985 * 2 ^ 192) ^ 2 := by
  have := rpow_tenth_lt (e := 154.6) (x := 16 * 10 ^ 6 * ballSize 49) (y := 985 ^ 2 * 2 ^ 384) 1546 (by norm_num)
    (by positivity) (by
      have : 2 ^ 1546 * (16 * 10 ^ 6 * ballSize 49) ^ 10 < (985 ^ 2 * 2 ^ 384) ^ 10 := by
        rw [ball49]; decide +kernel
      exact_mod_cast this)
  have e : ((0.985 : ℝ) * 2 ^ 192) ^ 2 = 985 ^ 2 * 2 ^ 384 / 10 ^ 6 := by norm_num
  rw [e, lt_div_iff₀ (by positivity)]
  linarith

theorem fresh_level_of {Ω S V M W Y C Z Cl : Type} [Fintype Ω] [Nonempty Ω] [Fintype M] [Nonempty M] [Fintype W]
    [Fintype Y] [Nonempty Y] [Fintype Cl] [Nonempty Cl] {Q K L B : ℕ} {A : Whole Ω S V M W Y C Z Q} (Λ : A.Lister K L)
    (T : Convert V W C Z Cl) {p b : ℝ} (hB225 : (2 : ℝ) ^ 225 ≤ B) (hb : b ≤ 2 ^ 156)
    (hup : 16 * b * B < (0.985 * 2 ^ 192) ^ 2) (hM : (2 : ℝ) ^ 512 ≤ Fintype.card M)
    (hB : ∀ v, (A.fmt v).Balanced (0.999 / B) (1.001 / B)) (hK : 0 < K) (hKL : K ≤ L) (hQ : (Q : ℝ) ≤ 2 ^ 100)
    (hp : 0 < p) (he : p ≤ Whole.ends Λ T) (hbits : K * L * Fintype.card Cl / p ^ 2 ≤ b) :
    (2 * Q + requests K L (Fintype.card Cl) B * L + targets K L (Fintype.card Cl) B : ℝ) <
      2 ^ 192 * Whole.success Λ T (requests K L (Fintype.card Cl) B) (targets K L (Fintype.card Cl) B) := by
  have hKr : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hKL' : (K : ℝ) ≤ L := by exact_mod_cast hKL
  have hP1 : (1 : ℝ) ≤ Fintype.card Cl := by exact_mod_cast Fintype.card_pos
  have hBr : (0 : ℝ) < B := lt_of_lt_of_le (by positivity) hB225
  have hKLp : (0 : ℝ) < K * L := mul_pos (by linarith) (by linarith)
  obtain ⟨m₀, hm₀⟩ : ∃ m₀ : ℝ, m₀ = √(Fintype.card Cl * B / (K * L) : ℝ) := ⟨_, rfl⟩
  have h0 : 0 < m₀ := hm₀ ▸ Real.sqrt_pos.2 (by positivity)
  have hsq : m₀ ^ 2 * (K * L) = Fintype.card Cl * B := by
    rw [hm₀, Real.sq_sqrt (by positivity), div_mul_cancel₀ _ hKLp.ne']
  have h1 : m₀ ≤ requests K L (Fintype.card Cl) B := hm₀ ▸ Nat.le_ceil _
  have h2 : (requests K L (Fintype.card Cl) B : ℝ) < m₀ + 1 := hm₀ ▸ Nat.ceil_lt_add_one (Real.sqrt_nonneg _)
  have hmr := h0.trans_le h1
  have he1 : Whole.ends Λ T ≤ 1 := by rw [Whole.ends, pr_eq]; exact avg_le fun _ => ind_le_one
  have hp1 := he.trans he1
  have hWlo : 1000 ≤ m₀ * L := by
    refine le_of_sq (by positivity) (by positivity) ?_
    have a : m₀ ^ 2 * (K * L) ≤ m₀ ^ 2 * (L * L) := by gcongr
    have b : 1 * (B : ℝ) ≤ Fintype.card Cl * B := by gcongr
    calc (1000 : ℝ) ^ 2 ≤ 2 ^ 225 := by norm_num
      _ ≤ (m₀ * L) ^ 2 := by nlinarith
  have hx : m₀ * K * L ≤ 0.3 * B * p := by
    refine le_of_sq (by positivity) (by positivity) ?_
    rw [div_le_iff₀ (by positivity)] at hbits
    have a : b * p ^ 2 ≤ 0.09 * B * p ^ 2 := by
      gcongr
      linarith [show (2 : ℝ) ^ 156 ≤ 0.09 * 2 ^ 225 by norm_num]
    calc (m₀ * K * L : ℝ) ^ 2 = m₀ ^ 2 * (K * L) * (K * L) := by ring
      _ = (K : ℝ) * L * Fintype.card Cl * B := by rw [hsq]; ring
      _ ≤ (0.09 : ℝ) * B * p ^ 2 * B := mul_le_mul_of_nonneg_right (hbits.trans a) hBr.le
      _ = _ := by ring
  have hξ := rate_le (θ := 1 / 1000) (by linarith) hBr h0 le_rfl hsq hmr (round_le hP1 hBr hp1 h0 hsq hx h2) hWlo
  exact fresh_arith hKr hKL' hP1 hp he he1 (Nat.cast_nonneg _) hQ hM hB225 h0 hsq h1 h2 (Nat.le_ceil _)
    (Nat.ceil_lt_add_one (by positivity)) hbits hb hup
    (fresh_birthday_proof Ω S V M W Y C Z Cl Q K L _ _ A Λ T _ _ (by positivity)
      (fun v => by convert hB v using 2 <;> norm_num) hK (by exact_mod_cast hmr) hξ).2

set_option exponentiation.threshold 600 in
theorem fresh_level65_proof : FreshLevel65 := by
  intro Ω S V M W Y C Z Cl _ _ _ _ _ _ _ _ _ Q K L A Λ T p P B m m' hM hB hK hKL hQ hp he hbits
  have h225 : 2 ^ 225 ≤ ballSize 49 := by rw [ball49]; decide +kernel
  refine fresh_level_of Λ T (by exact_mod_cast h225) ?_ room65 (by exact_mod_cast hM) hB hK hKL
    (by exact_mod_cast hQ) hp he hbits
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)

end LowerBounds.Rounds
