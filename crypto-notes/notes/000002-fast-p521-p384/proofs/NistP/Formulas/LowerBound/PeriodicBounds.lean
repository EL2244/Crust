import NistP.Formulas.LowerBound.PeriodicShape

/-!
# Periodic programs: the bounds, for abstract points
-/
namespace NistP.LowerBound

open Function

variable {k F : Type*} [Field k] [Field F] [Algebra k F] {σ : F →ₐ[k] F} {ι : Type*}

theorem Places.not_mem_of_preimage (E : Places σ) {S : Set E.P} (hS : S.Finite) (h : ∀ Q, E.dbl Q ∈ S → Q ∈ S)
    (Q : E.P) : Q ∉ S := by
  classical
  have fin : (support fun Q => if Q ∈ S then (1 : ℝ) else 0).Finite := hS.subset fun Q hQ => by simpa using hQ
  have a := finsum_comp_of_fiber E.card_fiber fin
  have b := finsum_le_finsum_of_finite (finite_preimage_of_fiber E.card_fiber fin) fin fun Q => by
    by_cases h₁ : E.dbl Q ∈ S
    · simp [h₁, h Q h₁]
    · simp only [h₁, ite_false]; positivity
  have := finsum_eq_zero_of_nonneg fin (fun Q => by positivity) (by linarith) Q
  simpa using this

namespace Run
variable (R : Run σ ι) (E : Places σ)

theorem ord_iterate (m : ℕ) : ∃ γ : E.P → ℤ, ∀ j Q,
    E.ord Q (R.val (sh^[m] j)) = E.ord (E.dbl^[m] Q) (R.val j) + R.wt j * γ Q := by
  induction m with
  | zero => exact ⟨0, by simp⟩
  | succ m ih =>
    obtain ⟨γ, h⟩ := ih
    refine ⟨fun Q => γ (E.dbl Q) + R.D ^ m * E.ord Q R.ψ, fun j Q => ?_⟩
    have := R.o_sh E (sh^[m] j) Q
    rw [o, o, h, wt_iterate] at this
    rw [iterate_succ_apply', iterate_succ_apply]
    have : E.ord Q (R.val (sh (sh^[m] j)))
      = E.ord (E.dbl^[m] (E.dbl Q)) (R.val j) + R.wt j * γ (E.dbl Q) + (R.D ^ m * R.wt j : ℕ) * E.ord Q R.ψ := by
      exact_mod_cast this
    rw [this]; push_cast; ring

theorem exists_wt_eq {d : ℕ} {f : F} (hf : f ∈ R.level d) (h0 : f ≠ 0) : ∃ j, R.wt j = d := by
  by_contra h
  push Not at h
  rw [level, Set.eq_empty_of_forall_notMem (s := {j | R.wt j = d}) h] at hf
  exact h0 (by simpa using hf)

/-- If all values of a weight have the same zeros and poles, so has every combination of them. -/
theorem ord_eq_of_mem_level {f : F} {j : ι × ℕ} (hf : f ∈ R.level (R.wt j)) (h0 : f ≠ 0)
    (h : ∀ l, R.wt l = R.wt j → ∀ Q, R.o E l Q = R.o E j Q) (Q : E.P) : E.ord Q f = E.ord Q (R.val j) := by
  have := finsum_eq_zero_of_nonneg (g := fun Q => (E.ord Q f : ℝ) - R.o E j Q)
    (((finite_cast E h0).union (R.finite_o E j)).subset (support_sub _ _))
    (fun Q => by
      obtain ⟨_, ⟨l, hl, rfl⟩, le⟩ := E.exists_le_of_mem_span Q hf h0
      rw [← h l hl Q, o, sub_nonneg]
      exact_mod_cast le)
    (by rw [finsum_sub_distrib (finite_cast E h0) (R.finite_o E j), finsum_cast E h0, finsum_o, sub_zero]) Q
  rw [o, sub_eq_zero] at this
  exact_mod_cast this

/-- A state that holds a function of weight two with a zero of odd order says something of the point. -/
theorem moves_of_odd {x : F} (hx : x ∈ R.level 2) (h0 : x ≠ 0) {Q₀ : E.P} (h₁ : Odd (E.ord Q₀ x)) :
    ∃ j l Q, R.wt l * R.o E j Q ≠ R.wt j * R.o E l Q := by
  by_contra h
  push Not at h
  obtain ⟨j, hj⟩ := R.exists_wt_eq hx h0
  have e := R.ord_eq_of_mem_level E (hj ▸ hx) h0 fun l hl Q => by
    have := h l j Q
    rw [hl] at this
    exact mul_left_cancel₀ (by exact_mod_cast (R.wt_pos j).ne') this
  refine E.not_mem_of_preimage (S := {Q | Odd (E.ord Q x)}) ((E.finite h0).subset fun Q hQ h0 => ?_)
    (fun Q hQ => ?_) Q₀ h₁
  · simp [show E.ord Q x = 0 from h0] at hQ
  · have a := h (sh j) j Q
    rw [o_sh, wt_sh, hj, o, o, ← e, ← e] at a
    have a' : E.ord (E.dbl Q) x + 2 * E.ord Q R.ψ = R.D * E.ord Q x := by
      have : (E.ord (E.dbl Q) x : ℝ) + 2 * E.ord Q R.ψ = R.D * E.ord Q x := by push_cast at a; linarith
      exact_mod_cast this
    exact (Int.odd_mul.1 (a' ▸ hQ.add_even (even_two_mul _))).2

namespace Sorted
variable {R E} [Fintype ι] (Z : R.Sorted) (hm : ∃ j l Q, R.wt l * R.o E j Q ≠ R.wt j * R.o E l Q)
  (hn : Fintype.card ι = 4) (hs : ∀ c, Z.W c < Z.W (c + 1)) {c : ℕ} (hc : 2 * Z.W (c + 1) = 3 * Z.W c)
  {κ : k} (hsq : Z.V (c + 2) = κ • Z.V c ^ 2)
include Z hm hn hs hc hsq

/-- The double of a zero of `X` is a zero of the same order. -/
theorem O_dbl {Q : E.P} (h : 0 < Z.O E (Z.u c) Q) : Z.O E (Z.u c) (E.dbl Q) = Z.O E (Z.u c) Q := by
  obtain ⟨α, β, -, -, -, hβ, -, x, -⟩ := Z.shape hm hn hs hc hsq
  have n := Z.V_ne
  have hc' : (2 : ℝ) * Z.W (c + 1) = 3 * Z.W c := by exact_mod_cast hc
  have m := congrArg (Z.μ E Q * ·) hc'
  have u₀ := Z.ord_V (E := E) c Q
  have u₁ := Z.ord_V (E := E) (c + 1) Q
  have u₄ := Z.ord_V (E := E) (c + 4) Q
  rw [Z.coprime hm hn hs h] at u₁
  have lt : 2 * E.ord Q (Z.V (c + 1)) < 3 * E.ord Q (Z.V c) := by
    have : (2 : ℝ) * E.ord Q (Z.V (c + 1)) < 3 * E.ord Q (Z.V c) := by linarith
    exact_mod_cast this
  have y := E.ord_smul Q hβ (pow_ne_zero 2 (n (c + 1)))
  obtain ⟨ne, e⟩ := E.ord_add_of_lt Q (g := α • Z.V c ^ 3) (smul_ne_zero hβ (pow_ne_zero 2 (n (c + 1)))) fun h => by
    rw [y, E.ord_smul Q (left_ne_zero_of_smul h) (pow_ne_zero _ (n _)), E.ord_pow Q (n _), E.ord_pow Q (n _)]
    exact lt
  rw [x, add_comm, E.ord_mul Q (n _) ne, e, y, E.ord_pow Q (n _), Z.W_add_mul hm hn c 1,
    Z.O_add hm hn c 1, iterate_one] at u₄
  push_cast at u₄
  linarith

/-- The poles of `Y² / X³` have orders divisible by three. -/
theorem exists_O_eq_int (Q : E.P) : ∃ m : ℤ, Z.O E (Z.u c) Q = m := by
  by_contra h
  refine E.not_mem_of_preimage (S := {Q | ¬∃ m : ℤ, Z.O E (Z.u c) Q = m})
    ((Z.finite_O E (Z.u c)).subset fun Q hQ h0 => hQ ⟨0, by simpa using h0⟩) (fun Q hQ => ?_) Q h
  rcases (Z.O_nonneg E (Z.u c) Q).eq_or_lt with e | p
  · have u₀ := Z.ord_V (E := E) c Q
    have u₄ := Z.ord_V (E := E) (c + 4) Q
    rw [Z.W_add_mul hm hn c 1, Z.O_add hm hn c 1, iterate_one] at u₄
    refine absurd ⟨E.ord Q (Z.V (c + 4)) - 4 * E.ord Q (Z.V c), ?_⟩ hQ
    push_cast at u₄ ⊢
    linarith
  · rwa [Set.mem_ofPred_eq, Z.O_dbl hm hn hs hc hsq p] at hQ

theorem odd_dbl {Q : E.P} (h : Odd (E.ord Q (Z.V c))) : Odd (E.ord (E.dbl Q) (Z.V c)) := by
  have hc' : (2 : ℝ) * Z.W (c + 1) = 3 * Z.W c := by exact_mod_cast hc
  obtain ⟨m, hm'⟩ := Z.exists_O_eq_int hm hn hs hc hsq Q
  have key : ∀ Q, 0 < Z.O E (Z.u c) Q → Z.O E (Z.u c) Q = m →
      2 * E.ord Q (Z.V (c + 1)) = 3 * (E.ord Q (Z.V c) - m) := fun Q p e => by
    have := congrArg (Z.μ E Q * ·) hc'
    have u₀ := Z.ord_V (E := E) c Q
    have u₁ := Z.ord_V (E := E) (c + 1) Q
    rw [Z.coprime hm hn hs p] at u₁
    have : (2 : ℝ) * E.ord Q (Z.V (c + 1)) = 3 * (E.ord Q (Z.V c) - m) := by linarith
    exact_mod_cast this
  have p : 0 < Z.O E (Z.u c) Q := by
    have le := not_lt.1 fun lt => Int.not_even_iff_odd.2 h (Z.even_ord hm hn hs hc hsq lt)
    have lt : 2 * E.ord Q (Z.V (c + 1)) < 3 * E.ord Q (Z.V c) := by
      have := Int.odd_iff.1 h
      omega
    have lt' : (2 : ℝ) * E.ord Q (Z.V (c + 1)) < 3 * E.ord Q (Z.V c) := by exact_mod_cast lt
    have := congrArg (Z.μ E Q * ·) hc'
    linarith [Z.ord_V (E := E) c Q, Z.ord_V (E := E) (c + 1) Q, Z.O_nonneg E (Z.u (c + 1)) Q]
  have d := Z.O_dbl hm hn hs hc hsq p
  have a := key Q p hm'
  have b := key (E.dbl Q) (d ▸ p) (d ▸ hm')
  have := Int.odd_iff.1 h
  exact Int.odd_iff.2 (by omega)

theorem exists_lattes : ∃ j l u, 2 * R.wt j = 3 * R.wt l ∧ u = R.val j ^ 2 / R.val l ^ 3 ∧ Transcendental k u ∧
    ∃ α β γ δ ε : k, β ≠ 0 ∧ γ ≠ 0 ∧
    γ * α ^ 2 - δ * α * β + ε * β ^ 2 ≠ 0 ∧
    σ u * (α • 1 + β • u) ^ 3 = (γ • u ^ 2 + δ • u + ε • 1) ^ 2 := by
  obtain ⟨α, β, γ, δ, ε, hβ, hγ, x, y⟩ := Z.shape hm hn hs hc hsq
  have n := Z.V_ne
  have hc' : (2 : ℝ) * Z.W (c + 1) = 3 * Z.W c := by exact_mod_cast hc
  have wa : (Z.W (c + 4) : ℝ) = 4 * Z.W c := by exact_mod_cast Z.W_add_mul hm hn c 1
  have wb : (Z.W (c + 5) : ℝ) = 4 * Z.W (c + 1) := by exact_mod_cast Z.W_add_mul hm hn (c + 1) 1
  refine ⟨Z.u (c + 1), Z.u c, Z.V (c + 1) ^ 2 / Z.V c ^ 3, hc, rfl, ?_, α, β, γ, δ, ε, hβ, hγ, fun h0 => ?_, ?_⟩
  · obtain ⟨Q, hQ⟩ := Z.exists_O_pos hm (Z.u c)
    refine E.transcendental_of_ord Q (div_ne_zero (pow_ne_zero _ (n _)) (pow_ne_zero _ (n _))) fun h => ?_
    rw [E.ord_div Q (pow_ne_zero _ (n _)) (pow_ne_zero _ (n _)), E.ord_pow Q (n _), E.ord_pow Q (n _)] at h
    have h' := congrArg (Int.cast (R := ℝ)) h
    push_cast at h'
    rw [ord_V, ord_V, Z.coprime hm hn hs hQ] at h'
    have := congrArg (Z.μ E Q * ·) hc'
    linarith
  · have e : β ^ 2 • (Z.V (c + 5) * Z.V c)
        = Z.V (c + 4) * ((β * γ) • Z.V (c + 1) ^ 2 + (β * δ - α * γ) • Z.V c ^ 3) := by
      have h0' := congrArg (algebraMap k F) h0
      rw [x, y]
      simp only [Algebra.smul_def, map_add, map_sub, map_mul, map_pow, map_zero] at h0' ⊢
      linear_combination Z.V c ^ 7 * h0'
    have ne : (β * γ) • Z.V (c + 1) ^ 2 + (β * δ - α * γ) • Z.V c ^ 3 ≠ 0 :=
      right_ne_zero_of_mul (e ▸ smul_ne_zero (pow_ne_zero 2 hβ) (mul_ne_zero (n _) (n _)))
    obtain ⟨Q, hQ⟩ : ∃ Q, Z.O E (Z.u c) Q < Z.O E (Z.u (c + 4)) Q := by
      by_contra h
      push Not at h
      have := finsum_le_finsum_of_finite (Z.finite_O E _) (Z.finite_O E _) h
      rw [finsum_O, finsum_O] at this
      change (Z.W (c + 4) : ℝ) * _ ≤ Z.W c * _ at this
      nlinarith [Z.finsum_μ_neg hm, Z.W_pos c]
    have e' := congrArg (fun f => (E.ord Q f : ℝ)) e
    have l := E.min_le_ord Q ne
    simp only [E.ord_smul Q (pow_ne_zero 2 hβ) (mul_ne_zero (n _) (n _)), E.ord_mul Q (n _) (n _),
      E.ord_mul Q (n _) ne, Int.cast_add, ord_V] at e'
    rw [E.ord_pow Q (n _), E.ord_pow Q (n _)] at l
    have p₀ := Z.O_nonneg E (Z.u c) Q
    have p₁ := Z.O_nonneg E (Z.u (c + 1)) Q
    have z : Z.O E (Z.u (c + 5)) Q = 0 := Z.coprime hm hn hs (p₀.trans_lt hQ)
    have m := congrArg (Z.μ E Q * ·) hc'
    have u₀ := Z.ord_V (E := E) c Q
    have u₁ := Z.ord_V (E := E) (c + 1) Q
    rw [z, wa, wb] at e'
    rcases min_le_iff.1 l with l | l
    · have l' := (Int.cast_le (R := ℝ)).2 l
      push_cast at l'
      linarith
    · have l' := (Int.cast_le (R := ℝ)).2 l
      push_cast at l'
      linarith
  · have ψ := R.ψ_ne (Z.u 0)
    have := n c
    have s := (map_ne_zero σ).2 (n c)
    have a : σ (Z.V (c + 1) ^ 2 / Z.V c ^ 3) = Z.V (c + 5) ^ 2 / Z.V (c + 4) ^ 3 := by
      rw [Z.V_add_four hm hn c, Z.V_add_four hm hn (c + 1), mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm _ 2, hc,
        mul_comm _ 3, map_div₀, map_pow, map_pow]
      field_simp
    have b : α • 1 + β • (Z.V (c + 1) ^ 2 / Z.V c ^ 3) = Z.V (c + 4) / Z.V c ^ 4 := by
      rw [x]; simp only [Algebra.smul_def]; field_simp
    have d : γ • (Z.V (c + 1) ^ 2 / Z.V c ^ 3) ^ 2 + δ • (Z.V (c + 1) ^ 2 / Z.V c ^ 3) + ε • 1
        = Z.V (c + 5) / Z.V c ^ 6 := by
      rw [y]; simp only [Algebra.smul_def]; field_simp
    have := n (c + 4)
    rw [a, b, d]
    field_simp

end Sorted

variable {R E} [Fintype ι] (hR : R.Computes)
include hR

theorem four_le_card (hm : ∃ j l Q, R.wt l * R.o E j Q ≠ R.wt j * R.o E l Q) :
    4 ≤ R.D ∧ 4 * R.D ≤ 2 ^ Fintype.card ι ∧ 4 ≤ Fintype.card ι := by
  have : Nonempty ι := let ⟨j, _⟩ := hm; ⟨j.1⟩
  obtain ⟨Z⟩ := R.nonempty_sorted hR
  have a := Z.four_le hm
  have b := Z.four_mul_le hm
  exact ⟨a, b, (Nat.pow_le_pow_iff_right one_lt_two).1 (by omega)⟩

theorem exists_lattes_of_four (hm : ∃ j l Q, R.wt l * R.o E j Q ≠ R.wt j * R.o E l Q) (hq : NoQuadratic σ)
    (hn : Fintype.card ι = 4) : ∃ j l u, 2 * R.wt j = 3 * R.wt l ∧ u = R.val j ^ 2 / R.val l ^ 3 ∧
      Transcendental k u ∧ ∃ α β γ δ ε : k, β ≠ 0 ∧ γ ≠ 0 ∧
      γ * α ^ 2 - δ * α * β + ε * β ^ 2 ≠ 0 ∧
      σ u * (α • 1 + β • u) ^ 3 = (γ • u ^ 2 + δ • u + ε • 1) ^ 2 := by
  have : Nonempty ι := let ⟨j, _⟩ := hm; ⟨j.1⟩
  obtain ⟨Z⟩ := R.nonempty_sorted hR
  have hs := Z.lt_of_noQuadratic hm hn hq
  obtain ⟨c, hc⟩ := Z.exists_ratio hm hn hs
  have hc₂ := Z.ratio_add_two hm hn hc
  rcases Z.sq_or_sq hm hn hs hc with ⟨κ, h⟩ | ⟨κ, h⟩
  exacts [Z.exists_lattes hm hn hs hc₂ h, Z.exists_lattes hm hn hs (Z.ratio_add_two hm hn hc₂) h]

theorem five_le_card {x : F} (hx : x ∈ R.level 2) (h0 : x ≠ 0) {Q₀ : E.P} (h₁ : Odd (E.ord Q₀ x))
    (h₂ : Even (E.ord (E.dbl Q₀) x)) (h : R.ψ ∈ R.level (R.D - 1) ∨ NoQuadratic σ) : 5 ≤ Fintype.card ι := by
  have hm := R.moves_of_odd E hx h0 h₁
  refine lt_of_le_of_ne (four_le_card hR hm).2.2 fun hn => ?_
  have hn := hn.symm
  obtain ⟨j, hj⟩ := R.exists_wt_eq hx h0
  have : Nonempty ι := ⟨j.1⟩
  obtain ⟨Z⟩ := R.nonempty_sorted hR
  have three : ∀ {s z}, 3 ∣ 2 ^ s * z ↔ 3 ∣ z := fun {s z} =>
    Nat.Coprime.dvd_mul_left (Nat.Coprime.pow_right s (by norm_num))
  have hs : ∀ c, Z.W c < Z.W (c + 1) := by
    rcases h with h | h
    swap
    · exact Z.lt_of_noQuadratic hm hn h
    intro c
    refine lt_of_le_of_ne (Z.W_mono c.le_succ) fun e => ?_
    obtain ⟨l, hl⟩ := R.exists_wt_eq h (R.ψ_ne j)
    obtain ⟨s, t, z, hz, e₁⟩ := Z.wt_form hm hn j
    obtain ⟨s', t', z', hz', e₂⟩ := Z.wt_form hm hn l
    have a : ¬3 ∣ z := by rw [← three (s := t), ← e₁, three, hj]; norm_num
    have b : 3 ∣ z' := by rw [← three (s := t'), ← e₂, three, hl, Z.D_eq hm hn]
    have f := fun c => Z.W_add_two_mul hm hn (c % 2) (c / 2)
    simp only [Nat.mod_add_div] at f
    have d : 3 ∣ Z.W (c % 2) ↔ 3 ∣ Z.W ((c + 1) % 2) := by rw [← three, ← f c, e, f (c + 1), three]
    have d' : 3 ∣ Z.W 0 ↔ 3 ∣ Z.W 1 := by
      rcases Nat.mod_two_eq_zero_or_one c with h | h <;> rw [Nat.add_mod, h] at d
      exacts [d, d.symm]
    rcases hz with rfl | rfl <;> rcases hz' with rfl | rfl <;> tauto
  have ex := R.ord_eq_of_mem_level E (hj ▸ hx) h0 fun l hl Q => by rw [Z.wt_injective hm hn hs hl]
  obtain ⟨c₀, hc₀⟩ := Z.exists_ratio hm hn hs
  have up : ∀ i, 2 * Z.W (c₀ + 2 * i + 1) = 3 * Z.W (c₀ + 2 * i) := fun i => by
    induction i with
    | zero => exact hc₀
    | succ i ih => exact Z.ratio_add_two hm hn ih
  obtain ⟨c₁, hc₁⟩ := Z.exists_iterate_eq j le_rfl
  have pos : ∀ m, Z.u (c₁ + 4 * m) = sh^[m + Z.t] j := fun m => by rw [← hn, Z.u_add_mul, hc₁, iterate_add_apply]
  have hc : 2 * Z.W (c₁ + 4 * c₀ + 1) = 3 * Z.W (c₁ + 4 * c₀) := by
    obtain ⟨i, hi | hi⟩ := Nat.even_or_odd' (c₁ + 3 * c₀)
    · rw [show c₁ + 4 * c₀ = c₀ + 2 * i by omega]; exact up i
    · have := up i
      rw [show c₀ + 2 * i + 1 = c₁ + 4 * c₀ by omega, Sorted.W, pos, wt_iterate, Z.D_eq hm hn, hj] at this
      have d : 3 ∣ 2 ^ 1 * (2 ^ (2 * (c₀ + Z.t)) * 2) := ⟨_, by rw [← this, pow_mul]; norm_num⟩
      rw [three, three] at d
      norm_num at d
  obtain ⟨γ, hγ⟩ := R.ord_iterate E (c₀ + 1 + Z.t)
  have par : ∀ Q, E.ord Q (Z.V (c₁ + 4 * c₀ + 4)) = E.ord (E.dbl^[c₀ + 1 + Z.t] Q) x + 2 * γ Q := fun Q => by
    rw [ex, Sorted.V, show c₁ + 4 * c₀ + 4 = c₁ + 4 * (c₀ + 1) by ring, pos, hγ, hj]; rfl
  obtain ⟨Q, rfl⟩ := (surjective_of_fiber E.card_fiber).iterate (c₀ + 1 + Z.t) Q₀
  have odd : Odd (E.ord Q (Z.V (c₁ + 4 * c₀ + 4))) := par Q ▸ h₁.add_even (even_two_mul _)
  rcases Z.sq_or_sq hm hn hs hc with ⟨κ, h⟩ | ⟨κ, h⟩
  · rw [h, E.ord_smul Q (left_ne_zero_of_smul (h ▸ Z.V_ne _)) (pow_ne_zero _ (Z.V_ne _)),
      E.ord_pow Q (Z.V_ne _)] at odd
    exact Int.not_even_iff_odd.2 odd (even_two_mul _)
  · have := Z.odd_dbl hm hn hs (Z.ratio_add_two hm hn (Z.ratio_add_two hm hn hc)) h odd
    rw [par, ← iterate_succ_apply, iterate_succ_apply'] at this
    exact Int.not_even_iff_odd.2 this (h₂.add (even_two_mul _))

end Run
end NistP.LowerBound
