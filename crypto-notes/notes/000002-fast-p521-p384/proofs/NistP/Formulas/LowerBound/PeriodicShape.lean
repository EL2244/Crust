import NistP.Formulas.LowerBound.PeriodicWeights
import NistP.Formulas.LowerBound.PeriodicDescent

/-!
# Periodic programs with four values: the shape of the steps

If no two values have one weight, the weights are `2, 3, 4, 6` up to a factor, and the steps are those of the program for
`j = 0`: `B = κ X²`, `c = κ' Y² + l' X B`, `X' = κ₁ B² + l₁ c X`, `Y' = κ₁' c² + l₁' X' B`. If two values have one weight, the doubling
of their quotient is a composite of two quadratic maps.
-/
namespace NistP.LowerBound

open Function

theorem exists_two_mul_of_pow {s t d z : ℕ} (hd : d < z) (h : 2 ^ s * d = 2 ^ t * z) :
    ∃ p, 2 * (p + 1) * d = z := by
  have lt : t < s := by
    by_contra hle
    have := Nat.mul_lt_mul_of_le_of_lt (Nat.pow_le_pow_right two_pos (not_lt.1 hle)) hd (by positivity : 0 < 2 ^ t)
    omega
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt lt
  obtain ⟨p, hp⟩ : ∃ p, 2 ^ m = p + 1 := ⟨2 ^ m - 1, by have := Nat.one_le_two_pow (n := m); omega⟩
  refine ⟨p, Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ t) ?_⟩
  rw [← h, ← hp]; ring

theorem ratio_cases {d e p q z z' : ℕ} (hd : 0 < d) (he : 0 < e) (hz : z = d + e ∨ z = d + 2 * e)
    (hz' : z' = d + e ∨ z' = d + 2 * e) (hp : 2 * (p + 1) * d = z) (hq : 2 * (q + 1) * e = z') :
    d = e ∨ d = 2 * e := by
  rcases hz with rfl | rfl <;> rcases hz' with h | h <;> subst h
  · left; nlinarith [Nat.zero_le (p * d), Nat.zero_le (q * e)]
  · exfalso
    rcases q with _ | q
    · omega
    · nlinarith [Nat.zero_le (p * d), Nat.zero_le (q * e)]
  · exfalso
    have : d = (2 * q + 1) * e := by nlinarith
    subst this
    have : 2 * (2 * p * q + p + q) + 1 = 2 := Nat.eq_of_mul_eq_mul_right he (by nlinarith)
    omega
  · right
    rcases q with _ | q
    · omega
    · nlinarith [Nat.zero_le (p * d), Nat.zero_le (q * e)]

variable {k F : Type*} [Field k] [Field F] [Algebra k F] {σ : F →ₐ[k] F} {ι : Type*}

namespace Run.Sorted
variable {R : Run σ ι} {E : Places σ} [Fintype ι] (Z : R.Sorted)

/-- The values in the order of their weights. -/
def V (c : ℕ) : F := R.val (Z.u c)

theorem V_ne (c : ℕ) : Z.V c ≠ 0 := R.val_ne _

theorem ord_V (c : ℕ) (Q : E.P) : (E.ord Q (Z.V c) : ℝ) = Z.O E (Z.u c) Q + Z.μ E Q * Z.W c := by
  simp [O, o, V, W]

theorem exists_eq_u {j : ι × ℕ} {c : ℕ} (h : Z.W c ≤ R.wt j) : ∃ a, Z.u a = j :=
  (Z.early_or j).resolve_left (not_lt.2 ((Z.le_wt c).trans h))

variable (hm : ∃ j l Q, R.wt l * R.o E j Q ≠ R.wt j * R.o E l Q) (hn : Fintype.card ι = 4)
include Z hm hn

theorem V_add_four (c : ℕ) : Z.V (c + 4) = σ (Z.V c) * R.ψ ^ Z.W c := by
  rw [V, ← hn, Z.u_add, val_sh]; rfl

theorem W_add_two_mul (c m : ℕ) : Z.W (c + 2 * m) = 2 ^ m * Z.W c := by
  induction m with
  | zero => simp
  | succ m ih => rw [mul_add, mul_one, ← add_assoc, Z.W_add_two hm hn, ih]; ring

theorem wt_form (j : ι × ℕ) : ∃ s t z, (z = Z.W 0 ∨ z = Z.W 1) ∧ 2 ^ s * R.wt j = 2 ^ t * z := by
  obtain ⟨c, hc⟩ := Z.exists_iterate_eq j le_rfl
  have e := R.wt_iterate Z.t j
  rw [← hc, Z.D_eq hm hn] at e
  refine ⟨2 * Z.t, c / 2, Z.W (c % 2), by rcases Nat.mod_two_eq_zero_or_one c with h | h <;> simp [h], ?_⟩
  rw [← Z.W_add_two_mul hm hn, Nat.mod_add_div, W, e, pow_mul]
  norm_num

/-! ## Two values of one weight -/

theorem mem_span_of_eq {c : ℕ} (e : Z.W (c + 1) = Z.W c) {f : F} (hf : f ∈ R.products (Z.W (c + 2))) :
    ∃ p, f = quad (k := k) p (Z.V c) (Z.V (c + 1)) := by
  have two := Z.W_add_two hm hn
  have one : ∀ j, R.wt j = Z.W c → R.val j = Z.V c ∨ R.val j = Z.V (c + 1) := fun j hj => by
    obtain ⟨a, rfl⟩ := Z.exists_eq_u hj.ge
    have p := R.wt_pos (Z.u a)
    have l₁ : a < c + 2 := Z.W_mono.reflect_lt (by rw [two]; unfold W at *; omega)
    have l₂ : c + 1 < a + 2 := Z.W_mono.reflect_lt (by rw [two]; unfold W at *; omega)
    rcases (by omega : a = c ∨ a = c + 1) with rfl | rfl
    exacts [.inl rfl, .inr rfl]
  have le : ∀ j, R.wt j < Z.W (c + 2) → R.wt j ≤ Z.W c := fun j hj => by
    have := Finset.le_sup (f := R.wt) (Z.mem_S_of_lt hj)
    rwa [sup_S, e] at this
  have : f ∈ Submodule.span k {Z.V c ^ 2, Z.V c * Z.V (c + 1), Z.V (c + 1) ^ 2} := by
    refine Submodule.span_le.2 ?_ hf
    rintro _ ⟨a, b, h, rfl⟩
    have := R.wt_pos a
    have := R.wt_pos b
    have := le a (by omega)
    have := le b (by omega)
    have := two c
    refine Submodule.subset_span ?_
    rcases one a (by omega) with ha | ha <;> rcases one b (by omega) with hb | hb <;> rw [ha, hb] <;>
      simp [sq, mul_comm]
  obtain ⟨a, b, d, h⟩ := Submodule.mem_span_triple.1 this
  exact ⟨![a, b, d], h.symm⟩

theorem lt_of_noQuadratic (hq : NoQuadratic σ) (c : ℕ) : Z.W c < Z.W (c + 1) := by
  refine lt_of_le_of_ne (Z.W_mono c.le_succ) fun e => ?_
  have two := Z.W_add_two hm hn
  have e₁ : Z.W (c + 3) = Z.W (c + 2) := by rw [two (c + 1), two c, e]
  have e₂ : Z.W (c + 5) = Z.W (c + 4) := by rw [two (c + 3), two (c + 2), e₁]
  obtain ⟨p, hp⟩ := Z.mem_span_of_eq hm hn e.symm (Z.late (c + 2))
  obtain ⟨q, hq₁⟩ := Z.mem_span_of_eq hm hn e.symm (f := Z.V (c + 3)) (by rw [← e₁]; exact Z.late (c + 3))
  obtain ⟨p', hp'⟩ := Z.mem_span_of_eq hm hn e₁ (Z.late (c + 4))
  obtain ⟨q', hq'⟩ := Z.mem_span_of_eq hm hn e₁ (f := Z.V (c + 5)) (by rw [← e₂]; exact Z.late (c + 5))
  change Z.V (c + 2) = _ at hp
  change Z.V (c + 3) = _ at hq₁
  change Z.V (c + 4) = quad p' _ (Z.V (c + 3)) at hp'
  change Z.V (c + 5) = quad q' _ (Z.V (c + 3)) at hq'
  have n := Z.V_ne
  have ψ := R.ψ_ne (Z.u 0)
  obtain ⟨Q, hQ⟩ := (Z.of_eq hm hn e.symm).1
  have := hq.ord_eq_zero E (p := p) (q := q) (p' := p') (q' := q') (r := Z.V c / Z.V (c + 1))
    (ρ := Z.V (c + 2) / Z.V (c + 3)) (div_ne_zero (n _) (n _))
    (by rw [quad_div _ _ (n _), ← hq₁]; exact div_ne_zero (n _) (pow_ne_zero _ (n _)))
    (by rw [quad_div _ _ (n _), quad_div _ _ (n _), ← hq₁, ← hp]; have := n (c + 3); field_simp)
    (by rw [quad_div _ _ (n _), ← hq']; exact div_ne_zero (n _) (pow_ne_zero _ (n _)))
    (by
      have := (map_ne_zero σ).2 (n (c + 1))
      rw [quad_div _ _ (n _), quad_div _ _ (n _), ← hq', ← hp', Z.V_add_four hm hn c,
        Z.V_add_four hm hn (c + 1), ← e, map_div₀]
      field_simp) Q
  rw [E.ord_div Q (n _) (n _), sub_eq_zero] at this
  exact hQ (congrArg Int.cast this)

/-! ## All weights differ -/

variable (hs : ∀ c, Z.W c < Z.W (c + 1))
include hs

theorem wt_injective : Injective R.wt := fun j l h => by
  obtain ⟨a, ha⟩ := Z.exists_iterate_eq j le_rfl
  obtain ⟨b, hb⟩ := Z.exists_iterate_eq l le_rfl
  have : a = b := (strictMono_nat_of_lt_succ hs).injective (by rw [W, W, ha, hb, wt_iterate, wt_iterate, h])
  exact sh_injective.iterate _ (by rw [← ha, ← hb, this])

theorem coprime {c : ℕ} {Q : E.P} (h : 0 < Z.O E (Z.u c) Q) : Z.O E (Z.u (c + 1)) Q = 0 := by
  obtain ⟨Q', rfl⟩ := surjective_of_fiber E.card_fiber Q
  have a := Z.O_add hm hn c 1 Q'
  have b := Z.O_add hm hn (c + 1) 1 Q'
  rw [iterate_one] at a b
  rw [← b]
  exact (Z.of_lt hm hn (hs (c + 3)) (by rwa [← a] at h)).1

theorem step_form (c : ℕ) : ∃ κ : k, κ ≠ 0 ∧ (Z.V (c + 2) = κ • Z.V c ^ 2 ∨ ∃ l : k, l ≠ 0 ∧ ∃ j,
    R.wt j + Z.W (c + 1) = 2 * Z.W c ∧ Z.V (c + 2) = κ • Z.V c ^ 2 + l • (Z.V (c + 1) * R.val j)) := by
  have inj := Z.wt_injective hm hn hs
  have two := Z.W_add_two hm hn c
  have gen : ∀ a b, R.wt a + R.wt b = Z.W (c + 2) → R.wt b ≤ R.wt a →
      R.val a * R.val b = Z.V c ^ 2 ∨ R.wt b + Z.W (c + 1) = 2 * Z.W c ∧ R.val a = Z.V (c + 1) := by
    intro a b h le
    have := R.wt_pos b
    obtain ⟨i, rfl⟩ := Z.exists_eq_u (j := a) (c := c) (by omega)
    change Z.W i + _ = _ at h
    change _ ≤ Z.W i at le
    have l₁ : i < c + 2 := Z.W_mono.reflect_lt (by omega)
    have l₂ : c ≤ i := (strictMono_nat_of_lt_succ hs).le_iff_le.1 (by omega)
    rcases (by omega : i = c ∨ i = c + 1) with rfl | rfl
    · obtain rfl : b = Z.u i := inj (show _ = Z.W i by omega)
      exact .inl (sq _).symm
    · exact .inr ⟨by omega, rfl⟩
  by_cases hj : ∃ j, R.wt j + Z.W (c + 1) = 2 * Z.W c
  · obtain ⟨j, hj⟩ := hj
    have : Z.V (c + 2) ∈ Submodule.span k {Z.V c ^ 2, Z.V (c + 1) * R.val j} := by
      refine Submodule.span_le.2 ?_ (Z.late (c + 2))
      rintro _ ⟨a, b, h, rfl⟩
      refine Submodule.subset_span ?_
      rcases le_total (R.wt b) (R.wt a) with le | le
      · rcases gen a b h le with e | ⟨e, e'⟩
        · exact .inl e
        · exact .inr (by rw [e', inj (show R.wt b = R.wt j by omega)]; rfl)
      · rcases gen b a ((add_comm ..).trans h) le with e | ⟨e, e'⟩
        · exact .inl ((mul_comm ..).trans e)
        · exact .inr (by rw [e', inj (show R.wt a = R.wt j by omega), mul_comm]; rfl)
    obtain ⟨κ, l, h⟩ := Submodule.mem_span_pair.1 this
    refine ⟨κ, ?_, ?_⟩
    · rintro rfl
      rw [zero_smul, zero_add] at h
      have hl : l ≠ 0 := left_ne_zero_of_smul (h ▸ Z.V_ne _)
      obtain ⟨Q, hQ⟩ := Z.exists_O_pos hm (Z.u (c + 1))
      have a := Z.ord_V (E := E) (c + 2) Q
      rw [← h, E.ord_smul Q hl (mul_ne_zero (Z.V_ne _) (R.val_ne _)), E.ord_mul Q (Z.V_ne _) (R.val_ne _),
        Z.coprime hm hn hs hQ, two, ← hj] at a
      have b := Z.O_nonneg E j Q
      rw [O, o] at b
      push_cast at a
      linarith [Z.ord_V (E := E) (c + 1) Q]
    · by_cases hl : l = 0
      · exact .inl (by simpa [hl] using h.symm)
      · exact .inr ⟨l, hl, j, hj, h.symm⟩
  · have : Z.V (c + 2) ∈ Submodule.span k {Z.V c ^ 2} := by
      refine Submodule.span_le.2 ?_ (Z.late (c + 2))
      rintro _ ⟨a, b, h, rfl⟩
      refine Submodule.subset_span ?_
      rcases le_total (R.wt b) (R.wt a) with le | le
      · exact (gen a b h le).resolve_right fun e => hj ⟨_, e.1⟩
      · exact (mul_comm ..).trans ((gen b a ((add_comm ..).trans h) le).resolve_right fun e => hj ⟨_, e.1⟩)
    obtain ⟨κ, h⟩ := Submodule.mem_span_singleton.1 this
    exact ⟨κ, left_ne_zero_of_smul (h ▸ Z.V_ne _), .inl h.symm⟩

omit hs in
theorem O_of_sq {c : ℕ} {κ : k} (h : Z.V (c + 2) = κ • Z.V c ^ 2) (Q : E.P) :
    Z.O E (Z.u (c + 2)) Q = 2 * Z.O E (Z.u c) Q := by
  have a := Z.ord_V (E := E) (c + 2) Q
  rw [h, E.ord_smul Q (left_ne_zero_of_smul (h ▸ Z.V_ne _)) (pow_ne_zero _ (Z.V_ne _)), E.ord_pow Q (Z.V_ne _),
    Z.W_add_two hm hn] at a
  push_cast at a
  linarith [Z.ord_V (E := E) c Q]

omit hs in
/-- No class is the fourth power of itself. -/
theorem not_sq_sq {c : ℕ} {κ κ' : k} (h : Z.V (c + 2) = κ • Z.V c ^ 2) (h' : Z.V (c + 4) = κ' • Z.V (c + 2) ^ 2) :
    False := by
  obtain ⟨Q₀, h₀⟩ := Z.exists_O_pos hm (Z.u c)
  obtain ⟨Q, -, hQ⟩ := Set.exists_max_image _ (Z.O E (Z.u c)) (Z.finite_O E (Z.u c)) ⟨Q₀, h₀.ne'⟩
  have a := Z.O_add hm hn c 1 Q
  rw [iterate_one, Z.O_of_sq hm hn h', Z.O_of_sq hm hn h] at a
  have b := hQ Q₀ h₀.ne'
  by_cases hz : Z.O E (Z.u c) (E.dbl Q) = 0
  · linarith
  · linarith [hQ _ hz]

theorem exists_factor (c : ℕ) : ∃ i j, R.wt j + 2 ^ i * Z.W (c + 1) = 2 ^ i * (2 * Z.W c) := by
  obtain ⟨κ, -, h | ⟨_, -, j, hj, -⟩⟩ := Z.step_form hm hn hs c
  swap
  · exact ⟨0, j, by simpa using hj⟩
  obtain ⟨κ', -, h' | ⟨_, -, j, hj, -⟩⟩ := Z.step_form hm hn hs (c + 2)
  · exact (Z.not_sq_sq hm hn h h').elim
  · exact ⟨1, j, by rw [Z.W_add_two hm hn (c + 1), Z.W_add_two hm hn c] at hj; omega⟩

theorem exists_ratio : ∃ c, 2 * Z.W (c + 1) = 3 * Z.W c := by
  have two := Z.W_add_two hm hn 0
  obtain ⟨e, he⟩ := Nat.exists_eq_add_of_lt (hs 0)
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt (hs 1)
  obtain ⟨i, j, h⟩ := Z.exists_factor hm hn hs 0
  obtain ⟨i', j', h'⟩ := Z.exists_factor hm hn hs 1
  obtain ⟨s, t, z, hz, e₁⟩ := Z.wt_form hm hn j
  obtain ⟨s', t', z', hz', e₂⟩ := Z.wt_form hm hn j'
  simp only [zero_add, Nat.reduceAdd] at *
  have a : Z.W 0 = (d + 1) + (e + 1) := by omega
  have b : Z.W 1 = (d + 1) + 2 * (e + 1) := by omega
  have w : R.wt j = 2 ^ i * (d + 1) := by rw [a, b] at h; nlinarith
  have w' : R.wt j' = 2 ^ (i' + 1) * (e + 1) := by rw [two, a, b] at h'; rw [pow_succ]; nlinarith
  rw [w, ← mul_assoc, ← pow_add] at e₁
  rw [w', ← mul_assoc, ← pow_add] at e₂
  obtain ⟨p, hp⟩ := exists_two_mul_of_pow (by omega) e₁
  obtain ⟨q, hq⟩ := exists_two_mul_of_pow (by omega) e₂
  rcases ratio_cases d.succ_pos e.succ_pos (a ▸ b ▸ hz) (a ▸ b ▸ hz') hp hq with h | h
  · exact ⟨0, by simp only [zero_add]; omega⟩
  · exact ⟨1, by simp only [Nat.reduceAdd]; omega⟩

variable {c : ℕ} (hc : 2 * Z.W (c + 1) = 3 * Z.W c)
include hc

omit hs in
theorem ratio_add_two : 2 * Z.W (c + 2 + 1) = 3 * Z.W (c + 2) := by
  rw [Z.W_add_two hm hn (c + 1), Z.W_add_two hm hn c]; omega

theorem step_X : ∃ κ l : k, κ ≠ 0 ∧ Z.V (c + 4) = κ • Z.V (c + 2) ^ 2 + l • (Z.V (c + 3) * Z.V c) := by
  obtain ⟨κ, hκ, h | ⟨l, -, j, hj, h⟩⟩ := Z.step_form hm hn hs (c + 2)
  · exact ⟨κ, 0, hκ, by simpa using h⟩
  · rw [Z.W_add_two hm hn (c + 1), Z.W_add_two hm hn c] at hj
    obtain rfl : j = Z.u c := Z.wt_injective hm hn hs (show _ = Z.W c by omega)
    exact ⟨κ, l, hκ, h⟩

theorem step_Y : ∃ κ l : k, κ ≠ 0 ∧ Z.V (c + 3) = κ • Z.V (c + 1) ^ 2 + l • (Z.V (c + 2) * Z.V c) := by
  obtain ⟨κ, hκ, h | ⟨l, -, j, hj, h⟩⟩ := Z.step_form hm hn hs (c + 1)
  · exact ⟨κ, 0, hκ, by simpa using h⟩
  · rw [Z.W_add_two hm hn c] at hj
    obtain rfl : j = Z.u c := Z.wt_injective hm hn hs (show _ = Z.W c by omega)
    exact ⟨κ, l, hκ, h⟩

/-- One of the two steps of weight `2ᵏ` is a square. -/
theorem sq_or_sq : (∃ κ : k, Z.V (c + 4) = κ • Z.V (c + 2) ^ 2) ∨ ∃ κ : k, Z.V (c + 6) = κ • Z.V (c + 4) ^ 2 := by
  have hc₂ := Z.ratio_add_two hm hn hc
  obtain ⟨κ₀, l₀, -, x₀⟩ := Z.step_X hm hn hs hc
  obtain ⟨κ₁, l₁, -, x₁⟩ := Z.step_X hm hn hs hc₂
  obtain ⟨κ₂, l₂, h₂, y₀⟩ := Z.step_Y hm hn hs hc₂
  obtain ⟨κ₃, l₃, h₃, y₁⟩ := Z.step_Y hm hn hs (Z.ratio_add_two hm hn hc₂)
  by_cases h₀ : l₀ = 0
  · exact .inl ⟨κ₀, by simpa [h₀] using x₀⟩
  by_cases h₁ : l₁ = 0
  · exact .inr ⟨κ₁, by simpa [h₁] using x₁⟩
  exfalso
  have n := Z.V_ne
  have ψ := R.ψ_ne (Z.u 0)
  have two := Z.W_add_two hm hn
  have w₃ : Z.W (c + 3) = Z.W c + Z.W (c + 2) := by rw [two (c + 1), two c]; omega
  have le := (adjoin_le_next (n _) (n _) (n _) (n _) h₀ h₂ x₀ y₀).trans
    (adjoin_le_next (n _) (n _) (n _) (n _) h₁ h₃ x₁ y₁)
  have s := fun i => (map_ne_zero σ).2 (n i)
  have eU : Z.V (c + 2 + 4) / Z.V (c + 4) ^ 2 = σ (Z.V (c + 2) / Z.V c ^ 2) := by
    have := s c
    rw [Z.V_add_four hm hn, Z.V_add_four hm hn, two, map_div₀, map_pow, pow_mul']
    field_simp
  have eT : Z.V (c + 2 + 2 + 3) / (Z.V (c + 4) * Z.V (c + 2 + 4)) = σ (Z.V (c + 3) / (Z.V c * Z.V (c + 2))) := by
    have := s c
    have := s (c + 2)
    rw [show c + 2 + 2 + 3 = c + 3 + 4 from rfl, Z.V_add_four hm hn, Z.V_add_four hm hn, Z.V_add_four hm hn, w₃,
      map_div₀, map_mul, pow_add]
    field_simp
  rw [eU, eT, ← Set.image_pair, ← IntermediateField.adjoin_map] at le
  obtain ⟨Q, hQ⟩ := Z.exists_O_pos hm (Z.u (c + 2))
  have z := E.ord_eq_zero_of_descent (fun f hf => le hf)
    (IntermediateField.subset_adjoin _ _ (Set.mem_insert_of_mem _ rfl))
    (div_ne_zero (n _) (mul_ne_zero (n _) (n _))) Q
  rw [E.ord_div Q (n _) (mul_ne_zero (n _) (n _)), E.ord_mul Q (n _) (n _)] at z
  have z' := congrArg (Int.cast (R := ℝ)) z
  push_cast at z'
  rw [ord_V, ord_V, ord_V, Z.coprime hm hn hs hQ, w₃] at z'
  push_cast at z'
  linarith [Z.O_nonneg E (Z.u c) Q]

variable {κ : k} (hsq : Z.V (c + 2) = κ • Z.V c ^ 2)
include hsq

/-- The doubling in the two values `X = V c` and `Y = V (c + 1)`. -/
theorem shape : ∃ α β γ δ ε : k, β ≠ 0 ∧ γ ≠ 0 ∧
    Z.V (c + 4) = Z.V c * (α • Z.V c ^ 3 + β • Z.V (c + 1) ^ 2) ∧
    Z.V (c + 5) = γ • Z.V (c + 1) ^ 4 + δ • (Z.V c ^ 3 * Z.V (c + 1) ^ 2) + ε • Z.V c ^ 6 := by
  obtain ⟨κ₁, l₁, -, x⟩ := Z.step_X hm hn hs hc
  obtain ⟨κ₂, l₂, h₂, y⟩ := Z.step_Y hm hn hs hc
  obtain ⟨κ₃, l₃, h₃, y'⟩ := Z.step_Y hm hn hs (Z.ratio_add_two hm hn hc)
  have h₁ : l₁ ≠ 0 := by
    rintro rfl
    exact Z.not_sq_sq hm hn hsq (κ' := κ₁) (by simpa using x)
  change Z.V (c + 5) = κ₃ • Z.V (c + 3) ^ 2 + l₃ • (Z.V (c + 4) * Z.V (c + 2)) at y'
  refine ⟨κ₁ * κ ^ 2 + l₁ * l₂ * κ, l₁ * κ₂, κ₃ * κ₂ ^ 2, 2 * κ₃ * κ₂ * l₂ * κ + l₃ * κ * l₁ * κ₂,
    κ₃ * l₂ ^ 2 * κ ^ 2 + l₃ * κ * (κ₁ * κ ^ 2 + l₁ * l₂ * κ), mul_ne_zero h₁ h₂,
    mul_ne_zero h₃ (pow_ne_zero _ h₂), ?_, ?_⟩
  · rw [x, y, hsq]
    simp only [Algebra.smul_def, map_add, map_mul, map_pow]; ring
  · rw [y', x, y, hsq]
    simp only [Algebra.smul_def, map_add, map_mul, map_pow, map_ofNat]; ring

/-- At a zero of `Y² / X³` the order of `X` is even. -/
theorem even_ord {Q : E.P} (h : 3 * E.ord Q (Z.V c) < 2 * E.ord Q (Z.V (c + 1))) : Even (E.ord Q (Z.V c)) := by
  obtain ⟨α, β, -, -, -, -, -, x, -⟩ := Z.shape hm hn hs hc hsq
  obtain ⟨Q', rfl⟩ := surjective_of_fiber E.card_fiber Q
  have n := Z.V_ne
  have hc' : (2 : ℝ) * Z.W (c + 1) = 3 * Z.W c := by exact_mod_cast hc
  have a := Z.O_add hm hn c 1 Q'
  have b := Z.O_add hm hn (c + 1) 1 Q'
  have wa : (Z.W (c + 4) : ℝ) = 4 * Z.W c := by exact_mod_cast Z.W_add_mul hm hn c 1
  have wb : (Z.W (c + 5) : ℝ) = 4 * Z.W (c + 1) := by exact_mod_cast Z.W_add_mul hm hn (c + 1) 1
  rw [iterate_one] at a b
  change Z.O E (Z.u (c + 4)) Q' = _ at a
  change Z.O E (Z.u (c + 5)) Q' = _ at b
  have h' : (3 : ℝ) * E.ord (E.dbl Q') (Z.V c) < 2 * E.ord (E.dbl Q') (Z.V (c + 1)) := by exact_mod_cast h
  have v₀ := Z.ord_V (E := E) c (E.dbl Q')
  have v₁ := Z.ord_V (E := E) (c + 1) (E.dbl Q')
  have m := congrArg (Z.μ E (E.dbl Q') * ·) hc'
  have z₄ : Z.O E (Z.u (c + 4)) Q' = 0 := by
    by_contra hz
    have p := lt_of_le_of_ne (Z.O_nonneg E _ Q') (Ne.symm hz)
    have := Z.coprime hm hn hs p
    change Z.O E (Z.u (c + 5)) Q' = 0 at this
    nlinarith
  have hb : α • Z.V c ^ 3 + β • Z.V (c + 1) ^ 2 ≠ 0 := right_ne_zero_of_mul (x ▸ n _)
  have l := E.min_le_ord Q' hb
  have e := E.ord_mul Q' (n c) hb
  rw [← x] at e
  rw [E.ord_pow Q' (n _), E.ord_pow Q' (n _)] at l
  have u₀ := Z.ord_V (E := E) c Q'
  have u₁ := Z.ord_V (E := E) (c + 1) Q'
  have u₄ := Z.ord_V (E := E) (c + 4) Q'
  have u₅ := Z.ord_V (E := E) (c + 5) Q'
  have m' := congrArg (Z.μ E Q' * ·) hc'
  have p₀ := Z.O_nonneg E (Z.u c) Q'
  have p₁ := Z.O_nonneg E (Z.u (c + 1)) Q'
  have e' : (E.ord Q' (Z.V (c + 4)) : ℝ) = E.ord Q' (Z.V c) + E.ord Q' (α • Z.V c ^ 3 + β • Z.V (c + 1) ^ 2) := by
    exact_mod_cast e
  rw [wa] at u₄
  rw [wb] at u₅
  have z₀ : Z.O E (Z.u c) Q' = 0 := by
    rcases min_le_iff.1 l with l | l
    · have l' : (3 : ℝ) * E.ord Q' (Z.V c) ≤ E.ord Q' (α • Z.V c ^ 3 + β • Z.V (c + 1) ^ 2) := by exact_mod_cast l
      linarith
    · have l' : (2 : ℝ) * E.ord Q' (Z.V (c + 1)) ≤ E.ord Q' (α • Z.V c ^ 3 + β • Z.V (c + 1) ^ 2) := by
        exact_mod_cast l
      linarith
  have fin : (3 : ℝ) * E.ord (E.dbl Q') (Z.V c)
      = 2 * (E.ord (E.dbl Q') (Z.V (c + 1)) - E.ord Q' (Z.V (c + 5)) + 6 * E.ord Q' (Z.V c)) := by linarith
  have fin' : 3 * E.ord (E.dbl Q') (Z.V c)
      = 2 * (E.ord (E.dbl Q') (Z.V (c + 1)) - E.ord Q' (Z.V (c + 5)) + 6 * E.ord Q' (Z.V c)) := by exact_mod_cast fin
  exact Int.even_iff.2 (by omega)

end Run.Sorted
end NistP.LowerBound
