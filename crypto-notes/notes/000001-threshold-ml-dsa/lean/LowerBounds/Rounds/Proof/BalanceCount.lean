import LowerBounds.Rounds.Proof.BalanceRow
/-! # The balance of SampleInBall, by a union over the challenges

Each challenge expects $N(1 - m)/B$ of the $N = 2^{384}$ hash values, and the streams that run out expect $N m$. The
tails of `Proof/BalanceTail` with the numbers of `Proof/BalanceNumbers` keep each count within a thousandth of its
mean, and the failures below a ten-thousandth of it, but for a chance $2^{-2000}$ each. A union over the $B$
challenges ends the proof. -/
noncomputable section
namespace LowerBounds.Rounds
open Classical Finset Real Common Fips204 LowerBounds.Oracle
attribute [local irreducible] challenges
set_option exponentiation.threshold 2100

theorem card_str48 : Fintype.card (Str 48) = 256 ^ 48 := by simp [Str, card_vector]

theorem card_chal : Fintype.card Chal = ballSize 49 := by
  rw [Fintype.card_coe, Count.card_challenges]; rfl

theorem pr_not {α : Type} [Fintype α] [Nonempty α] (E : α → Prop) : pr (fun x => ¬ E x) = 1 - pr E := by
  rw [pr_eq, pr_eq]; simp_rw [ind_not]; rw [avg_sub, avg_const]

theorem pr_or_le {α : Type} [Fintype α] (E F : α → Prop) : pr (fun x => E x ∨ F x) ≤ pr E + pr F := by
  rw [pr_eq, pr_eq, pr_eq, ← avg_add]
  refine avg_mono fun x => ?_
  unfold ind; split_ifs <;> simp_all

/-- The hash values that name a challenge: those whose stream gives it, and at most those whose stream runs out. -/
theorem count_bounds {n : ℕ} (X : Xof) (b : Bound) (c₀ c : Chal) (G : Str 48 → Fin n → Fin 256) :
    (hits (fun o => (ballOf b o).map Vector.get = some c.1) G : ℝ) ≤ ∑ y, ind (chalOf (withStream X G) b c₀ y = c) ∧
    ∑ y, ind (chalOf (withStream X G) b c₀ y = c) ≤
      hits (fun o => (ballOf b o).map Vector.get = some c.1) G + hits (fun o => ballOf b o = none) G := by
  rw [hits_eq, hits_eq, ← sum_add_distrib]
  constructor
  · refine sum_le_sum fun y _ => ind_mono fun h => chalOf_eq (by rw [sib_withStream]; exact h)
  · refine sum_le_sum fun y _ => ?_
    have := chalOf_cases (c₀ := c₀) (c := c) (y := y) (X := withStream X G) (b := b)
    rw [sib_withStream] at this
    unfold ind; split_ifs <;> simp_all

theorem balance_proof : Balance := by
  intro X b n c₀ pk h1 h2
  obtain ⟨hB225, hB226⟩ := ball49_bounds
  have hB0 : (0 : ℝ) < ballSize 49 := lt_of_lt_of_le (by positivity) hB225
  have hB1 : (1 : ℝ) ≤ ballSize 49 := le_trans (by norm_num) hB225
  have hcard : ((Fintype.card (Str 48) : ℕ) : ℝ) = 2 ^ 384 := by rw [card_str48]; norm_num
  have hr : (2 : ℝ) ^ 158 ≤ 2 ^ 384 / ballSize 49 := by
    rw [le_div_iff₀ hB0]
    calc (2 : ℝ) ^ 158 * ballSize 49 ≤ 2 ^ 158 * 2 ^ 226 := by gcongr
      _ = 2 ^ 384 := by norm_num
  obtain ⟨hm0, hm⟩ := miss_le h1 h2
  set r : ℝ := 2 ^ 384 / ballSize 49 with hrdef
  set m := miss b n
  let Ec : Chal → (Fin n → Fin 256) → Prop := fun c o => (ballOf b o).map Vector.get = some c.1
  let EF : (Fin n → Fin 256) → Prop := fun o => ballOf b o = none
  have hq (c : Chal) : pr (Ec c) = (1 - m) / ballSize 49 := q_eq h1 h2 c
  have hF : pr EF = m := pr_none b n
  let good (G : Str 48 → Fin n → Fin 256) : Prop :=
    (∀ c, 0.999 * r < hits (Ec c) G ∧ (hits (Ec c) G : ℝ) < 1.0009 * r) ∧ (hits EF G : ℝ) < 0.0001 * r
  -- A good table gives a balanced format.
  have bal : ∀ G, good G → (ballFmt (withStream X G) b c₀ pk).Balanced (0.999 / ballSize 49) (1.001 / ballSize 49) := by
    rintro G ⟨hc, hf⟩ c
    obtain ⟨lo, hi⟩ := count_bounds X b c₀ c G
    have e : pr (fun y => (ballFmt (withStream X G) b c₀ pk).chal y = c) =
        (∑ y, ind (chalOf (withStream X G) b c₀ y = c)) / 2 ^ 384 := by
      rw [pr_eq, avg, hcard]; rfl
    rw [e]
    have h2' : (0 : ℝ) < 2 ^ 384 := by positivity
    constructor
    · rw [le_div_iff₀ h2']
      have : 0.999 / ballSize 49 * 2 ^ 384 = 0.999 * r := by rw [hrdef]; ring
      rw [this]; linarith [(hc c).1]
    · rw [div_le_iff₀ h2']
      have : 1.001 / ballSize 49 * 2 ^ 384 = 1.0009 * r + 0.0001 * r := by rw [hrdef]; ring
      rw [this]; linarith [(hc c).2]
  -- The tails.
  have tlo (c : Chal) : pr (fun G : Str 48 → Fin n → Fin 256 => (hits (Ec c) G : ℝ) ≤ 0.999 * r) ≤ 1 / 2 ^ 2000 := by
    refine (lower_tail (Ec c) (s := 0.0005) (by norm_num) _).trans ?_
    rw [hq]
    exact lower_small hcard hB1 rfl hm0 hm hr
  have thi (c : Chal) : pr (fun G : Str 48 → Fin n → Fin 256 => 1.0009 * r ≤ hits (Ec c) G) ≤ 1 / 2 ^ 2000 := by
    refine (upper_tail (Ec c) (s := 0.00045) (by norm_num) _).trans ?_
    rw [hq]
    refine upper_small hcard hB0 (div_nonneg (by linarith [hm.trans (show (1 : ℝ) / 2 ^ 340 ≤ 1 by norm_num)]) hB0.le) ?_ hr
    exact div_le_div_of_nonneg_right (by linarith) hB0.le
  have tF : pr (fun G : Str 48 → Fin n → Fin 256 => 0.0001 * r ≤ hits EF G) ≤ 1 / 2 ^ 2000 := by
    refine (upper_tail EF (s := 1) (by norm_num) _).trans ?_
    rw [hF]
    exact fail_small hcard rfl hm0 hm hr
  -- The union.
  have bad : pr (fun G => ¬ good G) ≤ 1 / 2 ^ 1000 := by
    have sub : ∀ G, ¬ good G → ((∃ c ∈ univ, (hits (Ec c) G : ℝ) ≤ 0.999 * r) ∨
        (∃ c ∈ univ, 1.0009 * r ≤ hits (Ec c) G)) ∨ 0.0001 * r ≤ hits EF G := by
      intro G h
      simp only [good, not_and_or, not_forall, not_lt] at h
      rcases h with ⟨c, hc | hc⟩ | h
      · exact Or.inl (Or.inl ⟨c, mem_univ _, hc⟩)
      · exact Or.inl (Or.inr ⟨c, mem_univ _, hc⟩)
      · exact Or.inr h
    have s1 := pr_exists_le univ fun c (G : Str 48 → Fin n → Fin 256) => (hits (Ec c) G : ℝ) ≤ 0.999 * r
    have s2 := pr_exists_le univ fun c (G : Str 48 → Fin n → Fin 256) => 1.0009 * r ≤ hits (Ec c) G
    have u1 : ∑ c : Chal, pr (fun G : Str 48 → Fin n → Fin 256 => (hits (Ec c) G : ℝ) ≤ 0.999 * r) ≤
        ballSize 49 * (1 / 2 ^ 2000) := by
      refine (sum_le_sum fun c _ => tlo c).trans ?_
      rw [sum_const, card_univ, card_chal, nsmul_eq_mul]
    have u2 : ∑ c : Chal, pr (fun G : Str 48 → Fin n → Fin 256 => 1.0009 * r ≤ hits (Ec c) G) ≤
        ballSize 49 * (1 / 2 ^ 2000) := by
      refine (sum_le_sum fun c _ => thi c).trans ?_
      rw [sum_const, card_univ, card_chal, nsmul_eq_mul]
    have o1 := pr_or_le (fun G : Str 48 → Fin n → Fin 256 => (∃ c ∈ univ, (hits (Ec c) G : ℝ) ≤ 0.999 * r) ∨
        (∃ c ∈ univ, 1.0009 * r ≤ hits (Ec c) G)) (fun G => 0.0001 * r ≤ hits EF G)
    have o2 := pr_or_le (fun G : Str 48 → Fin n → Fin 256 => ∃ c ∈ univ, (hits (Ec c) G : ℝ) ≤ 0.999 * r)
      (fun G => ∃ c ∈ univ, 1.0009 * r ≤ hits (Ec c) G)
    have m0 := pr_mono (α := Str 48 → Fin n → Fin 256) sub
    have hsum : ballSize 49 * (1 / 2 ^ 2000 : ℝ) + ballSize 49 * (1 / 2 ^ 2000) + 1 / 2 ^ 2000 ≤ 1 / 2 ^ 1000 := by
      have : (ballSize 49 : ℝ) * (1 / 2 ^ 2000) ≤ 2 ^ 226 * (1 / 2 ^ 2000) := by gcongr
      have : (2 : ℝ) ^ 226 * (1 / 2 ^ 2000) + 2 ^ 226 * (1 / 2 ^ 2000) + 1 / 2 ^ 2000 ≤ 1 / 2 ^ 1000 := by norm_num
      linarith
    linarith [s1.trans u1, s2.trans u2]
  have := pr_not good
  calc 1 - 1 / 2 ^ 1000 ≤ pr good := by linarith
    _ ≤ _ := pr_mono bal

end LowerBounds.Rounds
