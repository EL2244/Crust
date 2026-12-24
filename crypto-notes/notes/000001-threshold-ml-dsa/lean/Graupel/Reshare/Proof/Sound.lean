import Graupel.Proof.TwoBindLists
import Graupel.Reshare.Statement.Sound
/-! # Graupel's resharing: the joined bound on false shares -/
noncomputable section
namespace Graupel.Reshare.ZeroRows
open Classical Finset Polynomial Graupel.Reshare.Range Graupel.Proof.Bind
open Common (each mean ind mean_bind mean_map mean_le mean_mono mean_le_one mean_le_add_bad ind_le_one)
open scoped ENNReal

theorem sum_sharp {s : ℕ} (hs : s ≤ 128) : (65 / 4096 : ℝ≥0∞) ^ 40 + s * 2 ^ (-320 : ℝ) ≤ 2 ^ (-239 : ℝ) := by
  have a : (s : ℝ≥0∞) * 2 ^ (-320 : ℝ) ≤ ((2 ^ 167 : ℕ) : ℝ≥0∞) / ((2 ^ 480 : ℕ) : ℝ≥0∞) := by
    refine (mul_le_mul_left (Nat.cast_le.2 hs) _).trans ((seats_eq 128).le.trans (le_of_eq ?_))
    rw [ENNReal.div_eq_div_iff (by simp) (by simp) (by simp) (by simp), ← Nat.cast_mul, ← Nat.cast_mul]
    exact congrArg _ (by decide +kernel)
  have c : (65 / 4096 : ℝ≥0∞) ^ 40 = ((65 ^ 40 : ℕ) : ℝ≥0∞) / ((2 ^ 480 : ℕ) : ℝ≥0∞) := by
    rw [div_eq_mul_inv, div_eq_mul_inv, mul_pow, ← ENNReal.inv_pow, show (2 ^ 480 : ℕ) = 4096 ^ 40 by decide +kernel]
    rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat]
  rw [c]
  refine (add_le_add le_rfl a).trans ?_
  rw [← ENNReal.add_div, ← Nat.cast_add]
  exact div_le_rpow _ _ 239 1 (by norm_num) (by norm_num) (by positivity) (by decide +kernel)

theorem oneDraw : OneDraw := by
  intro t H key c1 e F b hF
  obtain ⟨T, hT, rfl⟩ := exists_subset_card_eq hF.1.2
  have hu : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → IsUnit ((i : ZMod Q) - j) := fun i hi j hj hij => by
    have a := mem_Icc.1 (hF.1.1 (hT hi))
    have b := mem_Icc.1 (hF.1.1 (hT hj))
    simpa using rough_Q6.isUnit (u := (i : ℤ) - j) (by omega) (by rw [abs_le]; omega)
  set c0 : Fin 3 → RQ := bodies key c1 e
  let m (z : ℕ) (l) : ZMod Q := ∑ j ∈ T, (node (ZMod Q) T j).eval (z : ZMod Q) * b j l
  let w := joined fun r => ringElement (e r) + c1 r * (Proof.Bind.mix T F 0 - key)
  let y (j : H) := joined fun r => c1 r * (F j - Proof.Bind.mix T F j)
  refine le_trans (chance_mono _ (E' := fun rho => (¬ Range.NearlyShort w ∧ PassesAll w (fun l _ => m 0 l) rho) ∨
    ∃ j : H, y j ≠ 0 ∧ VanishesAll (y j) (fun l _ => b j l - m j l) rho) fun rho _ ⟨h1, h2⟩ => ?_) ((chance_or ..).trans
      ((add_le_add (chance_guard _ _ _ _ (forty_sharp Q6_ge w _ fun _ _ _ _ => rfl)) (chance_exists_le _ _ _ fun j =>
        chance_guard _ _ _ _ fun hy => exact_forty rough_Q6 _ hy _ fun _ _ _ _ => rfl)).trans
        (sum_sharp (by rw [Fintype.card_coe]; exact (card_le_card hF.1.1).trans (by simp)))))
  have h0 : 0 < #T := by obtain ⟨_, -, p, hp, -⟩ := h1 0; omega
  have one (z : ℕ) : ∑ j ∈ T, scalar ((node (ZMod Q) T j).eval (z : ZMod Q)) = 1 := by
    simpa [← map_sum] using congrArg scalar (interpolate T hu 1 (by rwa [natDegree_one]) z)
  have lin (z l) : Range.inner (rho l) (joined fun r => c0 r + c1 r * Proof.Bind.mix T F z) =
      ∑ j ∈ T, (node (ZMod Q) T j).eval (z : ZMod Q) * Range.inner (rho l) (joined fun r => c0 r + c1 r * F j) := by
    refine Eq.trans (congrArg (fun x => Range.inner (rho l) (joined x)) (funext fun r => ?_))
      (inner_mixed _ T (fun j r => c0 r + c1 r * F j) z)
    simp only [Proof.Bind.mix, mul_add, sum_add_distrib, ← sum_mul, one, one_mul, mul_sum, mul_left_comm]
  have val (l) : ∃ p : (ZMod Q)[X], Under (2 ^ 85) (p.eval 0) ∧
      (∀ i ∈ H, p.eval (i : ZMod Q) = Range.inner (rho l) (joined fun r => c0 r + c1 r * F i) + b i l) ∧
      ∀ z : ℕ, p.eval (z : ZMod Q) = Range.inner (rho l) (joined fun r => c0 r + c1 r * Proof.Bind.mix T F z) + m z l := by
    obtain ⟨a, ha, p, hp, rfl, hv⟩ := h1 l
    refine ⟨p, ha, hv, fun z => ?_⟩
    rw [← interpolate T hu p hp, lin, ← sum_add_distrib]
    exact sum_congr rfl fun j hj => by rw [hv j (hT hj), mul_add]
  have passes : PassesAll w (fun l _ => m 0 l) rho := fun l => by
    obtain ⟨p, ha, -, hz⟩ := val l
    have same : w = joined fun r => c0 r + c1 r * Proof.Bind.mix T F 0 := congrArg joined (funext fun r => by simp only [c0, bodies]; ring)
    rw [Range.Passes, same, ← hz 0, Nat.cast_zero]; exact ha
  have vanishes (j : H) : VanishesAll (y j) (fun l _ => b j l - m j l) rho := fun l => by
    obtain ⟨p, -, hv, hz⟩ := val l
    have := (hv _ j.2).symm.trans (hz j)
    have same : y j = joined fun r => (c0 r + c1 r * F j) - (c0 r + c1 r * Proof.Bind.mix T F j) := congrArg joined (funext fun r => by ring)
    rw [Vanishes, same, inner_less]
    linear_combination this
  by_contra none
  rw [not_or, not_and', not_exists] at none
  refine h2 (sub_eq_zero.1 (hF.shift_zero (not_not.1 (none.1 passes))) ▸ shares_mix h0 _ fun i hi => ?_)
  exact sub_eq_zero.1 (further c1 _ hF.spread (zero_of_joined (by_contra fun n => none.2 ⟨i, hi⟩ ⟨n, vanishes _⟩)))

theorem badRare : BadRare := fun B hB => by
  refine (chance_exists_le _ _ _ (one_shift hB 3)).trans ?_
  rw [card_RQ, three_eq]
  exact (mul_le_rpow (nat_pow_le modulus.2.2.2.2.2 15360) le_rfl).trans
    (ENNReal.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num))

/-- An event on draw l, whose form reads earlier draws alone. -/
theorem each_at {α : Type} (p : PMF α) (c : ℝ≥0∞) : ∀ (m : ℕ) (l : Fin m) (E : (Fin m → α) → α → Prop),
    (∀ v v', (∀ l' < l, v l' = v' l') → E v = E v') → (∀ v, Range.chance p (E v) ≤ c) →
    Range.chance (each m fun _ => p) (fun v => E v (v l)) ≤ c
  | m + 1, l, E, hE, hc => by
    obtain ⟨a₀, -⟩ := p.support_nonempty
    rw [chance_eq, mean_each_succ]
    revert hE
    refine Fin.cases (fun hE => ?_) (fun l hE => ?_) l
    · have same (v) : E v = E fun _ => a₀ := hE _ _ fun l' hl' => absurd hl' (Fin.not_lt_zero _)
      refine (mean_mono _ (g' := fun a => ind (E (fun _ => a₀) a)) fun a _ => mean_le _ fun v _ => ?_).trans
        ((chance_eq ..).symm.le.trans (hc _))
      rw [same, Fin.cons_zero]
    · refine mean_le _ fun a _ => ?_
      simp only [Fin.cons_succ]
      rw [← chance_eq]
      refine each_at p c m l (fun v => E (Fin.cons a v)) (fun v v' h => hE _ _ fun l' => ?_) fun v => hc _
      refine Fin.cases (fun _ => rfl) (fun j hj => ?_) l'
      simpa using h j (Fin.succ_lt_succ_iff.1 hj)

theorem one_try {m : ℕ} {p : Plan} (sized : p.Sized m) {key c1 e} (spread : Spread c1) (good : ¬ Bad (2 ^ 92 + 2 ^ 22) c1)
    (short : ∀ r, Proof.Bind.norm (e r) ≤ 42200) :
    Range.chance (vectors 46080) (fun rho => ∃ H ∈ p.sets, Cheated p.t H key c1 e p.F p.b rho) ≤ m * 2 ^ (-239 : ℝ) := by
  refine (chance_mono _ (E' := fun rho => ∃ H : p.sets, Cheated p.t H key c1 e p.F p.b rho)
    fun _ _ ⟨H, mem, h⟩ => ⟨⟨H, mem⟩, h⟩).trans ((chance_exists_le _ _ _ fun H =>
      oneDraw _ _ _ _ _ _ _ ⟨sized.2 _ H.2, spread, good, short⟩).trans (mul_le_mul_left ?_ _))
  rw [Fintype.card_coe]
  exact Nat.cast_le.2 sized.1

theorem joined_bound : Joined := by
  intro n m key e plan short before sized
  rw [chance_eq, mean_bind]
  simp only [mean_map]
  refine (mean_le_add_bad halves (g' := fun _ => n * (m * 2 ^ (-239 : ℝ))) (B := Bad (2 ^ 92 + 2 ^ 22))
    (fun _ => mean_le_one _ fun _ => ind_le_one _) fun c1 _ good => ?_).trans
    (add_le_add (mean_le _ fun _ _ => le_rfl) ((chance_eq ..).symm.le.trans (badRare _ bound_le)))
  rw [← chance_eq]
  refine chance_guard _ _ _ _ fun spread => (chance_exists_le _ _ _ fun j => ?_).trans (by rw [Fintype.card_fin])
  exact each_at _ _ n j (fun w rho => ∃ H ∈ (plan c1 j w).sets,
      Cheated (plan c1 j w).t H (key c1) c1 (e c1) (plan c1 j w).F (plan c1 j w).b rho)
    (fun w w' h => by rw [before c1 j w w' h]) fun w => one_try (sized c1 j w) spread good (short c1)
end Graupel.Reshare.ZeroRows
