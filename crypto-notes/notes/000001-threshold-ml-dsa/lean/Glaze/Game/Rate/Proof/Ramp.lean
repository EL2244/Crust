import Glaze.Game.Rate.Proof.RampNumbers
import Glaze.Game.Rate.Proof.RampCount
import Common.Tools.SpectrumRounded
/-! # The generating function of `Γ` for a rest at `T < N`

A rest is a weighted sum of independent pieces and noises, plus the error of one rounding. -/
noncomputable section
namespace Glaze.Game.Rate
open Common hiding Vec
open Common.Subgaussian Common.Spectrum Classical Finset Real
open scoped ENNReal
variable {ρ : Row} {S : Finset (Party ρ)} {i : Party ρ}

/-- The draws of a deal: a piece for each set, and a noise for each group. -/
abbrev Draw (ρ : Row) := PieceSet ρ ⊕ Finset (Party ρ)
/-- Their variances. A group with no estimate gets a noise that nothing reads. -/
def drawVar (ρ : Row) : Draw ρ → ℚ := Sum.elim (fun _ => ρ.α) fun G => (ρ.noise G).getD 4
def dealOf (ω : Draw ρ → Pair) : Deal ρ :=
  ⟨fun U => ω (.inl U), fun G => if (ρ.noise G).isSome then ∑ U with Disjoint U.1 G, ω (.inl U) + ω (.inr G) else 0⟩
theorem deal_eq : deal ρ = (Subgaussian.pi fun k => wide (drawVar ρ k)).map dealOf := by
  have e (s : PieceSet ρ → Pair) : (indep fun G => (ρ.noise G).elim (pure 0) fun a => (∑ U with Disjoint U.1 G, s U + ·) <$> wide a) =
      (Subgaussian.pi fun G => wide (drawVar ρ (.inr G))).map fun n G =>
        if (ρ.noise G).isSome then ∑ U with Disjoint U.1 G, s U + n G else 0 := by
    rw [indep_eq_pi, ← pi_map (fun G => wide (drawVar ρ (.inr G))) fun G n =>
      if (ρ.noise G).isSome then ∑ U with Disjoint U.1 G, s U + n else 0]
    refine congrArg _ (funext fun G => ?_)
    simp only [drawVar, Sum.elim_inr]
    cases ρ.noise G with
    | none => exact (PMF.map_const _ _).symm
    | some a => simp only [Option.isSome_some, if_true, Option.getD_some, Option.elim_some]; rfl
  refine ext_mean fun g => ?_
  rw [pi_sum]
  simp only [deal, e, mean_bind', mean_pure', mean_map, mean_bind, indep_eq_pi]
  rfl

/-- The weight of a group in the rounded sum. -/
def groupPart (S : Finset (Party ρ)) (i : Party ρ) (G : Finset (Party ρ)) : ℚ := if i ∈ G then ρ.part #G #(G ∩ S) else 0
/-- The weight of each draw in the rounded sum, -/
def inCut (S : Finset (Party ρ)) (i : Party ρ) : Draw ρ → ℚ :=
  Sum.elim (fun U => ∑ G with Disjoint U.1 G, groupPart S i G) (groupPart S i)
/-- in the share, -/
def inShare (S : Finset (Party ρ)) (i : Party ρ) : Draw ρ → ℕ := Sum.elim (fun U => if i ∈ U.1 then 0 else ρ.D / #(S \ U.1)) fun _ => 0
/-- and in the rest before rounding. -/
def inRest (S : Finset (Party ρ)) (i : Party ρ) (k : Draw ρ) : ℚ := (inShare S i k - inCut S i k) / ρ.D

theorem noise_of_mem {G : Finset (Party ρ)} (h : i ∈ G) : ρ.noise G = ρ.groups[#G - 1]? := if_neg (ne_empty_of_mem h)
theorem co_cut (e : Finset (Party ρ) → Pair) (x : Place) :
    co (ρ.cut S i e) x = round ((co (∑ G with i ∈ G, ρ.weight #G #(G ∩ S) • e G) x : ℚ) / ρ.Q) := by
  unfold co Row.cut; split_ifs <;> rfl

theorem rest_eq (D0 : 0 < ρ.D) (ω : Draw ρ → Pair) (x : Place) :
    (co (((dealOf ω).heldBy i).share S i - ρ.cut S i ((dealOf ω).heldBy i).estimate) x : ℝ) / ρ.D =
      ∑ k, (inRest S i k : ℝ) * co (ω k) x + slip ((1 : ℕ) * ∑ k, (inCut S i k : ℝ) * co (ω k) x) / ((1 : ℕ) * ρ.D) := by
  have cut : (co (∑ G with i ∈ G, ρ.weight #G #(G ∩ S) • ((dealOf ω).heldBy i).estimate G) x : ℚ) / ρ.Q =
      ∑ k, inCut S i k * co (ω k) x := by
    have e : ∀ G, groupPart S i G * (∑ U with Disjoint U.1 G, (co (ω (.inl U)) x : ℚ) + co (ω (.inr G)) x) =
        if i ∈ G then (co (ρ.weight #G #(G ∩ S) • ((dealOf ω).heldBy i).estimate G) x : ℚ) / ρ.Q else 0 := fun G => by
      by_cases h : i ∈ G
      · simp only [groupPart, Deal.heldBy, dealOf, h, if_true, true_or, Row.part, noise_of_mem h, co_zsmul]
        split_ifs
        · rw [co_add, co_sum]; push_cast; ring
        · simp [co_zero]
      · simp [groupPart, h]
    rw [co_sum, Int.cast_sum, sum_div, sum_filter, ← sum_congr rfl fun G _ => e G, Fintype.sum_sum_type]
    simp only [inCut, Sum.elim_inl, Sum.elim_inr, mul_add, sum_add_distrib, sum_mul, mul_sum, sum_filter, ite_mul, mul_ite, zero_mul,
      mul_zero]
    rw [sum_comm]
  have share : (co (((dealOf ω).heldBy i).share S i) x : ℝ) =
      ∑ k : Draw ρ, (inShare S i k : ℝ) * co (ω k) x := by
    rw [Deal.share, co_sum, Int.cast_sum, sum_filter, Fintype.sum_sum_type]
    simp only [inShare, Sum.elim_inl, Sum.elim_inr, Nat.cast_zero, zero_mul, sum_const_zero, add_zero, co_nsmul]
    refine sum_congr rfl fun U _ => ?_
    generalize ρ.D / #(S \ U.1) = n
    by_cases h : i ∈ U.1 <;> simp [h, Deal.heldBy, dealOf]
  have D0 : (ρ.D : ℝ) ≠ 0 := by exact_mod_cast D0.ne'
  rw [co_sub, co_cut, cut, ← Rat.round_cast (α := ℝ), Int.cast_sub, share]
  simp only [inRest, slip, Nat.cast_one, one_mul, Rat.cast_div, Rat.cast_sub, Rat.cast_natCast, div_mul_eq_mul_div, ← sum_div, sub_mul,
    sum_sub_distrib, Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast]
  ring

theorem var_eq (h0 : 0 < ρ.T) (h1 : ρ.T ≤ ρ.N) (hS : #S = ρ.T) (hi : i ∈ S) : ∑ k, inRest S i k ^ 2 * drawVar ρ k = ρ.restVar := by
  have pieces : ∑ U : PieceSet ρ, inRest S i (.inl U) ^ 2 * ρ.α =
      ∑ V with i ∈ V, (if #V = ρ.m then ρ.left #(V ∩ S) ^ 2 * ρ.α else 0) := by
    have e : ∀ U : PieceSet ρ, inRest S i (.inl U) ^ 2 * ρ.α = if i ∈ U.1ᶜ then ρ.left #(U.1ᶜ ∩ S) ^ 2 * ρ.α else 0 := fun U => by
      have g : ∑ G with Disjoint U.1 G, groupPart S i G = ∑ G with i ∈ G ∧ G ⊆ U.1ᶜ, ρ.part #G #(G ∩ S) := by
        simp only [sum_filter, groupPart, subset_compl_iff_disjoint_left]
        exact sum_congr rfl fun G _ => by by_cases i ∈ G <;> by_cases Disjoint U.1 G <;> simp [*]
      simp only [inRest, inShare, inCut, Sum.elim_inl, g]
      by_cases h : i ∈ U.1
      · rw [if_pos h, if_neg (by simpa using h), sum_eq_zero fun G hG => absurd h (mem_compl.1 ((mem_filter.1 hG).2.2 (mem_filter.1 hG).2.1))]
        simp
      · rw [if_neg h, if_pos (mem_compl.2 h), sum_holding_in hi (mem_compl.2 h), card_compl_set U h0 h1, Row.left,
          show S \ U.1 = U.1ᶜ ∩ S by ext; simp [and_comm]]
    simp only [e]
    rw [← sum_subtype (univ.filter fun U : Finset (Party ρ) => #U = ρ.T - 1) (by simp)
      fun U => if i ∈ Uᶜ then ρ.left #(Uᶜ ∩ S) ^ 2 * ρ.α else 0, sum_filter, sum_filter,
      ← Equiv.sum_comp ⟨compl, compl, compl_compl, compl_compl⟩]
    refine sum_congr rfl fun V _ => ?_
    have c : #Vᶜ = ρ.T - 1 ↔ #V = ρ.m := by
      have := card_le_univ V
      rw [card_compl, Row.m]; simp only [Fintype.card_fin] at this ⊢; omega
    simp only [Equiv.coe_fn_mk, compl_compl, c]
    split_ifs <;> rfl
  have groups : ∑ G : Finset (Party ρ), inRest S i (.inr G) ^ 2 * (ρ.noise G).getD 4 =
      ∑ G with i ∈ G, (ρ.part #G #(G ∩ S) / ρ.D) ^ 2 * (ρ.groups[#G - 1]?).getD 4 := by
    rw [sum_filter]
    refine sum_congr rfl fun G _ => ?_
    by_cases h : i ∈ G
    · simp only [inRest, inShare, inCut, groupPart, Sum.elim_inr, h, if_true, noise_of_mem h]; ring
    · simp [inRest, inShare, inCut, groupPart, h]
  rw [Fintype.sum_sum_type]
  simp only [drawVar, Sum.elim_inl, Sum.elim_inr]
  rw [pieces, groups, ← sum_add_distrib, sum_holding_all hi fun g a => (if g = ρ.m then ρ.left a ^ 2 * ρ.α else 0) +
    (ρ.part g a / ρ.D) ^ 2 * (ρ.groups[g - 1]?).getD 4, hS, Fintype.card_fin]
  rfl

/-- The widths of a draw. -/
def drawWidth (k : Draw ρ) : Place → ℝ := two (√(drawVar ρ k) * 7.2) (√(drawVar ρ k) * 1.475)
theorem reads {k : Draw ρ} (h : 0 < drawVar ρ k) : Reads (wide (drawVar ρ k)) co (drawWidth k) :=
  ⟨wide_pos (by exact_mod_cast h), fun _ _ _ _ => tilt_gauss₂⟩
theorem sum_two (a b : ℝ) : ∑ x : Place, two a b x = 1280 * a + 1536 * b := by
  have e : ∀ p : Fin 11, ∑ k : Fin 256, two a b (p, k) = 256 * if p.val < 5 then a else b := fun p => by
    rw [show (fun k : Fin 256 => two a b (p, k)) = fun _ => if p.val < 5 then a else b from rfl, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    norm_num
  rw [Fintype.sum_prod_type, sum_congr rfl fun p _ => e p, ← mul_sum]
  simp [Fin.sum_univ_succ]; ring

theorem priced {μ w s d : ℚ} {q : ℕ} (hμ : 0 ≤ μ) (hs : 0 < s) (q0 : 0 < q) (h : Priced μ w s d q) :
    2 * (μ : ℝ) * stepVar d ≤ 1 / 1000 ∧ ∃ a, 0 < a ∧ a ^ 2 * q ^ 2 * (1 + 2 * (μ : ℝ) * (w ^ 2 * s)) ≤ s ∧
      Gauss.delta a + stepCost q d μ ≤ price μ w s d q := by
  obtain ⟨h1, h2, h3⟩ := h
  have h1 := (Rat.cast_le (K := ℝ)).2 h1
  have h2 := (Rat.cast_le (K := ℝ)).2 h2
  have h3 := (Rat.cast_le (K := ℝ)).2 h3
  have hμ : (0 : ℝ) ≤ μ := by exact_mod_cast hμ
  have hs : (0 : ℝ) < s := by exact_mod_cast hs
  have q0 : (0 : ℝ) < q := by exact_mod_cast q0
  have e : (smooth μ w s q : ℝ) = s / (q ^ 2 * (1 + 2 * μ * (w ^ 2 * s))) := by unfold smooth; push_cast; rfl
  have E0 : (0 : ℝ) < smooth μ w s q := by rw [e]; positivity
  push_cast at h1 h2 h3
  refine ⟨h1, √(smooth μ w s q), sqrt_pos.2 E0, le_of_eq ?_, ?_⟩
  · rw [sq_sqrt E0.le, e]; field_simp
  · have p := Gauss.pi_sq_gt
    have l := Real.log_two_lt_d9
    have b0 : (0 : ℝ) ≤ bits (smooth μ w s q) := Nat.cast_nonneg _
    have := Gauss.delta_le_rpow (k := bits (smooth μ w s q)) (sqrt_pos.2 E0) (by rw [sq_sqrt E0.le]; norm_num at h2 ⊢; nlinarith)
      (by rw [sq_sqrt E0.le]; norm_num at h3 l ⊢; nlinarith)
    rw [rpow_neg (by norm_num), rpow_natCast] at this
    unfold price stepCost
    push_cast
    rw [one_div ((2 : ℝ) ^ _)]
    linarith

theorem steps {μ₁ μ₂ : ℚ} (m1 : 0 ≤ μ₁) (m2 : 0 ≤ μ₂) (Q0 : 0 < ρ.Q) (pos : ∀ k, 0 < drawVar ρ k) (hS : #S = ρ.T) (hi : i ∈ S) :
    ∀ (l : List ((ℕ × ℕ) × ℕ)) (M : ℕ) (s : Finset (Draw ρ)), ok ρ μ₁ μ₂ M l = true →
      (∀ G, i ∈ G → (#G, #(G ∩ S)) ∈ l.map (·.1) → .inr G ∈ s) →
      Steps (fun k => wide (drawVar ρ k)) co drawWidth (fun k => inRest S i k) (fun k => inCut S i k) ρ.D (two (μ₁ : ℝ) μ₂) s M
        (ρ.roundVar M l) (cost ρ μ₁ μ₂ M l)
  | [], M, s, h, _ => by
    obtain rfl : M = ρ.Q := of_decide_eq_true h
    have Q0 : (ρ.Q : ℚ) ≠ 0 := by exact_mod_cast Q0.ne'
    have g : ∀ G, ∃ z : ℤ, ρ.Q * groupPart S i G = z := fun G => by
      unfold groupPart Row.part
      split_ifs
      exacts [⟨_, mul_div_cancel₀ _ Q0⟩, ⟨0, by simp⟩, ⟨0, by simp⟩]
    choose z hz using g
    simp only [Row.roundVar, cost, Rat.cast_zero]
    refine .done fun k _ => ?_
    cases k with
    | inl U => exact ⟨∑ G with Disjoint U.1 G, z G, by
        have : ρ.Q * inCut S i (.inl U) = (∑ G with Disjoint U.1 G, z G : ℤ) := by simp [inCut, mul_sum, hz]
        exact_mod_cast this⟩
    | inr G => exact ⟨z G, by exact_mod_cast hz G⟩
  | x :: l, M, s, h, hs => by
    simp only [ok, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨a1, a2, a3, a4, fresh, odd, den, cop, p1, p2⟩, h⟩ := h
    obtain ⟨G, iG, cG, aG⟩ := exists_group hi a1 (hS ▸ a2) a3 (by rw [hS, Fintype.card_fin]; exact a4)
    have mem : Sum.inr G ∈ s := hs G iG (by simp [cG, aG])
    have ih := steps m1 m2 Q0 pos hS hi l (M * x.2) (s.erase (.inr G)) h fun G' iG' c => mem_erase.2
      ⟨fun e => fresh (by rwa [Sum.inr.inj e, cG, aG] at c), hs G' iG' (List.mem_cons_of_mem _ c)⟩
    have q0 : 0 < x.2 := by omega
    have cutG : inCut S i (.inr G) = ρ.part x.1.1 x.1.2 := by simp [inCut, groupPart, iG, cG, aG]
    have restG : inRest S i (.inr G) ^ 2 = (ρ.part x.1.1 x.1.2 / ρ.D) ^ 2 := by simp only [inRest, inShare, cutG, Sum.elim_inr]; ring
    have varG : drawVar ρ (.inr G) = (ρ.groups[x.1.1 - 1]?).getD 4 := by simp [drawVar, noise_of_mem iG, cG]
    have v0 := pos (.inr G)
    have := Steps.step (notMem_erase _ s) (Nat.odd_iff.2 odd) (Int.isCoprime_iff_gcd_eq_one.2 cop) (M := M) ?_ (reads v0)
      (e := two (price μ₁ (ρ.part x.1.1 x.1.2 / ρ.D) ((ρ.groups[x.1.1 - 1]?).getD 4 * 7.2 ^ 2) (M * ρ.D) x.2 : ℝ)
        (price μ₂ (ρ.part x.1.1 x.1.2 / ρ.D) ((ρ.groups[x.1.1 - 1]?).getD 4 * 1.475 ^ 2) (M * ρ.D) x.2)) (fun y => ?_) ih
    · rw [sum_two] at this
      convert this using 1
      · ext k; by_cases k = .inr G <;> simp [*]
      · simp only [Row.roundVar, stepVar]; push_cast; rfl
      · simp only [cost]; push_cast; rfl
    · have e : (((M * ρ.part x.1.1 x.1.2 * x.2).num : ℚ) : ℝ) = (M * ρ.part x.1.1 x.1.2 * x.2 : ℚ) := by
        rw [(Rat.den_eq_one_iff _).1 den]
      rw [cutG, eq_div_iff (by exact_mod_cast q0.ne')]
      exact_mod_cast e.symm
    · have r : (inRest S i (.inr G) : ℝ) ^ 2 = (ρ.part x.1.1 x.1.2 / ρ.D : ℚ) ^ 2 := by exact_mod_cast restG
      rw [drawWidth, wide_sq (by exact_mod_cast v0.le), r, varG]
      rw [varG] at v0
      have k1 := priced m1 (by positivity) q0 p1
      have k2 := priced m2 (by positivity) q0 p2
      unfold width two
      split_ifs
      · convert k1 using 6 <;> push_cast <;> rfl
      · convert k2 using 6 <;> push_cast <;> rfl

theorem drawVar_ge {μ₀ : ℚ} (h : Ramp ρ μ₀) (k : Draw ρ) : 3 ≤ drawVar ρ k := by
  obtain ⟨-, -, -, -, -, a, gs, a₀, -⟩ := h
  cases k with
  | inl U => exact a
  | inr G =>
    simp only [drawVar, Sum.elim_inr, Row.noise]
    split_ifs
    · exact a₀
    · cases e : ρ.groups[#G - 1]? with
      | none => norm_num
      | some v => exact gs v (List.mem_of_getElem? e)

theorem plain_factor (h : ρ.N ≤ 20) (s : Finset (Draw ρ)) :
    ∏ _k ∈ s, ENNReal.ofReal (1 + Gauss.delta 2) ^ 2816 ≤ .ofReal (exp (1 / 10 ^ 20 : ℚ)) := by
  have d0 := Gauss.delta_nonneg 2
  have d1 : Gauss.delta 2 ≤ (2 : ℝ) ^ (-((112 : ℕ) : ℝ)) :=
    Gauss.delta_two_le.trans (rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num))
  rw [rpow_neg (by norm_num), rpow_natCast] at d1
  have c : #s ≤ 2 ^ 21 := by
    have a : Fintype.card (PieceSet ρ) ≤ Fintype.card (Finset (Party ρ)) := Fintype.card_le_of_injective _ Subtype.val_injective
    have b : Fintype.card (Finset (Party ρ)) ≤ 2 ^ 20 := by
      rw [Fintype.card_finset, Fintype.card_fin]; exact Nat.pow_le_pow_right two_pos h
    have := card_le_univ s
    rw [Fintype.card_sum] at this
    omega
  have c : (#s : ℝ) ≤ 2 ^ 21 := by exact_mod_cast c
  rw [prod_const, ← pow_mul, ← ENNReal.ofReal_pow (by linarith)]
  refine ENNReal.ofReal_le_ofReal ((pow_le_pow_left₀ (by linarith) ((add_comm _ _).trans_le (add_one_le_exp _)) _).trans ?_)
  rw [← exp_nat_mul, exp_le_exp]
  push_cast
  nlinarith [mul_le_mul c d1 d0 (by norm_num)]

theorem roundVar_nonneg : ∀ (l : List ((ℕ × ℕ) × ℕ)) (M : ℕ), 0 ≤ ρ.roundVar M l
  | [], _ => le_rfl
  | _ :: l, _ => add_nonneg (by positivity) (roundVar_nonneg l _)

/-- A smaller range of exponents. -/
theorem _root_.Common.Spectrum.Mgf.anti {X : Type} {P : PMF X} {s : X → Fin 128 → ℝ} {a b μ μ' : ℝ} {C : ℝ≥0∞} (h : Mgf P s a b μ C)
    (le : μ' ≤ μ) : Mgf P s a b μ' C := fun l hl => h l fun j => ⟨by linarith [(hl j).1], (hl j).2⟩

/-- At `T < N`, for all `μ₀` with `μ₀ b ≤ 3/5`. -/
theorem mgf_ramp (h : ρ ∈ rows.take 8) {μ₀ : ℚ} (hb : μ₀ * ρ.rampB ≤ 3 / 5) (hS : #S = ρ.T) (hi : i ∈ S) :
    Mgf (deal ρ) (fun d => loads ρ ((d.heldBy i).share S i - ρ.cut S i (d.heldBy i).estimate)) ρ.rampA ρ.rampB μ₀ (.ofReal ρ.rampC) := by
  have facts := rows_ramp ρ h
  have three := drawVar_ge facts
  have pos : ∀ k, 0 < drawVar ρ k := fun k => lt_of_lt_of_le (by norm_num) (three k)
  obtain ⟨T0, TN, N20, D0, Q0, -, -, -, b0, ab, fine, c0, c1, C0⟩ := facts
  have hv := rows_var ρ (List.mem_of_mem_take h)
  set μ := 3 / (5 * ρ.rampB) with hμ
  have μ0 : 0 ≤ μ := by positivity
  have μb : μ * ρ.rampB = 3 / 5 := by rw [hμ]; field_simp
  refine Mgf.anti ?_ (Rat.cast_le.2 (le_of_mul_le_mul_right (hb.trans μb.ge) b0))
  have var := var_eq T0 TN hS hi
  have r0 : 0 ≤ ρ.restVar := var ▸ sum_nonneg fun k _ => mul_nonneg (sq_nonneg _) (pos k).le
  have w0 := roundVar_nonneg (ρ := ρ) ρ.levels 1
  have m1 : 0 ≤ 128 * μ / ρ.var₁ := div_nonneg (by positivity) hv.1.le
  have m2 : 0 ≤ 128 * μ / ρ.var₂ := div_nonneg (by positivity) hv.2.le
  refine mgf_of_tilt hv (add_nonneg (by positivity) w0) (add_nonneg (by positivity) w0) μ0 ?_
  rw [deal_eq, Tilt.map]
  simp only [rest_eq D0]
  set m : Place → ℝ := two ((128 * μ / ρ.var₁ : ℚ) : ℝ) (128 * μ / ρ.var₂ : ℚ)
  have m0 : ∀ x, 0 ≤ m x := fun x => by unfold m two; split_ifs; exacts [Rat.cast_nonneg.2 m1, Rat.cast_nonneg.2 m2]
  have sq : ∀ k x, drawWidth (ρ := ρ) k x ^ 2 = drawVar ρ k * width x := fun k => wide_sq (by exact_mod_cast (pos k).le)
  have varR : ∑ k, (inRest S i k : ℝ) ^ 2 * drawVar ρ k = ρ.restVar := by exact_mod_cast var
  have all : ∀ x, 2 * m x * (ρ.restVar * width x) ≤ 3 / 5 := fun x => by
    have t1 : 2 * (128 * μ / ρ.var₁) * (ρ.restVar * 7.2 ^ 2) ≤ 3 / 5 := by
      have : μ * ρ.rampA = 2 * (128 * μ / ρ.var₁) * (ρ.restVar * 7.2 ^ 2) + 2 * (128 * μ / ρ.var₁) * ρ.roundVar 1 ρ.levels := by
        unfold Row.rampA Row.rampV₁; ring
      nlinarith [mul_le_mul_of_nonneg_left ab μ0, mul_nonneg m1 w0]
    have t2 : 2 * (128 * μ / ρ.var₂) * (ρ.restVar * 1.475 ^ 2) ≤ 3 / 5 := by
      have : μ * ρ.rampB = 2 * (128 * μ / ρ.var₂) * (ρ.restVar * 1.475 ^ 2) + 2 * (128 * μ / ρ.var₂) * ρ.roundVar 1 ρ.levels := by
        conv_lhs => unfold Row.rampB Row.rampV₂
        ring
      nlinarith [mul_nonneg m2 w0]
    have t1 := (Rat.cast_le (K := ℝ)).2 t1
    have t2 := (Rat.cast_le (K := ℝ)).2 t2
    unfold m width two
    split_ifs
    · push_cast at t1 ⊢; norm_num at t1 ⊢; linarith
    · push_cast at t2 ⊢; norm_num at t2 ⊢; linarith
  have t := (steps m1 m2 Q0 pos hS hi ρ.levels 1 univ fine fun _ _ _ => mem_univ _).tilt (by exact_mod_cast D0) (plain_factor N20)
    (fun k μ' hμ' => ?_) one_pos m fun x => ⟨m0 x, le_rfl⟩
  · refine Tilt.mono (by
      convert t using 2 with x
      simp only [sq, ← mul_assoc, ← sum_mul, varR]
      unfold width two Row.rampV₁ Row.rampV₂
      split_ifs <;> push_cast <;> ring) ?_
    rw [← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add, ← Rat.cast_add]
    set c := cost ρ (128 * μ / ρ.var₁) (128 * μ / ρ.var₂) 1 ρ.levels + 1 / 10 ^ 20
    have c0 : (0 : ℝ) ≤ c := by exact_mod_cast add_nonneg c0 (by norm_num)
    have c1 : (1 : ℝ) ≤ ρ.rampC * (1 - c) := by exact_mod_cast c1
    have C0 : (0 : ℝ) < ρ.rampC := by exact_mod_cast C0
    have c2 : (c : ℝ) < 1 := by by_contra k; nlinarith [mul_nonneg C0.le (sub_nonneg.2 (not_lt.1 k))]
    refine ENNReal.ofReal_le_ofReal ((exp_bound_div_one_sub_of_interval c0 c2).trans ?_)
    rwa [div_le_iff₀ (sub_pos.2 c2)]
  · simp only [sq]
    refine tilt_wide (by exact_mod_cast pos k) two_pos (fun x => (hμ' x).1) fun x => ?_
    have k3 : (3 : ℝ) ≤ drawVar ρ k := by exact_mod_cast three k
    have w := width_ge x
    have one : (inRest S i k : ℝ) ^ 2 * drawVar ρ k ≤ ρ.restVar := varR ▸ single_le_sum (f := fun k => (inRest S i k : ℝ) ^ 2 * drawVar ρ k)
      (fun k _ => mul_nonneg (sq_nonneg _) (by exact_mod_cast (pos k).le)) (mem_univ k)
    have : 2 * μ' x * ((inRest S i k : ℝ) ^ 2 * (drawVar ρ k * width x)) ≤ 3 / 5 := by
      refine le_trans ?_ (all x)
      rw [← mul_assoc ((inRest S i k : ℝ) ^ 2)]
      have := (hμ' x).1
      have := (hμ' x).2
      have : 0 ≤ width x := le_trans (by norm_num) w
      gcongr
      exact mul_nonneg zero_le_two (m0 x)
    nlinarith [mul_le_mul k3 w (by norm_num) (by linarith)]
end Glaze.Game.Rate
