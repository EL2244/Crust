import CorrelatedParts.Main
import RoomLocal.Main
/-! # The parts: witnesses at the rows, and controls -/
noncomputable section
namespace CorrelatedParts.Witness
open Classical Common Common.Gauss Finset Real
open scoped ENNReal

/-- On each row, given any `f` parts, the hidden sum is within `e^(2⁻¹⁷⁰)` of a Gaussian vector that keeps the widths 7.34 and 1.503. -/
def HiddenMet : Prop := ∀ r ∈ rows, ∀ (H : Finset (Fin r.N)) y, #H = r.h → ∃ a b, 2 ^ 10 * 7.34 ≤ a ∧ 2 ^ 10 * 1.503 ≤ b ∧
  Within (1 / 2 ^ 170) (hidden (gauss₂ √r.common.1 √r.common.2) (gauss₂ √r.own.1 √r.own.2) H y) (Ladder.gaussAt a b (centres H r.common r.own y))
/-- Control at 13 of 25. If the common value is known, here as 0, the hidden sum of the second part has the variance `13 v₂`, under 0.59 of the priced one, and
some mass passes 1.3 times that
of the Gaussian of Lemma 1, whatever its centre. -/
def CommonShown : Prop := ∀ (H : Finset (Fin 25)) y, #H = 13 → let s := hidden (pure 0) (gauss √106044) H y
  Within (1 / 2 ^ 190) s (gauss √(13 * 106044)) ∧ (13 * 106044 : ℝ) < 0.59 * (2 ^ 20 * 1.503 ^ 2) ∧ ∀ c, ¬ RatioLe (.ofReal 1.3) s (gauss √(spread 13 12 17387 106044) c)
/-- Controls, at the variances of 13 of 25. Beside 24 or 37 known parts on one common vector, or with twelve hidden parts, `ϱ²` of the second part falls to
0.83, 0.76 and 0.875 of its value at the row, and the premise on the key fails. -/
def MoreShown : Prop := ∀ a ∈ [(13, 24, (0.83 : ℝ)), (13, 37, 0.76), (12, 13, 0.875)],
  |spread a.1 a.2.1 17387 106044 / spread 13 12 17387 106044 - a.2.2| ≤ 0.005 ∧ ¬ Keeps a.1 a.2.1 row13of25.common row13of25.own widths
/-- At 13 of 25 some parts reach the bound of `Shortest`, with a mean variance under `0.68/13`, and forms in own values reach
the bound `1/13` of Proposition 3 of `proofs/correlated-parts.md`. -/
def BoundsMet : Prop := (∃ x : Fin 25 → EuclideanSpace ℝ (Option (Fin 25)), (∀ C : Finset (Fin 25), #C = 12 → missed x C (∑ i, x i) = 1) ∧
    (∑ i, ‖x i‖ ^ 2) / 25 = bestPart 13 12 ∧ bestPart 13 12 < 0.68 / 13) ∧
  ∃ ξ : Fin 25 → EuclideanSpace ℝ (Fin 25), Orthonormal ℝ ξ ∧ let r := fun i => (√13)⁻¹ • ξ i
    (∀ C : Finset (Fin 25), #C = 12 → missed ξ {a | ¬ Disjoint {a} C} (∑ i ∈ Cᶜ, r i) = 1) ∧ (∑ i, ‖r i‖ ^ 2) / 25 = 1 / 13
/-- Controls on Proposition 3. Forms in a value that nobody holds have the mean variance `1/169` at 13 of 25. With 4 of 25 corrupt, values held by pairs give a bound under `1/h`. -/
def SeedsNeed : Prop := ((∀ C : Finset (Fin 25), #C = 12 → missed (fun _ : Unit => (1 : ℝ)) ∅ (∑ _i ∈ Cᶜ, (1 / 13 : ℝ)) = 1) ∧
    (∑ _i : Fin 25, ‖(1 / 13 : ℝ)‖ ^ 2) / 25 = 1 / 169) ∧ 1 / (25 * 2 * misses 25 4 2) < 1 / 21
/-- Control on the redraw: two tosses of a fair coin give the passing side more than its mass under one toss. -/
def RedrawNeeds : Prop := unif Bool true < first (unif Bool) (· = true) 2 (some true)
/-- A game that does not read `t` gains nothing through the reduction of `Embeds`. -/
def WithoutT : Prop := ∀ (N : ℕ) (H : Finset (Fin N)) (κ v ρ : ℝ × ℝ) (Q : Type) (R : Q → Type) (E : Env Q R) (G : Reader N Q R), Keeps #H #Hᶜ κ v ρ →
  (∀ σ φ t t', G.after σ φ t = G.after σ φ t') → Pingo.mlweC (errors ρ) (Pingo.Ramp.reading E (planted H κ v ρ) G.reduce) = 0
/-- On the four rows of `RoomLocal` on correlated parts at the width 6, the lift bounds each game on one exact draw of the dealer by ML-DSA-65's MLWE. -/
def LiftJoined : Prop := ∀ r ∈ RoomLocal.rows, r.kind = 2 → r.width = .wide → ∀ (W : World) (β : ℝ) (H : Finset (Fin r.N)) (σ : Type)
  (first : Rho × Mat → (Fin r.N → Pair) → W.Prog (σ × Pair)) last, 1 < β → #H = r.N - r.f →
  let κ : ℝ × ℝ := (r.v₁, r.v₁); let v : ℝ × ℝ := (r.v₂, r.v₂); let G := lifted H κ v first last; let ϱ := √(spread #H #Hᶜ κ.1 v.1) / 2 ^ 10
  ENNReal.ofReal (W.Pr do
    let a ← W.matrix; let x ← sample (deal r.N κ v); let (s, K) ← first a (outside H x)
    last s (RoomLocal.fraction (∑ i ∈ H, x i + K)) (Common.image a.2 (RoomLocal.whole (∑ i ∈ H, x i + K)))) ≤
  .ofReal (exp (1 / 2 ^ 101)) * RoomLocal.K 6 β ^ (1 / β) * .ofReal (W.mlwe65 (G.reduction (ϱ, ϱ) (centres H κ v)) + 1 / 2 ^ 376 + Ladder.onUniform W (G.solver (ϱ, ϱ) (centres H κ v))) ^ (1 - 1 / β)

theorem hiddenMet : HiddenMet := by
  intro r hr H y hH
  obtain ⟨-, n, -, -, -, -, -, K, w, -⟩ := rowsFit.2 r hr
  have hc : #Hᶜ = r.f := by have := Proof.count H; omega
  have s := Proof.ϑ_small (le_trans (by norm_num) w)
  have s0 : 0 ≤ ϑ (least₂ r.N r.common r.own) := delta_nonneg _
  have h : (#H : ℝ) ≤ 25 := by rw [hH]; exact_mod_cast (by decide +kernel : ∀ r ∈ rows, r.h ≤ 25) r hr
  have m := (hiddenVector r.N H _ _ y (card_pos.1 (by have := K.two; omega)) K.pos).2 (s.trans (by norm_num))
  have k : ENNReal.ofReal (exp (2816 * (3 * #H * ϑ (least₂ r.N r.common r.own)))) ≤ .ofReal (exp (1 / 2 ^ 170)) :=
    ENNReal.ofReal_le_ofReal (exp_le_exp.2 (by have := mul_le_mul h s s0 (by norm_num); norm_num at *; linarith))
  refine ⟨_, _, le_sqrt_of_sq_le ?_, le_sqrt_of_sq_le ?_, m.1.mono k, m.2.mono k⟩ <;> rw [hH, hc]
  · exact le_trans (by norm_num [widths]) K.wide.1
  · exact le_trans (by norm_num [widths]) K.wide.2
theorem commonShown : CommonShown := by
  intro H y hH s
  have e : s = Proof.total (gauss √106044) 13 := by
    rw [show s = _ from Proof.hidden_eq (post := pure 0) (c := ∏ j ∈ Hᶜ, gauss √106044 0 (y j)) (prod_ne_zero_iff.2 fun _ _ => (gauss_pos (by positivity) ..).ne') fun g => ?_, hH]
    · exact ext_mean fun g => by simp [conv]
    · by_cases z : g = 0
      · simp [z, mul_comm]
      · rw [show (pure 0 : PMF ℤ) g = 0 from PMF.pure_apply_of_ne _ _ z, zero_mul, mul_zero]
  have d : delta 10 ≤ 1 / 2 ^ 200 := by have := Proof.ϑ_small (w := 100) le_rfl; rwa [ϑ, show √100 = 10 by rw [show (100 : ℝ) = 10 ^ 2 by norm_num, sqrt_sq (by norm_num)]] at this
  have d0 := delta_nonneg 10
  have k := (Proof.step_pow_le (α := 10) (d.trans (by norm_num)) 12).trans (ENNReal.ofReal_le_ofReal (exp_le_exp.2 (show _ ≤ 1 / 2 ^ 190 by norm_num at *; linarith)))
  have b := (Proof.total_band (v := 106044) (α := 10) (by norm_num) (by norm_num) (d.trans_lt (by norm_num)) (by norm_num) 12).mono k
  rw [← e, show ((12 + 1 : ℕ) : ℝ) = 13 by norm_num] at b
  refine ⟨b, by norm_num, fun c h => ?_⟩
  have a1 : (1539 : ℝ) ≤ √(spread 13 12 17387 106044) := le_sqrt_of_sq_le (by norm_num [spread, narrowed])
  have a2 : √(13 * 106044 : ℝ) ≤ 1175 := sqrt_le_iff.2 (by norm_num)
  have a3 : (10 : ℝ) ≤ √(13 * 106044 : ℝ) := le_sqrt_of_sq_le (by norm_num)
  have t := (b.2.trans h) 0
  have t1 := (theta_mem (by norm_num) a3 0).2
  have t2 := (theta_mem (by norm_num : (0 : ℝ) < 10) (by linarith : 10 ≤ √(spread 13 12 17387 106044)) c).1
  have p1 := theta_pos (show 0 < √(13 * 106044 : ℝ) by linarith) 0
  have p2 := theta_pos (show 0 < √(spread 13 12 17387 106044) by linarith) c
  have x : exp (1 / 2 ^ 190) ≤ 1.001 := (exp_bound_div_one_sub_of_interval (by positivity) (by norm_num)).trans (by norm_num)
  rw [gauss_apply (by linarith), ← ENNReal.ofReal_mul (exp_pos _).le] at t
  have u := t.trans (mul_le_mul_right (gauss_le (by linarith) c 0) _)
  rw [← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity), show rho √(13 * 106044) ((0 : ℤ) - 0) = 1 by simp [rho],
    div_le_iff₀ p1, ← div_eq_mul_inv, div_mul_eq_mul_div, le_div_iff₀ p2] at u
  have q : 0 < √(2 * π) := by positivity
  generalize √(2 * π) = z at *
  have m1 : √(13 * 106044 : ℝ) * (1 + delta 10) ≤ 1176 :=
    (mul_le_mul a2 (show 1 + delta 10 ≤ 1.0001 by norm_num at d ⊢; linarith) (by linarith) (by norm_num)).trans (by norm_num)
  have m2 : 1538 ≤ √(spread 13 12 17387 106044) * (1 - delta 10) :=
    le_trans (by norm_num) (mul_le_mul a1 (show 0.9999 ≤ 1 - delta 10 by norm_num at d ⊢; linarith) (by norm_num) (by linarith))
  have l1 : theta √(13 * 106044) 0 ≤ 1176 * z := t1.trans ((mul_right_comm ..).trans_le (mul_le_mul_of_nonneg_right m1 q.le))
  have l2 : 1538 * z ≤ theta √(spread 13 12 17387 106044) c := ((mul_le_mul_of_nonneg_right m2 q.le).trans_eq (mul_right_comm ..)).trans t2
  nlinarith [mul_le_mul x l1 p1.le (by norm_num : (0 : ℝ) ≤ 1.001)]
theorem moreShown : MoreShown := by
  simp only [MoreShown, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  refine ⟨⟨?_, fun K => absurd K.wide.2 ?_⟩, ⟨?_, fun K => absurd K.wide.2 ?_⟩, ?_, fun K => absurd K.wide.2 ?_⟩ <;>
    norm_num [spread, narrowed, widths, Row.common, Row.own, row13of25, abs_le]
theorem boundsMet : BoundsMet := by
  refine ⟨?_, ?_⟩
  · obtain ⟨a, -, b, -⟩ := shortest 13 12 (by norm_num)
    obtain ⟨k, v, e⟩ := b (by norm_num) (by norm_num)
    have o := (EuclideanSpace.basisFun (Option (Fin 25)) ℝ).orthonormal
    refine ⟨_, fun C hC => (a _ _ _ _ C o k v hC).trans e, ?_, ?_⟩
    · rw [sum_congr rfl (g := fun _ => bestPart 13 12) fun i _ => ?_, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      · push_cast; ring
      · rw [norm_add_sq_real, inner_smul_left, inner_smul_right, o.2 (by simp), norm_smul, norm_smul, o.1, o.1, mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs,
          sq_abs, sq_abs, sq_sqrt k.le, sq_sqrt v.le]; ring
    · have := (Proof.best_mem (h := 13) (f := 12) (lo := 4) (hi := 4.707) (by norm_num) (by norm_num)).2.1.2
      exact this.trans_lt (by norm_num [Proof.partAt])
  · have o := (EuclideanSpace.basisFun (Fin 25) ℝ).orthonormal
    have s : ((√13)⁻¹ : ℝ) ^ 2 = 1 / 13 := by rw [inv_pow, sq_sqrt (by norm_num), one_div]
    refine ⟨_, o, fun C hC => ?_, ?_⟩
    · have e : ∑ i ∈ Cᶜ, (√13)⁻¹ • EuclideanSpace.basisFun (Fin 25) ℝ i = ∑ i, (if i ∈ Cᶜ then (√13)⁻¹ else 0) • EuclideanSpace.basisFun (Fin 25) ℝ i := by
        simp only [ite_smul, zero_smul, sum_ite_mem, univ_inter]
      rw [Proof.missed_eq (Submodule.zero_mem _) fun i hi => ?_, sub_zero, e, Proof.norm_comb o]
      · simp only [ite_pow, s, zero_pow two_ne_zero, sum_ite_mem, univ_inter, sum_const, card_compl, Fintype.card_fin, hC]; norm_num
      · rw [sub_zero, e, o.inner_left_fintype, if_neg (by simpa using hi), conj_trivial]
    · simp only [norm_smul, o.1, mul_one, Real.norm_eq_abs, sq_abs, s, sum_const, card_univ, Fintype.card_fin]; norm_num
theorem seedsNeed : SeedsNeed := by
  refine ⟨⟨fun C hC => ?_, by norm_num⟩, by norm_num [misses, Nat.choose]⟩
  rw [Proof.missed_eq (Submodule.zero_mem _) fun _ h => h.elim, sum_const, card_compl, Fintype.card_fin, hC]; norm_num
theorem redrawNeeds : RedrawNeeds := by
  have e : first (unif Bool) (· = true) 2 (some true) = 2⁻¹ + 2⁻¹ * 2⁻¹ := by
    rw [← mean_ind_eq]
    simp [first, mean_unif, ind, div_eq_mul_inv, add_mul]
  rw [RedrawNeeds, e, unif_apply]
  exact ENNReal.lt_add_right (by simp) (by simp)
theorem withoutT : WithoutT := by
  intro N H κ v ρ Q R E G K h
  have e : Proof.plain H κ v ρ E G = fun A f _ => Proof.plain H κ v ρ E G A f 0 := funext₃ fun A f t => by
    simp only [Proof.plain, Proof.run, h _ _ _ 0]
  rw [Proof.reading_eq E G K, Pingo.Game.Ramp.mlweC_eq, e]
  simp only [mlweR, mean_const, sub_self, abs_zero, mul_zero]
theorem liftJoined : LiftJoined := by
  intro r hr kind wide W β H σ first last hβ hH κ v G ϱ
  obtain ⟨n, two, pos, small, emb, w⟩ := roomRows.2 r hr kind
  have hc : #Hᶜ = r.f := by have := Proof.count H; omega
  obtain ⟨w6, w100⟩ : 6 ≤ ϱ ∧ ϱ ≤ 100 := by
    rcases w with w | w
    · rw [wide] at w; exact absurd w.1 (by decide)
    · simp only [ϱ, hH, hc]; exact w.2
  obtain ⟨real, near⟩ := lifts W r.N H κ v σ first last (card_pos.1 (by omega)) pos small
  have l := RoomLocal.lift W G (ϱ, ϱ) (centres H κ v) _ 6 β (by norm_num) w6 w6 w100 w100 hβ near
  refine (congrArg _ real.symm).trans_le (l.trans (mul_le_mul_left (mul_le_mul_left (ENNReal.ofReal_le_ofReal (exp_le_exp.2 ?_)) _) _))
  rw [← hH, Λemb] at emb
  have : (0 : ℝ) < 2 ^ (-112.8 : ℝ) := by positivity
  linarith
end CorrelatedParts.Witness
