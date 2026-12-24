import Ml87.Nilas.Proof.CountEarly
import Ml87.Nilas.Proof.LeakTop
-- A copy of `Nilas.Proof.CountTop` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # The bounds with approvals counted at Answer, from the steps -/
noncomputable section
namespace Nilas.Count
open Common Common.Hop ShortLived Classical Function Nilas.Plan Nilas.Steps
variable {P : Params} {I : SigScheme Bytes fun _ => Out} {U : ℕ}

/-- The steps from an honest win down to the one-signer games. -/
theorem toCores (hL : Count.FromLate) {n qS w qI : ℕ} {𝒜 : Nilas.Adversary P I} {v : Rules} (giv : Given P I qS U w qI 𝒜) (bounds : v.Bounds Move.isOracle 𝒜) :
    let m := own P n qS w qI
    let root := √(∑ u ∈ Finset.range U, Answered.chance (signer P) (Leak.toCoreOn P I n U u 𝒜) +
      v.hideE 1 m (handles P U / 2 ^ 384) + v.factor 1 m (2 ^ 512) + m * handles P U / 2 ^ 512) +
      v.hideX 1 m (handles P U / 2 ^ 384)
    (real P I).prob (Leak.runC P I n U 𝒜 >>= passesIf P I (honestFew P I)) ≤
      v.collide 1 m (1 / 2 ^ 512) + handles P U ^ 2 / 2 ^ 385 + root ^ 2 ∧ 0 ≤ root := by
  obtain ⟨prof, own₀, msgs⟩ := Count.boxCounts P I n qS U w qI 𝒜 (Finset.range U) giv
  have sends : Sends Move.isOracle 𝒜 qS := fun i => (giv.2 i).1.law
  obtain ⟨-, -, mono⟩ := owns _ _ _ _ _ _ _ _ (toBoxFew P I U n (Finset.range U)) Move.isOracle (onBelow Veiled.Call.isAsk) 𝒜 qS sends
  obtain ⟨pass, -, -⟩ := passes _ _ _ _ _ _ _ _ (toBoxFew P I U n (Finset.range U)) Move.isOracle Veiled.Call.isAsk _ prof
  set N := own P n qS w qI with hN
  have big : 2 * ((P.T + 1) * qS + 2) ≤ N := by
    rw [hN, own]; nlinarith [Nat.zero_le (n * (20 + 6 * P.T + qI)), Nat.zero_le ((w + P.T) * (12 + qI)),
      Nat.zero_le (qS * P.T), Nat.zero_le (qS * qI)]
  have ne : Nonempty (toBoxFew P I U n (Finset.range U)).σ := ⟨(((0, 0), []), ⟨[], [], fun _ => none, 0, []⟩)⟩
  have under := pass ne 𝒜 v.toGains (N - 2 * ((P.T + 1) * qS + 2)) (mono _ _ (Nat.zero_le _) own₀) bounds.1
  have seeds : (Fintype.card Seed : ℝ) = 2 ^ 384 := by
    simpa only [ENNReal.toReal_natCast, ENNReal.toReal_pow, ENNReal.toReal_ofNat] using congrArg ENNReal.toReal card_Seed
  have digs : Fintype.card Dig = 2 ^ 512 := by exact_mod_cast card_Dig
  have hands : (Fintype.card (Handle P U) : ℝ) = handles P U := by simp [handles]
  obtain ⟨b, b'⟩ := Veiled.veiling (Handle P U) Label Seed Dig Pair (Label.Pd P.b) (2 ^ 512) _ (2 * ((P.T + 1) * qS + 2)) _ _
    (Nat.pow_pos two_pos) digs.ge msgs le_rfl under
  have e : 2 * ((P.T + 1) * qS + 2) + 1 * (N - 2 * ((P.T + 1) * qS + 2)) = N := by omega
  have e' : (2 : ℝ) * 2 ^ 384 = 2 ^ 385 := (pow_succ' 2 384).symm
  simp only [Gains.under, max_self, e, seeds, e', hands, Nat.cast_pow, Nat.cast_ofNat] at b b'
  have late : (lateBox P U ∅).chance ((toBoxFew P I U n (Finset.range U)).run 𝒜) ≤
      ∑ u ∈ Finset.range U, Answered.chance (signer P) (Leak.toCoreOn P I n U u 𝒜) :=
    (Count.guesses P I n U 𝒜).trans (Finset.sum_le_sum fun u _ =>
      (Veiled.deferring (Handle P U) Label Seed Dig Pair (Label.Pd P.b) {h | h.1.val = u} _).trans (hL P I n U u 𝒜))
  have h0 : 0 ≤ handles P U := mul_nonneg U.cast_nonneg (add_nonneg P.cap.cast_nonneg one_pos.le)
  have notes : (((P.T + 1) * qS : ℕ) : ℝ) * handles P U / 2 ^ 512 ≤ N * handles P U / 2 ^ 512 :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (by omega)) h0) (pow_pos two_pos 512).le
  have l := add_le_add (add_le_add (add_le_add late (le_refl (v.hideE 1 N (handles P U / 2 ^ 384))))
    (le_refl (v.factor 1 N (2 ^ 512)))) notes
  have r := b'.trans (add_le_add (Real.sqrt_le_sqrt l) le_rfl)
  have h3 := Count.toEarly P I n qS U w qI 𝒜 giv
  have h4 := root_mono l b'
  exact ⟨by linarith, r⟩

theorem boundRules_of (hS : Count.Splits) (hL : Count.FromLate) (hK : Answered.BoundRules) : Count.BoundRules := by
  intro P I _ W eS μ n qS U w qI 𝒜 v fit hI hA hv
  have giv : Given P I (2 * qS + n) U w qI (Leak.spread P I n U 𝒜) := ⟨hI, Leak.moves_spread hA⟩
  have hv' := Leak.rules_spread (n := n) hI hA hv
  obtain ⟨a, a0⟩ := Count.toCores hL (n := n) giv hv'
  have core : ∑ u ∈ Finset.range U, Answered.chance (signer P) (Leak.toCoreOn P I n U u (Leak.spread P I n U 𝒜)) ≤
      ∑ u ∈ Finset.range U, Answered.side (signer P) W eS μ (((v.under id (Leak.extra P qS qI)).under (fun k => max k 2)
        (own P n (2 * qS + n) w qI)).set 1 (4 * P.cap + 8 * w + 6) P.cap (P.cap * μ)) (Leak.toCore P I n U u 𝒜) :=
    Finset.sum_le_sum fun u _ =>
      hK (signer P) W eS μ fit _ w _ (Leak.coreRulesC giv hv' u).2 (Leak.coreRulesC giv hv' u).1
  have b := root_mono (add_le_add (add_le_add (add_le_add core le_rfl) le_rfl) le_rfl) a0
  have c := hS P I n qS U w 𝒜 hA
  have z := Leak.clash_leC (n := n) giv hv'.1
  have z0 : 0 ≤ (Leak.clashGameC P I n U).chance (Leak.spread P I n U 𝒜) := Hop.chance_nonneg _ _
  unfold Count.rulesSide
  dsimp only at a b ⊢
  linarith
theorem bound_of (hS : Count.Splits) (hL : Count.FromLate) (hK : Answered.Bound) : Count.Bound := by
  intro P I _ W eS μ n q₀ qS₀ U w qI 𝒜 fit hI hA hq
  have mv := Leak.moves_spread (n := n) hA
  have c := hS P I n qS₀ U w 𝒜 hA
  have cnt : Counted P I (Leak.spread P I n U 𝒜) (q₀ + Leak.extra P qS₀ qI) (2 * qS₀ + n) U w :=
    fun i => ⟨Leak.oracles_spread hI hA hq i, mv i⟩
  unfold Count.classicalSide
  generalize q₀ + Leak.extra P qS₀ qI = q at *
  generalize 2 * qS₀ + n = qS at *
  have hv : (Rules.counted q).Bounds Move.isOracle (Leak.spread P I n U 𝒜) :=
    (rulesMeet _ _ _ _ Move.isOracle).1 _ q fun i => Prog.Calls.law (cnt i).1
  obtain ⟨a, -⟩ := Count.toCores hL (n := n) ⟨hI, mv⟩ hv
  have core : ∑ u ∈ Finset.range U, Answered.chance (signer P) (Leak.toCoreOn P I n U u (Leak.spread P I n U 𝒜)) ≤
      ∑ u ∈ Finset.range U, Answered.side (signer P) W eS μ
        (P.cap * ((calls P n q qS w qI : ℝ) + 4 * P.cap + 8 * w + 6) * μ) (Leak.toCore P I n U u 𝒜) :=
    Finset.sum_le_sum fun u _ => hK (signer P) W eS μ fit _ _ w (Leak.countsC hI cnt u).1 (Leak.countsC hI cnt u).2
  have c0 : 0 ≤ ∑ u ∈ Finset.range U, Answered.chance (signer P) (Leak.toCoreOn P I n U u (Leak.spread P I n U 𝒜)) :=
    Finset.sum_nonneg fun u _ => ENNReal.toReal_nonneg
  set m : ℕ := own P n qS w qI with hm
  set N : ℕ := calls P n q qS w qI with hN'
  have hNm : ((1 : ℕ) : ℝ) * q + m = N := by simp only [hN', hm, calls, own]; push_cast; ring
  have mN : (m : ℝ) ≤ N := by rw [← hNm]; have : (0 : ℝ) ≤ q := q.cast_nonneg; push_cast; linarith
  have col : (Rules.counted q).collide 1 m (1 / 2 ^ 512) = (N : ℝ) * (N - 1) / 2 * (1 / 2 ^ 512) := by
    simp only [Rules.counted, Gains.counted, hNm]
  have fac : (Rules.counted q).factor 1 m (2 ^ 512) = (N : ℝ) * (N - 1) / 2 * (1 / 2 ^ 512) := by
    simp only [Rules.counted, Gains.counted, hNm, Nat.cast_pow, Nat.cast_ofNat, mul_one_div]
  have hid : (Rules.counted q).hideE 1 m (handles P U / 2 ^ 384) = N * (handles P U / 2 ^ 384) := by
    simp only [Rules.counted, Gains.counted, hNm]
  have hX : (Rules.counted q).hideX 1 m (handles P U / 2 ^ 384) = 0 := rfl
  have h0 : 0 ≤ handles P U := by unfold handles; positivity
  have N0 : (0 : ℝ) ≤ N := N.cast_nonneg
  have m0 : (0 : ℝ) ≤ m := m.cast_nonneg
  have e385 : (2 : ℝ) ^ 385 = 2 * 2 ^ 384 := pow_succ' 2 384
  rw [col, fac, hid, hX, add_zero, e385] at a
  have p0 := pair_nonneg N
  have x0 : (0 : ℝ) < 2 ^ 384 := by positivity
  have y0 : (0 : ℝ) < 2 ^ 512 := by positivity
  generalize (2 : ℝ) ^ 384 = x at *
  generalize (2 : ℝ) ^ 512 = y at *
  generalize handles P U = H at *
  rw [Real.sq_sqrt (add_nonneg (add_nonneg (add_nonneg c0 (mul_nonneg N0 (div_nonneg h0 x0.le)))
    (mul_nonneg (div_nonneg p0 two_pos.le) (div_nonneg one_pos.le y0.le))) (div_nonneg (mul_nonneg m0 h0) y0.le))] at a
  have z : 0 ≤ (N : ℝ) * (N - 1) / 2 * (1 / y) := mul_nonneg (div_nonneg p0 two_pos.le) (div_nonneg one_pos.le y0.le)
  have b1 : 3 * ((N : ℝ) * (N - 1) / 2 * (1 / y)) + m * H / y ≤ N * (2 * N + H) / y := by
    rw [show 3 * ((N : ℝ) * (N - 1) / 2 * (1 / y)) + m * H / y = (3 * (N * (N - 1) / 2) + m * H) / y by ring]
    exact div_le_div_of_nonneg_right (by nlinarith [mul_le_mul_of_nonneg_right mN h0]) y0.le
  have b2 : H ^ 2 / (2 * x) + N * (H / x) ≤ H * (N + H) / x := by
    rw [show H ^ 2 / (2 * x) + N * (H / x) = (H ^ 2 / 2 + N * H) / x by field_simp]
    exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg H]) x0.le
  dsimp only
  linarith
end Nilas.Count
