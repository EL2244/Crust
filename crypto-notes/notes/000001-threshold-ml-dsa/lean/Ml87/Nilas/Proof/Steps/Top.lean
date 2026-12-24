import Ml87.Nilas.Proof.Steps.Plan
import Ml87.Nilas.Proof.Numbers
import Ml87.Common.Tools.Mean
-- A copy of `Nilas.Proof.Steps.Top` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # The bounds that pay each rule on commitments once, from the steps -/
noncomputable section
namespace Nilas.Steps
open Common Common.Hop ShortLived Classical Function Nilas.Plan

/-- The steps down to the one-signer games. -/
def ToCores : Prop := ∀ (P : Params) (I : SigScheme Bytes fun _ => Out) [Inhabited I.Sig] (n qS U w qI : ℕ)
  (𝒜 : Adversary P I) (v : Rules), Given P I qS U w qI 𝒜 → v.Bounds Move.isOracle 𝒜 →
  let m := own P n qS w qI
  let root := √(∑ u ∈ Finset.range U, ShortLived.chance (signer P) (toCore P I n U u 𝒜) +
    v.hideE 1 m (handles P U / 2 ^ 384) + v.factor 1 m (2 ^ 512) + m * handles P U / 2 ^ 512) +
    v.hideX 1 m (handles P U / 2 ^ 384)
  chance P I n 𝒜 ≤ outside P I n w 𝒜 + 2 * v.collide 1 m (1 / 2 ^ 512) + handles P U ^ 2 / 2 ^ 385 + root ^ 2 ∧ 0 ≤ root

theorem toCores_of (hS : Splits) (hC : Collides) (hE : ToEarly) (hV : Veiled.Veiling) (hG : Guesses)
    (hD : Veiled.Deferring) (hL : FromLate) (hB : BoxCounts) : ToCores := by
  intro P I _ n qS U w qI 𝒜 v giv bounds
  obtain ⟨prof, own₀, msgs⟩ := hB P I n qS U w qI 𝒜 (Finset.range U) giv
  have sends : Sends Move.isOracle 𝒜 qS := fun i => (giv.2 i).1.law
  obtain ⟨-, -, mono⟩ := owns _ _ _ _ _ _ _ _ (toBox P I U n (Finset.range U)) Move.isOracle (onBelow Veiled.Call.isAsk) 𝒜 qS sends
  obtain ⟨pass, -, -⟩ := passes _ _ _ _ _ _ _ _ (toBox P I U n (Finset.range U)) Move.isOracle Veiled.Call.isAsk _ prof
  set N := own P n qS w qI with hN
  have big : 2 * ((P.T + 1) * qS + 2) ≤ N := by
    rw [hN, own]; nlinarith [Nat.zero_le (n * (20 + 6 * P.T + qI)), Nat.zero_le ((w + P.T) * (12 + qI)),
      Nat.zero_le (qS * P.T), Nat.zero_le (qS * qI)]
  have ne : Nonempty (toBox P I U n (Finset.range U)).σ := ⟨(((0, 0), []), ⟨[], [], fun _ => none, 0, []⟩)⟩
  have under := pass ne 𝒜 v.toGains (N - 2 * ((P.T + 1) * qS + 2)) (mono _ _ (Nat.zero_le _) own₀) bounds.1
  have seeds : (Fintype.card Seed : ℝ) = 2 ^ 384 := by
    simpa only [ENNReal.toReal_natCast, ENNReal.toReal_pow, ENNReal.toReal_ofNat] using congrArg ENNReal.toReal card_Seed
  have digs : Fintype.card Dig = 2 ^ 512 := by exact_mod_cast card_Dig
  have hands : (Fintype.card (Handle P U) : ℝ) = handles P U := by simp [handles]
  obtain ⟨b, b'⟩ := hV (Handle P U) Label Seed Dig Pair (Label.Pd P.b) (2 ^ 512) _ (2 * ((P.T + 1) * qS + 2)) _ _
    (Nat.pow_pos two_pos) digs.ge msgs le_rfl under
  have e : 2 * ((P.T + 1) * qS + 2) + 1 * (N - 2 * ((P.T + 1) * qS + 2)) = N := by omega
  have e' : (2 : ℝ) * 2 ^ 384 = 2 ^ 385 := (pow_succ' 2 384).symm
  simp only [Gains.under, max_self, e, seeds, e', hands, Nat.cast_pow, Nat.cast_ofNat] at b b'
  have late : (lateBox P U ∅).chance ((toBox P I U n (Finset.range U)).run 𝒜) ≤
      ∑ u ∈ Finset.range U, ShortLived.chance (signer P) (toCore P I n U u 𝒜) :=
    (hG P I n U 𝒜).trans (Finset.sum_le_sum fun u _ =>
      (hD (Handle P U) Label Seed Dig Pair (Label.Pd P.b) {h | h.1.val = u} _).trans (hL P I n U u 𝒜))
  have h0 : 0 ≤ handles P U := mul_nonneg U.cast_nonneg (add_nonneg P.cap.cast_nonneg one_pos.le)
  have notes : (((P.T + 1) * qS : ℕ) : ℝ) * handles P U / 2 ^ 512 ≤ N * handles P U / 2 ^ 512 :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (by omega)) h0) (pow_pos two_pos 512).le
  have l := add_le_add (add_le_add (add_le_add late (le_refl (v.hideE 1 N (handles P U / 2 ^ 384))))
    (le_refl (v.factor 1 N (2 ^ 512)))) notes
  have r := b'.trans (add_le_add (Real.sqrt_le_sqrt l) le_rfl)
  have h1 := hS P I n qS U w qI 𝒜 giv
  have h2 := hC P I n qS U w qI 𝒜 v giv bounds
  have h3 := hE P I n qS U w qI 𝒜 giv
  have h4 := root_mono l b'
  rw [← hN] at h2
  exact ⟨by linarith, r⟩

theorem boundRules_of (hT : ToCores) (hR : CoreRules) (hK : ShortLived.BoundRules) : BoundRules := by
  intro P I _ W eS μ n qS U w qI 𝒜 v fit hI hA hv
  have giv : Given P I qS U w qI 𝒜 := ⟨hI, hA⟩
  obtain ⟨a, a0⟩ := hT P I n qS U w qI 𝒜 v giv hv
  have core : ∑ u ∈ Finset.range U, ShortLived.chance (signer P) (toCore P I n U u 𝒜) ≤ ∑ u ∈ Finset.range U,
      ((v.under (fun k => max k 2) (own P n qS w qI)).set 1 (4 * P.cap + 8 * w + 4) P.cap (P.cap * μ) +
        latticeAt P I W eS n U u 𝒜) := Finset.sum_le_sum fun u _ =>
    (hK (signer P) W eS μ fit (toCore P I n U u 𝒜) w _ (hR P I n qS U w qI 𝒜 v giv hv u).2
      (hR P I n qS U w qI 𝒜 v giv hv u).1).trans (add_assoc ..).le
  exact a.trans (add_le_add le_rfl (root_mono (add_le_add (add_le_add (add_le_add core le_rfl) le_rfl) le_rfl) a0))

theorem bound_of (hT : ToCores) (hN : Counts) (hK : ShortLived.Bound) (hM : Hop.RulesMeet) : Bound := by
  intro P I _ W eS μ n q qS U w qI 𝒜 fit hI hA
  have giv : Given P I qS U w qI 𝒜 := ⟨hI, fun i => ⟨(hA i).2.1, (hA i).2.2.1, (hA i).2.2.2⟩⟩
  have hv : (Rules.counted q).Bounds Move.isOracle 𝒜 :=
    (hM _ _ _ _ Move.isOracle).1 𝒜 q fun i => Prog.Calls.law (hA i).1
  obtain ⟨a, -⟩ := hT P I n qS U w qI 𝒜 _ giv hv
  have core : ∑ u ∈ Finset.range U, ShortLived.chance (signer P) (toCore P I n U u 𝒜) ≤ ∑ u ∈ Finset.range U,
      (P.cap * ((calls P n q qS w qI : ℝ) + 4 * P.cap + 8 * w + 4) * μ + latticeAt P I W eS n U u 𝒜) :=
    Finset.sum_le_sum fun u _ => (hK (signer P) W eS μ fit (toCore P I n U u 𝒜) _ w (hN P I n q qS U w qI 𝒜 hI hA u).1
      (hN P I n q qS U w qI 𝒜 hI hA u).2).trans (add_assoc ..).le
  have c0 : 0 ≤ ∑ u ∈ Finset.range U, ShortLived.chance (signer P) (toCore P I n U u 𝒜) :=
    Finset.sum_nonneg fun u _ => Plan.chance_nonneg _ _
  unfold classicalSide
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
  have b1 : 3 * ((N : ℝ) * (N - 1) / 2 * (1 / y)) + m * H / y ≤ N * (2 * N + H) / y := by
    rw [show 3 * ((N : ℝ) * (N - 1) / 2 * (1 / y)) + m * H / y = (3 * (N * (N - 1) / 2) + m * H) / y by ring]
    exact div_le_div_of_nonneg_right (by nlinarith [mul_le_mul_of_nonneg_right mN h0]) y0.le
  have b2 : H ^ 2 / (2 * x) + N * (H / x) ≤ H * (N + H) / x := by
    rw [show H ^ 2 / (2 * x) + N * (H / x) = (H ^ 2 / 2 + N * H) / x by field_simp]
    exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg H]) x0.le
  dsimp only
  linarith
end Nilas.Steps
