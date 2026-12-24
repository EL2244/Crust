import Pingo.Statement.Looped
import Pingo.Relation.Proof.Joins
import Pingo.Scores.Proof.Cheaters
/-! The closed forms of the ends, and the figures of the loop. -/
noncomputable section
namespace Pingo.Game.Looped
open Classical Finset Real Common Coin Relation Scores Pingo.Looped
open scoped RealInnerProductSpace

theorem product_le {r : Row} {c M O} {x : Early} (hO : Near near M O) (p : x.Proper r c) :
    |x.product r c M| ≤ r.Bt * (2 ^ 13 + 8) * (2 ^ 24 + 504) := by
  have hk := norm_keyOf p.2
  have ha : ‖real x.a‖ ≤ 8200 := by exact_mod_cast norm_real_le (b := 8200) (p.1.trans (by norm_num))
  have hw := hO (real x.a)
  set w : Glaze.Vec 257 := WithLp.toLp 2 fun i => ∑ t, (M i t : ℝ) / 2 ^ 24 * real x.a t with hwd
  have ψ : (x.product r c M : ℝ) = 2 ^ 24 * ⟪real (keyOf r c x.kappa), w⟫ := by
    rw [Early.product, hwd, PiLp.inner_apply, mul_sum]
    push_cast
    refine sum_congr rfl fun i _ => ?_
    simp only [real, RCLike.inner_apply, conj_trivial, mul_sum, sum_mul]
    exact sum_congr rfl fun t _ => by ring
  have n : ‖w‖ ≤ (1 + 3 / 10 ^ 5) * 8200 := by
    have := norm_sub_norm_le w (O (real x.a))
    rw [O.norm_map] at this
    rw [near] at hw
    linarith
  have : |(x.product r c M : ℝ)| ≤ r.Bt * (2 ^ 13 + 8) * (2 ^ 24 + 504) := by
    have bt : (0 : ℝ) ≤ r.Bt := Nat.cast_nonneg _
    have := (abs_real_inner_le_norm _ _).trans (mul_le_mul hk n (norm_nonneg _) bt)
    rw [ψ, abs_mul, abs_of_pos (by positivity)]
    nlinarith
  exact_mod_cast this

theorem ends_at {r : Row} (h : Tuned r) {c M σ} {x : Early} (p : x.Proper r c) : (allowed r c M σ (some x)).Nonempty ∧
    upperEnd r c M σ x = sSup (allowed r c M σ (some x)) ∧ lowerEnd r c M σ x = sInf (allowed r c M σ (some x)) := by
  obtain ⟨lo, hi⟩ := (formula_holds r c M σ x h).2.1 p
  have ne : (allowed r c M σ (some x)).Nonempty := ⟨_, (confined_holds r c M σ _).2.2.1 _ lo⟩
  rw [least, if_pos ne] at lo
  rw [largest, if_pos ne] at hi
  exact ⟨ne, (WithBot.coe_eq_coe.1 hi).symm, (WithTop.coe_eq_coe.1 lo).symm⟩

theorem upperEnd_le {r : Row} (h : Tuned r) {c M σ O} {x : Early} (hO : Near near M O) (p : x.Proper r c) :
    upperEnd r c M σ x ≤ most r := by
  obtain ⟨ne, e, -⟩ := ends_at (M := M) (σ := σ) h p
  obtain ⟨-, ϱ, h0, h1, h2⟩ := bracket_holds r c M σ x h _ (e ▸ ne.csSup_mem (allowed_finite ..))
  have H : (ends (x.top σ) : ℤ) ≤ 98377 := by
    have l : x.top σ < 16 := (card_filter_le (Icc 1 15) _).trans_lt (by simp)
    exact_mod_cast (ends_mem ⟨_, l⟩).2
  have a := abs_le.1 ((abs_mul ϱ (x.product r c M)).trans_le
    (mul_le_mul ((abs_of_nonneg h0).trans_le (h1.trans H)) (product_le hO p) (abs_nonneg _) (by norm_num)))
  rw [most, Int.le_ediv_iff_mul_le (by norm_num)]
  rw [Early.product] at a
  linarith [(abs_le.1 h2).2, a.1]

theorem closedEnds_on (Γ : Family) (C : Finset (Party Γ)) (A : Team Γ) (e ω c) (tu : Tuned Γ.row) :
    (∀ j n, Proves e ω c j n ↔ n ∈ provable e ω c j) ∧ (Able C A e ω c ↔ Open C A e ω c) ∧
    (Able C A e ω c → roof C A e ω c = top C A e ω c ∧ ground C A e ω c = bottom C A e ω c ∧
      (Nearby Γ.tw → roof C A e ω c ≤ #(A.1 ∩ C) * most Γ.row)) := by
  have one (j n) : Proves e ω c j n ↔ n ∈ provable e ω c j := by
    rw [Proves, provable]
    split_ifs with v
    · simp [v]
    rcases e j with _ | x
    · exact ⟨fun h => by simp at h, fun ⟨_, _, h, _⟩ => nomatch h⟩
    · simp only [v, mem_allowed tu, not_false_eq_true, true_and, Option.mem_def, Option.some.injEq, exists_eq_left', mem_Icc,
        and_assoc]
  refine ⟨one, forall₂_congr fun j _ => ⟨fun ⟨v, x, hx, p⟩ => ?_, fun ⟨n, hn⟩ => ?_⟩, fun a => ⟨sum_congr rfl fun j hj => ?_,
    sum_congr rfl fun j hj => ?_, fun nb => ?_⟩⟩
  · rw [provable, if_neg v, hx]; exact (ends_at tu p).1
  · obtain ⟨v, x, hx, p, -⟩ := (one j n).2 hn
    exact ⟨v, x, hx, p⟩
  · obtain ⟨v, x, hx, p⟩ := a j hj
    rw [provable, if_neg v, hx]; exact (ends_at tu p).2.1
  · obtain ⟨v, x, hx, p⟩ := a j hj
    rw [provable, if_neg v, hx]; exact (ends_at tu p).2.2
  · rw [roof, ← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun j hj => ?_
    obtain ⟨v, x, hx, p⟩ := a j hj
    rw [hx]; exact upperEnd_le tu (nb _ v) p
theorem closedEnds : ClosedEnds := fun Γ C A e ω c hr => closedEnds_on Γ C A e ω c (Proof.tuned_of hr)

/-- The test of depth in rational numbers. -/
def Room (r : Row) (k j : ℕ) : Prop :=
  let b : ℚ := r.Bt / 2 ^ 14; let h : ℚ := r.active - j
  let y : ℚ := (r.v0 - j * most r + 256 * k : ℤ) - h * (27077 / 10 ^ 7 * b ^ 2 / 2 + 1001 / 1000)
  0 ≤ h ∧ 0 ≤ y ∧ 125 * h * b ^ 2 ≤ y ^ 2

theorem rooms : ∀ x ∈ rows.zip depths, x.2 ≤ 14 ∧ ∀ j ∈ range (x.1.f + 1), Room x.1 x.2 j := by
  unfold Room most
  decide +kernel

theorem deep_of {r : Row} {k k' : ℕ} (h : ∀ j ∈ range (r.f + 1), Room r k j) (hk : k ≤ k') : Deep r k' := fun j hj => by
  obtain ⟨h0, h1, h2⟩ := h j (mem_range.2 (by omega))
  have a0 := (Rat.cast_le (K := ℝ)).2 h0; have a1 := (Rat.cast_le (K := ℝ)).2 h1; have a2 := (Rat.cast_le (K := ℝ)).2 h2
  push_cast at a0 a1 a2 ⊢
  have k0 : (k : ℝ) ≤ k' := by exact_mod_cast hk
  obtain ⟨-, d1⟩ := Proof.delta_mem
  have d := Coin.Proof.delta_pos
  set b : ℝ := r.Bt / 2 ^ 14 with hb
  set n : ℝ := r.active - j
  set x : ℝ := r.v0 - j * most r
  have e : dev r = b * delta := by rw [dev, varpi, hb]; field_simp
  have s : √(125 * n) * b ≤ x + 256 * k - n * (27077 / 10 ^ 7 * b ^ 2 / 2 + 1001 / 1000) :=
    (abs_le_of_sq_le_sq' (by rwa [mul_pow, sq_sqrt (by positivity)]) a1).2
  have t : n * (delta * b ^ 2 / 2) ≤ n * (27077 / 10 ^ 7 * b ^ 2 / 2) := by gcongr; linarith
  have : √(125 * n) * b + n * (delta * b ^ 2 / 2 + 1.001) ≤ x + 256 * k' := by linarith
  rw [e]
  nlinarith [mul_le_mul_of_nonneg_right this d.le]

theorem one_le_price (k : ℕ) {n : ℕ} (hn : 0 < n) : 0 < 1 - exp (-n / (2 ^ k + 1) : ℝ) ∧ 1 ≤ price k n := by
  have a : exp (-n / (2 ^ k + 1) : ℝ) < 1 := exp_lt_one_iff.2 (div_neg_of_neg_of_pos (by simpa using hn) (by positivity))
  refine ⟨sub_pos.2 a, (one_le_div (sub_pos.2 a)).2 ?_⟩
  linarith [exp_pos (-n / (2 ^ k + 1) : ℝ), (by positivity : (0 : ℝ) < 2⁻¹ ^ 90)]

theorem depthsHold : Depths := by
  refine ⟨rfl, fun x hx => ⟨(rooms x hx).1, fun k hk => deep_of (rooms x hx).2 hk⟩, fun k n h => ?_⟩
  obtain ⟨p, o⟩ := one_le_price k (n := n) (lt_of_lt_of_le (by positivity) h)
  refine ⟨o, (div_le_iff₀ p).2 ?_⟩
  have a : exp (-n / (2 ^ k + 1) : ℝ) ≤ exp (-1) ^ 64 := by
    rw [← exp_nat_mul, exp_le_exp, div_le_iff₀ (by positivity)]
    have : (64 : ℝ) * (2 ^ k + 1) ≤ n := by exact_mod_cast h
    push_cast; linarith
  have b : exp (-1 : ℝ) ^ 64 ≤ 0.3678794412 ^ 64 := pow_le_pow_left₀ (exp_pos _).le exp_neg_one_lt_d9.le _
  have c : (0.3678794412 : ℝ) ^ 64 ≤ 2⁻¹ ^ 92 := by norm_num
  have := a.trans (b.trans c)
  nlinarith
end Pingo.Game.Looped
