import Ml87.Glaze.Joined.Proof.Figures.Program
import Ml87.Glaze.Joined.Proof.Figures.OneCheater
-- A copy of `Glaze.Joined.Proof.Figures.Moments` at the constants of ML-DSA-87.
/-! # The lines lie above the scores, and the program gives their moments -/
noncomputable section
namespace Glaze.Game.Joined.Qty
open MeasureTheory ProbabilityTheory Real Finset Glaze.Proof.Table Pingo.Scores.Proof Glaze.Game.Qty
open scoped Nat

def Piece.line (p : Piece) (u : ℝ) : ℝ := (729 * p.α * u + p.γ) / 3 ^ 19
def tent : List Piece → ℝ → ℝ
  | [], _ => 0
  | p :: P, u => if u ≤ p.k₁ / 729 then p.line u else tent P u
def Side.H (S : Side) (s : ℕ) : ℝ → ℝ := tent (S.pieces s)
theorem measurable_tent : ∀ P, Measurable (tent P)
  | [] => measurable_const
  | p :: P => Measurable.ite measurableSet_Iic (by unfold Piece.line; fun_prop) (measurable_tent P)
theorem chain_mem : ∀ {P : List Piece} {a : ℤ}, chain a P = true → a ≤ 729 ∧ ∀ p ∈ P, a ≤ p.k₀ ∧ p.k₀ ≤ p.k₁ ∧ p.k₁ ≤ 729
  | [], a, h => by simp [chain] at h; simp [h]
  | p :: P, a, h => by
    simp only [chain, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨h1, h2⟩ := chain_mem h.2
    refine ⟨by omega, fun q hq => ?_⟩
    rcases List.mem_cons.1 hq with rfl | hq
    · omega
    · have := h2 q hq; omega
theorem tent_at : ∀ {P : List Piece} {a : ℤ} {u : ℝ}, chain a P = true → a / 729 < u ∨ a / 729 ≤ u ∧ a < 729 → u ≤ 1 →
    ∃ p ∈ P, u ∈ Set.Icc (p.k₀ / 729 : ℝ) (p.k₁ / 729) ∧ tent P u = p.line u
  | [], a, u, h, h1, h2 => by
    simp only [chain, decide_eq_true_eq] at h
    subst h
    rcases h1 with h1 | h1
    · norm_num at h1; linarith
    · omega
  | p :: P, a, u, h, h1, h2 => by
    simp only [chain, Bool.and_eq_true, decide_eq_true_eq] at h
    by_cases c : u ≤ p.k₁ / 729
    · exact ⟨p, List.mem_cons_self, ⟨h.1.1 ▸ h1.elim le_of_lt And.left, c⟩, if_pos c⟩
    · obtain ⟨q, hq, e⟩ := tent_at h.2 (.inl (not_le.1 c)) h2
      exact ⟨q, List.mem_cons_of_mem _ hq, e.1, (if_neg c).trans e.2⟩
theorem le_peakQ {l h τ x : ℚ} {r : ℝ} (hr : r ∈ Set.Icc (l : ℝ) h) : r * x - τ * r ^ 2 / 2 ≤ peakQ l h τ x := by
  obtain ⟨r1, r2⟩ := hr
  rw [peakQ]
  split_ifs with c
  · have t : (0 : ℝ) < τ := by exact_mod_cast c.1
    push_cast
    rw [le_div_iff₀ (by positivity)]; nlinarith [sq_nonneg (x - τ * r)]
  push_cast
  by_cases t : 0 < τ
  · have t' : (0 : ℝ) < τ := by exact_mod_cast t
    rcases not_and_or.1 (fun z => c ⟨t, z⟩) with z | z
    · have z : (x : ℝ) ≤ τ * l := by exact_mod_cast (not_le.1 z).le
      exact le_max_of_le_left (by nlinarith [mul_nonneg (sub_nonneg.2 r1) (sub_nonneg.2 z), mul_nonneg t'.le (sq_nonneg (r - l))])
    · have z : (τ * h : ℝ) ≤ x := by exact_mod_cast (not_le.1 z).le
      exact le_max_of_le_right (by nlinarith [mul_nonneg (sub_nonneg.2 r2) (sub_nonneg.2 z), mul_nonneg t'.le (sq_nonneg (r - h))])
  · have t' : (τ : ℝ) ≤ 0 := by exact_mod_cast not_lt.1 t
    have q := mul_nonneg (neg_nonneg.2 t') (mul_nonneg (sub_nonneg.2 r1) (sub_nonneg.2 r2))
    rcases le_total (x - τ * (l + h) / 2 : ℝ) 0 with z | z
    · exact le_max_of_le_left (by nlinarith [mul_nonneg (sub_nonneg.2 r1) (neg_nonneg.2 z)])
    · exact le_max_of_le_right (by nlinarith [mul_nonneg (sub_nonneg.2 r2) z])
variable {S : Side}
theorem le_need (b0 : 0 < S.b) {s : ℕ} {r β : ℝ} (hr : r ∈ Set.Icc (lo s) (hi s)) (r0 : 0 ≤ r) (hβ : β ∈ Set.Icc (S.b' : ℝ) S.b) (k : ℤ) :
    r * (β * (k / 729)) - S.τ * r ^ 2 / 2 + S.c ≤ S.b * (S.need s k / 3 ^ 19) := by
  have b0' : (0 : ℝ) < S.b := by exact_mod_cast b0
  have hr' : r ∈ Set.Icc (loQ s : ℝ) (hiQ s) := by simpa [loQ, hiQ, lo, hi] using hr
  have p := le_peakQ (τ := S.τ) (x := S.b * k / 729) hr'
  have q := le_peakQ (τ := S.τ) (x := S.b' * k / 729) hr'
  have m := (Rat.cast_le (K := ℝ)).2 (le_max_right 0 ((max (peakQ (loQ s) (hiQ s) S.τ (S.b * k / 729)) (peakQ (loQ s) (hiQ s) S.τ (S.b' * k / 729)) + S.c) / S.b * 3 ^ 19))
  rw [← Side.need] at m
  push_cast at p q m
  rw [← le_div_iff₀ (by positivity), div_le_iff₀' b0'] at m
  refine le_trans (add_le_add_left ?_ _) m
  rcases le_total 0 (k : ℝ) with z | z
  · exact le_max_of_le_left (le_trans (by nlinarith [mul_nonneg (mul_nonneg r0 z) (sub_nonneg.2 hβ.2)]) p)
  · exact le_max_of_le_right (le_trans (by nlinarith [mul_nonneg (mul_nonneg r0 (neg_nonneg.2 z)) (sub_nonneg.2 hβ.1)]) q)
/-- What the check says of a piece. -/
structure Fit (S : Side) (s : ℕ) (p : Piece) : Prop where
  ends : (S.need s p.k₀ : ℝ) ≤ p.α * p.k₀ + p.γ ∧ (S.need s p.k₁ : ℝ) ≤ p.α * p.k₁ + p.γ
  signs : 0 ≤ p.α ∧ 0 ≤ p.γ ∧ 0 ≤ p.α * p.k₀ + p.γ ∧ 0 ≤ p.α * p.k₁ + p.γ
  size : 10 * p.α ≤ 236 * 3 ^ 13 ∧ 2 * p.γ ≤ 7 * 3 ^ 19
theorem valid_at (h : S.valid = true) {s : ℕ} (hs : s < 63) : chain (-729) (S.pieces s) = true ∧ ∀ p ∈ S.pieces s, Fit S s p := by
  simp only [Side.valid, Side.fits, List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨(h s hs).1, fun p hp => ?_⟩
  obtain ⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, f⟩ := (h s hs).2 p hp
  have z (k : ℤ) : 0 ≤ S.need s k := le_max_left ..
  exact ⟨⟨by exact_mod_cast a, by exact_mod_cast b⟩, ⟨c, e, by exact_mod_cast (z _).trans a, by exact_mod_cast (z _).trans b⟩, d, f⟩
theorem majors (h : S.valid = true) (b0 : 0 < S.b) : Majors S.b S.b' S.τ S.c S.H := by
  have b0' : (0 : ℝ) < S.b := by exact_mod_cast b0
  refine ⟨fun _ => measurable_tent _, fun s hs u hu => ?_, fun s hs r hr β hβ u hu => ?_⟩ <;>
    obtain ⟨p, hp, ⟨u0, u1⟩, e⟩ := tent_at (valid_at h hs).1 (.inr ⟨by simpa using hu.1, by decide⟩) hu.2 <;>
    obtain ⟨⟨e0, e1⟩, ⟨a0, c0, -⟩, a1, c1⟩ := (valid_at h hs).2 p hp <;> rw [Side.H, e, Piece.line]
  · have a0 : (0 : ℝ) ≤ p.α := by exact_mod_cast a0
    have c0 : (0 : ℝ) ≤ p.γ := by exact_mod_cast c0
    have a1 : (10 * p.α : ℝ) ≤ 236 * 3 ^ 13 := by exact_mod_cast a1
    have c1 : (2 * p.γ : ℝ) ≤ 7 * 3 ^ 19 := by exact_mod_cast c1
    rw [abs_div, abs_of_pos (a := (3 : ℝ) ^ 19) (by positivity), div_le_iff₀ (by positivity)]
    refine (abs_add_le ..).trans ?_
    rw [abs_mul, abs_of_nonneg c0, abs_of_nonneg (by positivity)]
    nlinarith [abs_nonneg u]
  · have r0 := (ends hs).low.trans hr.1
    have q0 := (le_need b0 hr r0 hβ p.k₀).trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right e0 (by positivity)) b0'.le)
    have q1 := (le_need b0 hr r0 hβ p.k₁).trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right e1 (by positivity)) b0'.le)
    rcases le_total 0 (r * β - S.b * (729 * p.α / 3 ^ 19)) with z | z
    · nlinarith [mul_le_mul_of_nonneg_left u1 z]
    · nlinarith [mul_le_mul_of_nonpos_left u0 z]

/-! ## The recurrences -/
theorem below_spec {k u v : ℕ} (hu : (u : ℝ) = 1062882) (hv : (v : ℝ) = 531441 - k ^ 2) : ∀ f p I Q w : ℕ, (I : ℝ) = Q * 729 ^ (2 * p + 1) * ∫ x in (0 : ℝ)..k / 729, (1 - x ^ 2) ^ p → Q = (2 * p + 1)‼ → w = k * v ^ p →
    (below u v f p I Q w : ℝ) = (2 * (p + f) + 1)‼ * 729 ^ (2 * (p + f) + 1) * ∫ x in (0 : ℝ)..k / 729, (1 - x ^ 2) ^ (p + f)
  | 0, p, I, Q, w, hI, hQ, _ => by rw [below, hI, hQ, add_zero]
  | f + 1, p, I, Q, w, hI, hQ, hw => by
    simp only [below, keep_eq, Nat.mul_eq, Nat.add_eq]
    rw [below_spec hu hv f (p + 1) _ _ _ ?_ (by rw [hQ, show 2 * (p + 1) + 1 = 2 * p + 1 + 2 by ring, Nat.doubleFactorial_add_two, mul_comm]) (by rw [hw]; ring), add_assoc, add_comm 1]
    have d (t : ℝ) : HasDerivAt (fun t : ℝ => t * (1 - t ^ 2) ^ (p + 1)) ((2 * p + 3) * (1 - t ^ 2) ^ (p + 1) - (2 * p + 2) * (1 - t ^ 2) ^ p) t := by
      refine ((hasDerivAt_id t).mul (((hasDerivAt_pow 2 t).const_sub 1).pow (p + 1))).congr_deriv ?_
      simp only [Nat.add_sub_cancel, Pi.pow_apply, id]
      push_cast; ring
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := k / 729) (fun t _ => d t) (Continuous.intervalIntegrable (by fun_prop) _ _)
    rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, zero_mul, sub_zero, show 1 - (k / 729 : ℝ) ^ 2 = v / 729 ^ 2 by rw [hv]; ring, div_pow, ← pow_mul] at this
    push_cast
    rw [hI, hw, hu]; push_cast
    have e : (729 : ℝ) ^ (2 * (p + 1) + 1) = 729 * 729 ^ (2 * (p + 1)) := by ring
    have z : (729 : ℝ) ^ (2 * (p + 1)) ≠ 0 := by positivity
    have : (729 : ℝ) ^ (2 * (p + 1) + 1) * (k / 729 * (v ^ (p + 1) / 729 ^ (2 * (p + 1)))) = k * v ^ (p + 1) := by rw [e]; field_simp
    rename_i h
    linear_combination (-Q * 729 ^ (2 * (p + 1) + 1)) * h - Q * this
theorem upTo_spec {k : ℤ} (h : |k| ≤ 729) : (upTo k : ℝ) = 255‼ * 729 ^ 255 * ∫ x in (0 : ℝ)..k / 729, (1 - x ^ 2) ^ 127 := by
  have le : k.natAbs ^ 2 ≤ 531441 := (Nat.pow_le_pow_left (show k.natAbs ≤ 729 by have := abs_le.1 h; omega) 2).trans (by norm_num)
  have := below_spec (k := k.natAbs) (u := 1062882) (v := 531441 - k.natAbs ^ 2) (by norm_num) (by rw [Nat.cast_sub le]; push_cast; rfl) 127 0 k.natAbs 1 k.natAbs (by simp; ring) rfl (by simp)
  rw [upTo, Int.cast_mul, Int.cast_natCast, this]
  obtain ⟨n, rfl | rfl⟩ := k.eq_nat_or_neg
  · rcases n.eq_zero_or_pos with rfl | n0
    · simp
    · rw [Int.sign_natCast_of_ne_zero n0.ne']; simp
  · have neg := intervalIntegral.integral_comp_neg (a := 0) (b := n / 729) fun t : ℝ => (1 - t ^ 2) ^ 127
    simp only [neg_zero, even_two, Even.neg_pow] at neg
    rcases n.eq_zero_or_pos with rfl | n0
    · simp
    · rw [Int.sign_neg, Int.sign_natCast_of_ne_zero n0.ne', Int.cast_neg (n : ℤ), neg_div, intervalIntegral.integral_symm (-_) 0, Int.cast_natCast, ← neg]; simp
theorem moment_step (a c u₀ u₁ : ℝ) (k : ℕ) : let m (k : ℕ) := ∫ u in u₀..u₁, (a * u + c) ^ k * (1 - u ^ 2) ^ 127
    (k + 256) * m (k + 1) = k * (a ^ 2 - c ^ 2) * m (k - 1) + (2 * k + 256) * c * m k - a * ((a * u₁ + c) ^ k * (1 - u₁ ^ 2) ^ 128 - (a * u₀ + c) ^ k * (1 - u₀ ^ 2) ^ 128) := by
  intro m
  have d (t : ℝ) : HasDerivAt (fun t : ℝ => a * ((a * t + c) ^ k * (1 - t ^ 2) ^ 128)) (k * (a ^ 2 - c ^ 2) * ((a * t + c) ^ (k - 1) * (1 - t ^ 2) ^ 127) +
      (2 * k + 256) * c * ((a * t + c) ^ k * (1 - t ^ 2) ^ 127) - (k + 256) * ((a * t + c) ^ (k + 1) * (1 - t ^ 2) ^ 127)) t := by
    refine ((((((hasDerivAt_id t).const_mul a).add_const c).pow k).mul (((hasDerivAt_pow 2 t).const_sub 1).pow 128)).const_mul a).congr_deriv ?_
    simp only [Pi.pow_apply, id, show 128 - 1 = 127 from rfl, pow_succ (1 - t ^ 2) 127]
    generalize (1 - t ^ 2) ^ 127 = z
    cases k with
    | zero => push_cast; ring
    | succ k => rw [Nat.add_sub_cancel]; push_cast; ring
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := u₀) (b := u₁) (fun t _ => d t) (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at this
  simp only [m]; linarith
/-- The list `o` holds the list `l` plus the values `M`, as far as it goes. -/
def Adds (o l : List ℕ) (M : ℕ → ℝ) : Prop := ∀ j < o.length, j < l.length ∧ (o.getD j 0 : ℝ) = l.getD j 0 + M j
theorem Adds.trans {o l l' : List ℕ} {M M' : ℕ → ℝ} (h : Adds o l M) (h' : Adds l l' M') : Adds o l' fun j => M' j + M j := fun j hj =>
  ⟨(h' j (h j hj).1).1, by rw [(h j hj).2, (h' j (h j hj).1).2, add_assoc]⟩
theorem moments_spec {a c d d' η₀ η₁ w : ℕ} {M : ℕ → ℝ} {W₀ W₁ : ℝ}
    (rec : ∀ k : ℕ, (k + 256) * M (k + 1) = k * (d - d') * M (k - 1) + (2 * k + 256) * c * M k - a * (η₁ ^ k * W₁ - η₀ ^ k * W₀)) :
    ∀ (l : List ℕ) (k m n r₀ r₁ : ℕ), (k * m : ℝ) = k * M (k - 1) → n = M k → r₀ = η₀ ^ k * W₀ → r₁ = η₁ ^ k * W₁ →
      Adds (moments a c d d' η₀ η₁ w l k m n r₀ r₁) l fun j => w * M (k + j)
  | [], _, _, _, _, _, _, _, _, _ => fun j hj => by simp [moments] at hj
  | x :: l, k, m, n, r₀, r₁, hm, hn, h₀, h₁ => by
    simp only [moments, keep_eq, Nat.mul_eq, Nat.add_eq, Nat.sub_eq, Bool.cond_eq_ite, Nat.beq_eq]
    generalize Nat.div _ _ = n'
    split_ifs with e
    swap
    · exact fun j hj => by simp at hj
    have e := congrArg (Nat.cast (R := ℝ)) e
    push_cast at e
    have ih := moments_spec (w := w) rec l (k + 1) n n' (r₀ * η₀) (r₁ * η₁) (by rw [hn, Nat.add_sub_cancel]) (mul_left_cancel₀ (show (k + 256 : ℝ) ≠ 0 by positivity) (by
      rw [rec k, ← hn, ← h₀, ← h₁]; linear_combination e + (d - d') * hm)) (by push_cast; rw [h₀]; ring) (by push_cast; rw [h₁]; ring)
    rintro (_ | j) hj
    · simp [hn, mul_comm]
    · obtain ⟨p, q⟩ := ih j (by simpa using hj)
      exact ⟨by simpa using p, by simpa [add_assoc, add_comm 1] using q⟩
/-- The moments of a line on its interval. -/
def Piece.moment (p : Piece) (j : ℕ) : ℝ := ∫ u in (p.k₀ / 729 : ℝ)..p.k₁ / 729, p.line u ^ j * (1 - u ^ 2) ^ 127
theorem add_spec {s : ℕ} {p : Piece} (f : Fit S s p) (h : -729 ≤ p.k₀ ∧ p.k₀ ≤ p.k₁ ∧ p.k₁ ≤ 729) (Λ w : ℕ) (l : List ℕ) :
    Adds (p.add Λ w l) l fun j => w * (Λ * 729 ^ 256 * (3 ^ 19) ^ j * p.moment j) := by
  obtain ⟨-, ⟨a0, c0, e0, e1⟩, -⟩ := f
  have cast {x : ℤ} (h : 0 ≤ x) : (x.toNat : ℝ) = x := by exact_mod_cast congrArg (Int.cast (R := ℝ)) (Int.toNat_of_nonneg h)
  have sq {k : ℤ} (h : |k| ≤ 729) : ((531441 - k.natAbs ^ 2 : ℕ) : ℝ) = 729 ^ 2 * (1 - (k / 729) ^ 2) := by
    rw [Nat.cast_sub ((Nat.pow_le_pow_left (show k.natAbs ≤ 729 by have := abs_le.1 h; omega) 2).trans (by norm_num))]; push_cast; rw [Nat.cast_natAbs, Int.cast_abs, sq_abs]; ring
  have k0 : |p.k₀| ≤ 729 := abs_le.2 ⟨h.1, by omega⟩
  have k1 : |p.k₁| ≤ 729 := abs_le.2 ⟨by omega, h.2.2⟩
  have mo (j : ℕ) : (3 ^ 19) ^ j * p.moment j = ∫ u in (p.k₀ / 729 : ℝ)..p.k₁ / 729, (729 * p.α * u + p.γ) ^ j * (1 - u ^ 2) ^ 127 := by
    rw [Piece.moment, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun u _ => by simp only [Piece.line, div_pow]; field_simp
  simp only [Piece.add, forceN_eq, mul_assoc _ _ (p.moment _), mo]
  split_ifs with e
  swap
  · exact fun j hj => by simp at hj
  have up : (upTo p.k₁ - upTo p.k₀ : ℝ) = 255‼ * 729 ^ 255 * ∫ x in (p.k₀ / 729 : ℝ)..p.k₁ / 729, (1 - x ^ 2) ^ 127 := by
    rw [upTo_spec k0, upTo_spec k1, ← mul_sub, intervalIntegral.integral_interval_sub_left (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _)]
  have pos : 0 ≤ upTo p.k₁ - upTo p.k₀ := by
    rw [← Int.cast_nonneg_iff (R := ℝ), Int.cast_sub, up]
    have r0 : (-729 : ℝ) ≤ p.k₀ := by exact_mod_cast h.1
    have r1 : (p.k₀ : ℝ) ≤ p.k₁ := by exact_mod_cast h.2.1
    have r2 : (p.k₁ : ℝ) ≤ 729 := by exact_mod_cast h.2.2
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by norm_num) _)) (intervalIntegral.integral_nonneg (by linarith only [r1]) fun u hu =>
      pow_nonneg (sub_nonneg.2 ((sq_le_one_iff_abs_le_one u).2 (abs_le.2 ⟨by linarith only [hu.1, r0], by linarith only [hu.2, r2]⟩))) _)
  have r (k : ℤ) (hk : |k| ≤ 729) (η : ℕ) : ((Λ * (531441 - k.natAbs ^ 2) ^ 128 : ℕ) : ℝ) = η ^ 0 * (Λ * 729 ^ 256 * (1 - (k / 729) ^ 2) ^ 128) := by
    rw [Nat.cast_mul, Nat.cast_pow, sq hk, mul_pow, ← pow_mul, pow_zero, one_mul, mul_assoc]
  have n0 : ((Λ * 729 * (upTo p.k₁ - upTo p.k₀).toNat / 255‼ : ℕ) : ℝ) =
      Λ * 729 ^ 256 * ∫ u in (p.k₀ / 729 : ℝ)..p.k₁ / 729, (729 * p.α * u + p.γ) ^ 0 * (1 - u ^ 2) ^ 127 := by
    refine mul_right_cancel₀ (show ((255‼ : ℕ) : ℝ) ≠ 0 from Nat.cast_ne_zero.2 (Nat.doubleFactorial_pos _).ne') ?_
    rw [← Nat.cast_mul, e, Nat.cast_mul, Nat.cast_mul, cast pos, Int.cast_sub, up, pow_succ' 729 255, Nat.cast_ofNat]
    simp only [pow_zero, one_mul]
    generalize ((255‼ : ℕ) : ℝ) = A, (729 : ℝ) ^ 255 = B
    ring
  have r0 := r _ k0 (p.α * p.k₀ + p.γ).toNat
  have r1 := r _ k1 (p.α * p.k₁ + p.γ).toNat
  generalize Λ * (531441 - p.k₀.natAbs ^ 2) ^ 128 = x₀, Λ * (531441 - p.k₁.natAbs ^ 2) ^ 128 = x₁, Λ * 729 * (upTo p.k₁ - upTo p.k₀).toNat / 255‼ = x, (729 : ℝ) ^ 256 = Z at *
  have := moments_spec (a := 729 * p.α.toNat) (c := p.γ.toNat) (d := 729 * p.α.toNat * (729 * p.α.toNat) - p.γ.toNat * p.γ.toNat)
    (d' := p.γ.toNat * p.γ.toNat - 729 * p.α.toNat * (729 * p.α.toNat)) (w := w)
    (M := fun j => Λ * Z * ∫ u in (p.k₀ / 729 : ℝ)..p.k₁ / 729, (729 * p.α * u + p.γ) ^ j * (1 - u ^ 2) ^ 127) (fun k => by
      have r := moment_step (729 * p.α) p.γ (p.k₀ / 729) (p.k₁ / 729) k
      have dd (x y : ℕ) : (((x - y : ℕ) : ℝ) - (y - x : ℕ)) = x - y := by rcases le_total x y with c | c <;> simp [Nat.sub_eq_zero_of_le c, Nat.cast_sub c]
      rw [dd, cast e0, cast e1]
      simp only [Nat.cast_mul, Nat.cast_ofNat, cast a0, cast c0, Int.cast_add, Int.cast_mul]
      simp only [show ∀ k : ℝ, 729 * p.α * (k / 729) = p.α * k from fun k => by ring] at r
      generalize (1 - (p.k₀ / 729 : ℝ) ^ 2) ^ 128 = y₀, (1 - (p.k₁ / 729 : ℝ) ^ 2) ^ 128 = y₁ at *
      linear_combination Λ * Z * r) l 0 0 x x₀ x₁ (by simp) n0 r0 r1
  simpa only [zero_add] using this
theorem tent_moment (j : ℕ) : ∀ {P : List Piece} {a : ℤ}, chain a P = true → IntervalIntegrable (fun u => tent P u ^ j * (1 - u ^ 2) ^ 127) volume (a / 729) 1 ∧
    ∫ u in (a / 729 : ℝ)..1, tent P u ^ j * (1 - u ^ 2) ^ 127 = (P.map (·.moment j)).sum
  | [], a, h => by simp only [chain, decide_eq_true_eq] at h; simp [h]
  | p :: P, a, h => by
    simp only [chain, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨rfl, h1⟩, h2⟩ := h
    obtain ⟨i, e⟩ := tent_moment j h2
    have r1 : (p.k₀ / 729 : ℝ) ≤ p.k₁ / 729 := by gcongr
    have r2 : (p.k₁ / 729 : ℝ) ≤ 1 := by rw [div_le_one (by norm_num)]; exact_mod_cast (chain_mem h2).1
    have c1 : Set.EqOn (fun u => p.line u ^ j * (1 - u ^ 2) ^ 127) (fun u => tent (p :: P) u ^ j * (1 - u ^ 2) ^ 127) (Set.uIoc (p.k₀ / 729 : ℝ) (p.k₁ / 729)) := fun u hu => by
      rw [Set.uIoc_of_le r1] at hu; simp only [tent, if_pos hu.2]
    have c2 : Set.EqOn (fun u => tent P u ^ j * (1 - u ^ 2) ^ 127) (fun u => tent (p :: P) u ^ j * (1 - u ^ 2) ^ 127) (Set.uIoc (p.k₁ / 729 : ℝ) 1) := fun u hu => by
      rw [Set.uIoc_of_le r2] at hu; simp only [tent, if_neg (not_le.2 hu.1)]
    have i1 := (Continuous.intervalIntegrable (μ := volume) (u := fun u => p.line u ^ j * (1 - u ^ 2) ^ 127) (by unfold Piece.line; fun_prop) _ _).congr c1
    have i2 := i.congr c2
    refine ⟨i1.trans i2, ?_⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals i1 i2, List.map_cons, List.sum_cons, ← e, Piece.moment]
    exact congrArg₂ _ (intervalIntegral.integral_congr_ae (.of_forall c1)).symm (intervalIntegral.integral_congr_ae (.of_forall c2)).symm
theorem addAll_spec {s : ℕ} (Λ w : ℕ) : ∀ (P : List Piece) (l : List ℕ), (∀ p ∈ P, Fit S s p ∧ -729 ≤ p.k₀ ∧ p.k₀ ≤ p.k₁ ∧ p.k₁ ≤ 729) →
    Adds (addAll Λ w P l) l fun j => w * (Λ * 729 ^ 256 * (3 ^ 19) ^ j * (P.map (·.moment j)).sum)
  | [], l, _ => fun j hj => ⟨hj, by simp [addAll]⟩
  | p :: P, l, h => by
    have := (addAll_spec Λ w P _ fun q hq => h q (List.mem_cons_of_mem _ hq)).trans (add_spec (h p List.mem_cons_self).1 (h p List.mem_cons_self).2 Λ w l)
    simpa only [addAll, List.map_cons, List.sum_cons, mul_add] using this
/-- The moment of `H` on one shell, with its weight. -/
def Side.moment (S : Side) (j s : ℕ) : ℝ := (if s < 31 then 32 else 1 : ℕ) * ∫ u in (-1 : ℝ)..1, S.H s u ^ j * (1 - u ^ 2) ^ 127
theorem sums_spec (h : S.valid = true) (Λ : ℕ) : ∀ (t : List ℕ) (l : List ℕ), (∀ s ∈ t, s < 63) →
    Adds (S.sums Λ t l) l fun j => Λ * 729 ^ 256 * (3 ^ 19) ^ j * (t.map (S.moment j)).sum
  | [], l, _ => fun j hj => ⟨hj, by simp [Side.sums]⟩
  | s :: t, l, ht => by
    obtain ⟨c, f⟩ := valid_at h (ht s List.mem_cons_self)
    have := (sums_spec h Λ t _ fun q hq => ht q (List.mem_cons_of_mem _ hq)).trans
      (addAll_spec Λ (if s < 31 then 32 else 1) _ l fun p hp => ⟨f p hp, (chain_mem c).2 p hp⟩)
    simp only [← (tent_moment _ c).2, Int.cast_neg, Int.cast_ofNat, neg_div, div_self (show (729 : ℝ) ≠ 0 by norm_num)] at this
    simpa only [Side.sums, forceL_eq, List.map_cons, List.sum_cons, mul_add, Side.moment, Side.H, mul_left_comm] using this
theorem divide_spec : ∀ (l : List ℕ) (k u v : ℕ), (divide l k u v).length = l.length ∧
    ∀ j < l.length, (divide l k u v).getD j 0 = l.getD j 0 * (u * 9 ^ j) / (v * ((3 ^ 19) ^ j * (k + 1).ascFactorial j))
  | [], _, _, _ => ⟨rfl, fun j hj => by simp at hj⟩
  | x :: l, k, u, v => by
    simp only [divide, forceN_eq, List.length_cons, (divide_spec l ..).1, true_and]
    rintro (_ | j) hj
    · simp
    · rw [List.getD_cons_succ, List.getD_cons_succ, (divide_spec l ..).2 j (by omega), Nat.ascFactorial_succ, ← Nat.succ_ascFactorial]
      congr 1 <;> ring
/-- The coefficients of a part of the shells. -/
theorem coefs_near (h : S.valid = true) {s n : ℕ} (hs : s + n ≤ 63) {j : ℕ} (hj : j < (S.coefs s n).length) :
    |Game.Qty.dens / 1024 * (∑ i ∈ range n, S.moment j (s + i)) / j ! * 9 ^ j * 3 ^ 20 - (S.coefs s n).getD j 0| ≤ 1 := by
  have Λ0 : 0 < common := by decide +kernel
  rw [Side.coefs, forceN_eq] at hj ⊢
  generalize common = Λ at *
  rw [(divide_spec ..).1] at hj
  obtain ⟨p, q⟩ := sums_spec h Λ (List.range' s n) (List.replicate 270 0) (fun i hi => by have := List.mem_range'_1.1 hi; omega) j hj
  rw [(divide_spec ..).2 j hj, zero_add, Nat.one_ascFactorial]
  have z : ((List.range' s n).map (S.moment j)).sum = ∑ i ∈ range n, S.moment j (s + i) := by
    rw [List.range'_eq_map_range, List.map_map, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]; rfl
  rw [List.length_replicate] at p
  simp only [List.getD_replicate _ p, Nat.cast_zero, zero_add, z] at q
  generalize (S.sums Λ (List.range' s n) (List.replicate 270 0)).getD j 0 = x at *
  have := div_mem (x * (3 ^ 20 * 255‼ * 9 ^ j)) (2 ^ 138 * 127 ! * 729 ^ 256 * Λ * ((3 ^ 19) ^ j * j !))
  have e : Game.Qty.dens / 1024 * (∑ i ∈ range n, S.moment j (s + i)) / j ! * 9 ^ j * 3 ^ 20 =
      (x * (3 ^ 20 * 255‼ * 9 ^ j) : ℕ) / (2 ^ 138 * 127 ! * 729 ^ 256 * Λ * ((3 ^ 19) ^ j * j !) : ℕ) := by
    have : (0 : ℝ) < (127 ! : ℕ) := by positivity
    have : (0 : ℝ) < (j ! : ℕ) := by positivity
    have : (0 : ℝ) < Λ := Nat.cast_pos.2 Λ0
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, q, Game.Qty.dens, Function.comp, show (2 : ℝ) ^ 138 = 2 ^ 128 * 1024 by norm_num]
    have : (0 : ℝ) < 729 ^ 256 := by positivity
    have : (0 : ℝ) < 2 ^ 128 := by positivity
    generalize ((255‼ : ℕ) : ℝ) = A, ((127 ! : ℕ) : ℝ) = B, (729 : ℝ) ^ 256 = Z, (2 : ℝ) ^ 128 = Y at *
    field_simp
  rw [e, abs_le]
  constructor <;> linarith [this.1, this.2]

end Glaze.Game.Joined.Qty
