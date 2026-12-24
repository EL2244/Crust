import Rime.Proof.Lemmas.Sampler.SKDefs

open scoped BigOperators Nat
open Finset PowerSeries

namespace Rime.Lemmas.Sampler.S.K
open Rime.Lemmas.Sampler Rime.Lemmas.Sampler.S

theorem sumTo_succ (f : ℕ → ℕ) (k : ℕ) : sumTo f (k + 1) = sumTo f k + f k := rfl

theorem sumTo_eq (f : ℕ → ℕ) : ∀ k, sumTo f k = ∑ n ∈ range k, f n
  | 0 => rfl
  | k + 1 => by rw [sumTo_succ, sumTo_eq f k, Finset.sum_range_succ]

theorem maxTo_succ (f : ℕ → ℕ) (k : ℕ) : maxTo f (k + 1) = maxTo f k + (f k - maxTo f k) := rfl

theorem le_maxTo (f : ℕ → ℕ) : ∀ k n, n < k → f n ≤ maxTo f k
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | k + 1, n, h => by
    rw [maxTo_succ]
    rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | rfl
    · have := le_maxTo f k n h; omega
    · omega

theorem allTo_succ (f : ℕ → Bool) (k : ℕ) : allTo f (k + 1) = Bool.rec false (allTo f k) (f k) := rfl

theorem allTo_iff (f : ℕ → Bool) : ∀ k, allTo f k = true ↔ ∀ n < k, f n = true
  | 0 => by simp [allTo]
  | k + 1 => by
    rw [allTo_succ, Nat.forall_lt_succ_right, ← allTo_iff f k]
    cases f k <;> simp

theorem fct_eq : ∀ n, fct n = n !
  | 0 => rfl
  | n + 1 => by
    have : fct (n + 1) = fct n * (n + 1) := rfl
    rw [this, fct_eq n, Nat.factorial_succ, mul_comm]

theorem pack_eq (w : ℕ) (f : ℕ → ℕ) (k : ℕ) : pack w f k = ∑ n ∈ range k, f n * 2 ^ (w * n) := by
  unfold pack
  rw [sumTo_eq]
  exact Finset.sum_congr rfl fun n _ => Nat.shiftLeft_eq _ _

theorem land_msk (x e : ℕ) : Nat.land x (msk e) = x % 2 ^ e := Nat.and_two_pow_sub_one_eq_mod x e

theorem dig_eq (w x n : ℕ) : dig w x n = x / 2 ^ (w * n) % 2 ^ w := by
  unfold dig
  rw [land_msk]
  exact congrArg (· % 2 ^ w) (Nat.shiftRight_eq_div_pow x (w * n))

theorem force_eq (n : ℕ) (k : ℕ → ℕ) : force n k = k n := rfl

theorem twos_spec (w v : ℕ) (x : ℕ → ℕ) (k n : ℕ) : twos w v x k n ≤ v ∧ ∀ i < k, 2 ^ twos w v x k n ∣ dig w (x i) n := by
  have low {t a b : ℕ} (h : 2 ^ t ∣ a ||| b) : 2 ^ t ∣ a ∧ 2 ^ t ∣ b := by
    rwa [Nat.dvd_iff_mod_eq_zero, Nat.or_mod_two_pow, Nat.or_eq_zero_iff, ← Nat.dvd_iff_mod_eq_zero, ← Nat.dvd_iff_mod_eq_zero] at h
  have all {t : ℕ} (k : ℕ) (h : 2 ^ t ∣ dig w (orTo x k) n) : ∀ i < k, 2 ^ t ∣ dig w (x i) n := by
    induction k with
    | zero => exact fun _ h => absurd h (Nat.not_lt_zero _)
    | succ k ih =>
      have e : dig w (orTo x (k + 1)) n = dig w (orTo x k) n ||| dig w (x k) n :=
        (congrArg (· &&& msk w) Nat.shiftRight_or_distrib).trans (Nat.and_or_distrib_right ..)
      intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      exacts [ih (low (e ▸ h)).1 i hi, (low (e ▸ h)).2]
  refine And.imp_right (all k) ?_
  unfold twos
  generalize dig w (orTo x k) n = u, 6 = j
  induction j with
  | zero => exact ⟨Nat.zero_le _, one_dvd _⟩
  | succ j ih =>
    dsimp only
    generalize Nat.rec (motive := fun _ => ℕ) _ _ j = t at ih
    rw [force_eq]
    generalize t.add (Nat.shiftRight 1536 j) = c
    cases h : Bool.and (Nat.ble c v) (Nat.beq (Nat.land u.succ (msk c)) 1)
    · exact ih
    · obtain ⟨a, b⟩ := Bool.and_eq_true_iff.1 h
      have e := (land_msk ..).symm.trans (Nat.eq_of_beq_eq_true b)
      have s := Nat.div_add_mod (u + 1) (2 ^ c)
      rw [show (u + 1) % 2 ^ c = 1 from e] at s
      exact ⟨Nat.le_of_ble_eq_true a, (u + 1) / 2 ^ c, (Nat.add_right_cancel s).symm⟩

theorem digFrom_mul {w t y n : ℕ} (ht : t ≤ w) (h : 2 ^ t ∣ dig w y n) : digFrom w t y n * 2 ^ t = dig w y n := by
  have e : digFrom w t y n = y / 2 ^ (w * n + t) % 2 ^ (w - t) := (land_msk ..).trans (congrArg (· % _) (Nat.shiftRight_eq_div_pow ..))
  rw [e, pow_add, ← Nat.div_div_eq_div_mul, ← Nat.mod_mul_right_div_self, ← pow_add, Nat.add_sub_cancel' ht, ← dig_eq,
    Nat.div_mul_cancel h]

theorem sqSum_eq (w : ℕ) (x : ℕ → ℕ) (k n : ℕ) : sqSum w x k n = sumTo (fun i => Nat.pow (dig w (x i) n) 2) k := by
  obtain ⟨a, b⟩ := twos_spec w w x k n
  rw [sqSum, force_eq, Nat.shiftLeft_eq', Nat.shiftLeft_eq, sumTo_eq, sumTo_eq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [← digFrom_mul a (b i (Finset.mem_range.1 hi)), Nat.pow_eq, Nat.pow_eq, mul_pow, Nat.mul_eq, pow_mul]

theorem most_eq (w : ℕ) (x : ℕ → ℕ) (k n : ℕ) : most w x k n = maxTo (fun i => dig w (x i) n) k := by
  obtain ⟨a, b⟩ := twos_spec w w x k n
  rw [most, force_eq, Nat.shiftLeft_eq', Nat.shiftLeft_eq]
  generalize twos w w x k n = t at a b
  induction k with
  | zero => exact zero_mul _
  | succ k ih => rw [maxTo_succ, maxTo_succ, add_mul, Nat.sub_mul, ih fun i hi => b i (by omega), digFrom_mul a (b k (by omega))]

theorem absP_eq (w : ℕ) (x : ℕ → ℕ) {k i : ℕ} (hi : i < k) (len : ℕ) : absP w x k i len = pack w (adig w (x i)) len := by
  refine congrArg (sumTo · len) (funext fun n => ?_)
  obtain ⟨a, b⟩ := twos_spec w w.pred x k n
  rw [force_eq]
  generalize twos w w.pred x k n = t at a b
  have g (p q : ℕ) : gap p q = adiff p q := by
    unfold gap
    cases h : Nat.ble q p
    · have := Nat.not_le_of_not_ble_eq_true (h ▸ Bool.false_ne_true : ¬ Nat.ble q p = true)
      show q - p = p - q + (q - p)
      omega
    · have := Nat.le_of_ble_eq_true h
      show p - q = p - q + (q - p)
      omega
  show gap (digFrom w t (x i) n) (2 ^ (w.pred - t)) <<< (w * n + t) = (dig w (x i) n - 2 ^ w.pred + (2 ^ w.pred - dig w (x i) n)) <<< (w * n)
  rw [g, ← digFrom_mul (a.trans (Nat.pred_le w)) (b i hi), ← Nat.pow_sub_mul_pow 2 a, ← Nat.sub_mul, ← Nat.sub_mul, ← add_mul,
    Nat.shiftLeft_eq, Nat.shiftLeft_eq, pow_add, mul_assoc, mul_comm (2 ^ t)]
  rfl

theorem adiff_eq (a b : ℕ) : (adiff a b : ℤ) = |(a : ℤ) - b| := by
  have : adiff a b = (a - b) + (b - a) := rfl
  rw [this]
  rcases le_total a b with h | h
  · rw [abs_of_nonpos (by omega)]; omega
  · rw [abs_of_nonneg (by omega)]; omega

theorem cdiv_spec (a : ℕ) {b : ℕ} (hb : 0 < b) : (a : ℝ) / b ≤ cdiv a b := by
  have h : cdiv a b = (a + (b - 1)) / b := rfl
  rw [h, div_le_iff₀ (by exact_mod_cast hb)]
  have h1 := Nat.div_add_mod (a + (b - 1)) b
  have h2 := Nat.mod_lt (a + (b - 1)) hb
  have h3 : a ≤ (a + (b - 1)) / b * b := by rw [mul_comm]; omega
  exact_mod_cast h3

theorem sum_digits_lt (w : ℕ) (p : ℕ → ℕ) : ∀ k, (∀ n < k, p n < 2 ^ w) →
    ∑ n ∈ range k, p n * 2 ^ (w * n) < 2 ^ (w * k)
  | 0, _ => by simp
  | k + 1, h => by
    have ih := sum_digits_lt w p k fun n hn => h n (by omega)
    have h1 : p k + 1 ≤ 2 ^ w := h k (by omega)
    rw [Finset.sum_range_succ, Nat.mul_succ, pow_add]
    calc _ < 2 ^ (w * k) + p k * 2 ^ (w * k) := by omega
      _ = 2 ^ (w * k) * (p k + 1) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ h1

theorem dig_sum (w : ℕ) (p : ℕ → ℕ) : ∀ k, (∀ n < k, p n < 2 ^ w) → ∀ n < k,
    dig w (∑ i ∈ range k, p i * 2 ^ (w * i)) n = p n
  | 0, _, _, hn => absurd hn (Nat.not_lt_zero _)
  | k + 1, h, n, hn => by
    have hp : 0 < 2 ^ (w * n) := by positivity
    rw [Finset.sum_range_succ, dig_eq]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hn with hn | rfl
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hn
      have e : p (n + d + 1) * 2 ^ (w * (n + d + 1)) = 2 ^ (w * n) * (2 ^ w * (p (n + d + 1) * 2 ^ (w * d))) := by
        rw [show w * (n + d + 1) = w * n + (w + w * d) by ring, pow_add, pow_add]; ring
      rw [e, Nat.add_mul_div_left _ _ hp, Nat.add_mul_mod_self_left, ← dig_eq]
      exact dig_sum w p _ (fun i hi => h i (by omega)) n hn
    · rw [Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt (sum_digits_lt w p n fun i hi => h i (by omega)),
        zero_add, Nat.mod_eq_of_lt (h n hn)]

def Rep (w k x t : ℕ) (f : PowerSeries ℝ) : Prop :=
  ∃ c : ℕ → ℤ, (∀ n < k, coeff n f = c n) ∧
    (x : ℤ) ≡ ∑ n ∈ range k, c n * 2 ^ (w * n) [ZMOD 2 ^ (w * k)] ∧ ∑ n ∈ range k, |c n| ≤ t

theorem Rep.congr {w k x t : ℕ} {f g : PowerSeries ℝ} (h : Rep w k x t f) (e : f = g) : Rep w k x t g := e ▸ h

theorem Rep.mono {w k x t t' : ℕ} {f : PowerSeries ℝ} (h : Rep w k x t f) (ht : t ≤ t') : Rep w k x t' f := by
  obtain ⟨c, h1, h2, h3⟩ := h
  exact ⟨c, h1, h2, h3.trans (by exact_mod_cast ht)⟩

theorem rep_pack {w k : ℕ} {p : ℕ → ℕ} {f : PowerSeries ℝ} (h : ∀ n < k, coeff n f = p n) :
    Rep w k (pack w p k) (sumTo p k) f := by
  refine ⟨fun n => p n, fun n hn => by rw [h n hn]; simp, ?_, ?_⟩
  · rw [pack_eq]; push_cast; rfl
  · rw [sumTo_eq]; push_cast
    exact le_of_eq (Finset.sum_congr rfl fun n _ => abs_of_nonneg (by positivity))

theorem mod_modEq (x e : ℕ) : ((x % 2 ^ e : ℕ) : ℤ) ≡ x [ZMOD 2 ^ e] := by
  push_cast; exact Int.mod_modEq _ _

theorem rep_sub {w k x y t t' : ℕ} {f g : PowerSeries ℝ} (hf : Rep w k x t f) (hg : Rep w k y t' g) :
    Rep w k (psub w k x y) (t + t') (f - g) := by
  obtain ⟨c, h1, h2, h3⟩ := hf
  obtain ⟨c', h1', h2', h3'⟩ := hg
  refine ⟨fun n => c n - c' n, fun n hn => by rw [map_sub, h1 n hn, h1' n hn]; simp, ?_, ?_⟩
  · have e : psub w k x y = x + (2 ^ (w * k) - y % 2 ^ (w * k)) := by
      unfold psub; rw [land_msk]; rfl
    have hl : y % 2 ^ (w * k) ≤ 2 ^ (w * k) := (Nat.mod_lt _ (by positivity)).le
    rw [e, Nat.cast_add, Nat.cast_sub hl]
    simp only [sub_mul, Finset.sum_sub_distrib]
    have h0 : (((2 ^ (w * k) : ℕ)) : ℤ) ≡ 0 [ZMOD 2 ^ (w * k)] := by
      push_cast; exact Int.modEq_zero_iff_dvd.2 dvd_rfl
    have := h2.add (h0.sub ((mod_modEq y (w * k)).trans h2'))
    rwa [zero_sub, ← sub_eq_add_neg] at this
  · calc ∑ n ∈ range k, |c n - c' n| ≤ ∑ n ∈ range k, (|c n| + |c' n|) :=
          Finset.sum_le_sum fun n _ => abs_sub _ _
      _ ≤ _ := by rw [Finset.sum_add_distrib]; push_cast; linarith

theorem sum_antidiag (k : ℕ) (G : ℕ × ℕ → ℤ) :
    ∑ n ∈ range k, ∑ p ∈ antidiagonal n, G p = ∑ p ∈ (range k ×ˢ range k).filter (fun p => p.1 + p.2 < k), G p := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := (range k ×ˢ range k).filter fun p => p.1 + p.2 < k) (t := range k)
    (g := fun p => p.1 + p.2) (fun p hp => Finset.mem_range.2 (Finset.mem_filter.1 hp).2)]
  refine Finset.sum_congr rfl fun n hn => Finset.sum_congr ?_ fun _ _ => rfl
  ext p
  simp only [Finset.HasAntidiagonal.mem_antidiagonal, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hn ⊢
  omega

theorem rep_mul {w k x y t t' : ℕ} {f g : PowerSeries ℝ} (hf : Rep w k x t f) (hg : Rep w k y t' g) :
    Rep w k (pmul w k x y) (t * t') (f * g) := by
  obtain ⟨c, h1, h2, h3⟩ := hf
  obtain ⟨c', h1', h2', h3'⟩ := hg
  refine ⟨fun n => ∑ p ∈ antidiagonal n, c p.1 * c' p.2, fun n hn => ?_, ?_, ?_⟩
  · rw [coeff_mul]; push_cast
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    rw [h1 _ (by omega), h1' _ (by omega)]
  · have e : pmul w k x y = (x * y) % 2 ^ (w * k) := land_msk _ _
    rw [e]
    refine (mod_modEq _ _).trans ?_
    push_cast
    refine (h2.mul h2').trans ?_
    have e2 : ∑ n ∈ range k, (∑ p ∈ antidiagonal n, c p.1 * c' p.2) * (2 : ℤ) ^ (w * n) =
        ∑ n ∈ range k, ∑ p ∈ antidiagonal n, c p.1 * 2 ^ (w * p.1) * (c' p.2 * 2 ^ (w * p.2)) := by
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      rw [← hp, mul_add, pow_add]; ring
    rw [e2, sum_antidiag k fun p => c p.1 * 2 ^ (w * p.1) * (c' p.2 * 2 ^ (w * p.2)), Finset.sum_mul_sum,
      ← Finset.sum_product', ← Finset.sum_filter_add_sum_filter_not (range k ×ˢ range k) (fun p => p.1 + p.2 < k)]
    conv_rhs => rw [← add_zero (∑ p ∈ _, _)]
    refine Int.ModEq.add_left _ (Int.modEq_zero_iff_dvd.2 (Finset.dvd_sum fun p hp => ?_))
    have hk : k ≤ p.1 + p.2 := Nat.not_lt.1 (Finset.mem_filter.1 hp).2
    have : c p.1 * 2 ^ (w * p.1) * (c' p.2 * 2 ^ (w * p.2)) = c p.1 * c' p.2 * (2 : ℤ) ^ (w * (p.1 + p.2)) := by
      rw [mul_add, pow_add]; ring
    rw [this]
    exact Dvd.dvd.mul_left (pow_dvd_pow 2 (Nat.mul_le_mul_left w hk)) _
  · calc ∑ n ∈ range k, |∑ p ∈ antidiagonal n, c p.1 * c' p.2|
        ≤ ∑ n ∈ range k, ∑ p ∈ antidiagonal n, |c p.1| * |c' p.2| :=
          Finset.sum_le_sum fun n _ => (Finset.abs_sum_le_sum_abs _ _).trans
            (le_of_eq (Finset.sum_congr rfl fun p _ => abs_mul _ _))
      _ ≤ ∑ p ∈ range k ×ˢ range k, |c p.1| * |c' p.2| := by
          rw [sum_antidiag k fun p => |c p.1| * |c' p.2|]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun p _ _ => by positivity
      _ = (∑ n ∈ range k, |c n|) * ∑ n ∈ range k, |c' n| := by rw [Finset.sum_mul_sum, ← Finset.sum_product']
      _ ≤ _ := by
          push_cast
          exact mul_le_mul h3 h3' (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by positivity)

theorem rep_const (w k a : ℕ) (hk : 0 < k) : Rep w k a a ((a : ℝ) • (1 : PowerSeries ℝ)) := by
  refine ⟨fun n => if n = 0 then a else 0, fun n _ => ?_, ?_, ?_⟩
  · by_cases h0 : n = 0 <;> simp [coeff_one, h0]
  · rw [Finset.sum_eq_single 0 (fun n _ hn => by simp [hn]) (fun h => absurd (Finset.mem_range.2 hk) h)]
    simp
  · rw [Finset.sum_eq_single 0 (fun n _ hn => by simp [hn]) (fun h => absurd (Finset.mem_range.2 hk) h)]
    simp

theorem dig_of_modEq {w k x : ℕ} {p : ℕ → ℕ} (hx : x < 2 ^ (w * k)) (hp : ∀ n < k, p n < 2 ^ w)
    (h : (x : ℤ) ≡ ∑ n ∈ range k, (p n : ℤ) * 2 ^ (w * n) [ZMOD 2 ^ (w * k)]) {n : ℕ} (hn : n < k) :
    dig w x n = p n := by
  have h1 := sum_digits_lt w p k hp
  have h2 : x ≡ ∑ n ∈ range k, p n * 2 ^ (w * n) [MOD 2 ^ (w * k)] := by
    rw [← Int.natCast_modEq_iff]; push_cast; exact h
  rw [Nat.ModEq.eq_of_lt_of_lt h2 hx h1]
  exact dig_sum w p k hp n hn

theorem abs_le_of_sum {k t : ℕ} {c : ℕ → ℤ} (h : ∑ n ∈ range k, |c n| ≤ t) {n : ℕ} (hn : n < k) : |c n| ≤ t :=
  (Finset.single_le_sum (f := fun n => |c n|) (fun _ _ => abs_nonneg _) (Finset.mem_range.2 hn)).trans h

theorem dig_of_nonneg {w k x t : ℕ} {f : PowerSeries ℝ} (h : Rep w k x t f) (hx : x < 2 ^ (w * k))
    (h0 : ∀ n < k, 0 ≤ coeff n f) (ht : t < 2 ^ w) {n : ℕ} (hn : n < k) : (dig w x n : ℝ) = coeff n f := by
  obtain ⟨c, h1, h2, h3⟩ := h
  have hc : ∀ n < k, 0 ≤ c n := fun n hn => by have := h0 n hn; rw [h1 n hn] at this; exact_mod_cast this
  have hcn : ∀ n < k, ((c n).toNat : ℤ) = c n := fun n hn => Int.toNat_of_nonneg (hc n hn)
  have hd := dig_of_modEq (p := fun n => (c n).toNat) hx (fun n hn => by
    have := abs_le_of_sum h3 hn
    rw [abs_of_nonneg (hc n hn), ← hcn n hn] at this
    omega) (by rw [Finset.sum_congr rfl fun n hn => by rw [hcn n (Finset.mem_range.1 hn)]]; exact h2) hn
  rw [hd, h1 n hn]
  exact_mod_cast hcn n hn

theorem adig_off {w k x t : ℕ} {c : ℕ → ℤ} (h2 : (x : ℤ) ≡ ∑ n ∈ range k, c n * 2 ^ (w * n) [ZMOD 2 ^ (w * k)])
    (h3 : ∑ n ∈ range k, |c n| ≤ t) (hw : 0 < w) (ht : 2 * t < 2 ^ w) {n : ℕ} (hn : n < k) :
    (adig w (off w k x) n : ℤ) = |c n| := by
  obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_lt hw
  rw [zero_add] at *
  have hH : t < 2 ^ v := by rw [pow_succ] at ht; omega
  have hc : ∀ n < k, |c n| < 2 ^ v := fun n hn => lt_of_le_of_lt (abs_le_of_sum h3 hn) (by exact_mod_cast hH)
  have hcn : ∀ n < k, ((c n + 2 ^ v).toNat : ℤ) = c n + 2 ^ v := fun n hn =>
    Int.toNat_of_nonneg (by have := abs_lt.1 (hc n hn); linarith)
  have e : off (v + 1) k x = (x + pack (v + 1) (fun _ => 2 ^ v) k) % 2 ^ ((v + 1) * k) := land_msk _ _
  have hd := dig_of_modEq (w := v + 1) (k := k) (x := off (v + 1) k x) (p := fun n => (c n + 2 ^ v).toNat)
    (by rw [e]; exact Nat.mod_lt _ (by positivity)) (fun n hn => by
      have h4 := abs_lt.1 (hc n hn)
      have h5 := hcn n hn
      have h6 : (((c n + 2 ^ v).toNat : ℕ) : ℤ) < 2 ^ (v + 1) := by rw [h5, pow_succ]; linarith
      exact_mod_cast h6) (by
      rw [e, Finset.sum_congr rfl fun n hn => by rw [hcn n (Finset.mem_range.1 hn)]]
      refine (mod_modEq _ _).trans ?_
      rw [pack_eq]; push_cast
      rw [Finset.sum_congr rfl fun n _ => add_mul (c n) (2 ^ v) (2 ^ ((v + 1) * n)), Finset.sum_add_distrib]
      exact h2.add_right _) hn
  have e2 : adig (v + 1) (off (v + 1) k x) n = adiff (dig (v + 1) (off (v + 1) k x) n) (2 ^ v) := rfl
  rw [e2, adiff_eq, hd, hcn n hn]
  push_cast
  rw [add_sub_cancel_right]

theorem adig_eq {w k x t : ℕ} {f : PowerSeries ℝ} (h : Rep w k x t f) (hw : 0 < w) (ht : 2 * t < 2 ^ w)
    {n : ℕ} (hn : n < k) : (adig w (off w k x) n : ℝ) = |coeff n f| := by
  obtain ⟨c, h1, h2, h3⟩ := h
  have := adig_off h2 h3 hw ht hn
  rw [h1 n hn]
  exact_mod_cast this

theorem rep_abs {w k x t : ℕ} {f : PowerSeries ℝ} (h : Rep w k x t f) (hw : 0 < w) (ht : 2 * t < 2 ^ w) :
    Rep w k (pack w (adig w (off w k x)) k) t (absS f) := by
  have hp : Rep w k (pack w (adig w (off w k x)) k) (sumTo (adig w (off w k x)) k) (absS f) :=
    rep_pack fun n hn => by rw [absS, coeff_mk, adig_eq h hw ht hn]
  obtain ⟨c, h1, h2, h3⟩ := h
  refine hp.mono ?_
  rw [sumTo_eq]
  have : ((∑ n ∈ range k, adig w (off w k x) n : ℕ) : ℤ) ≤ t := by
    push_cast
    rw [Finset.sum_congr rfl fun n hn => adig_off h2 h3 hw ht (Finset.mem_range.1 hn)]
    exact h3
  exact_mod_cast this

theorem pmul_lt (w k x y : ℕ) : pmul w k x y < 2 ^ (w * k) := by
  have e : pmul w k x y = (x * y) % 2 ^ (w * k) := land_msk _ _
  rw [e]; exact Nat.mod_lt _ (by positivity)

end Rime.Lemmas.Sampler.S.K
