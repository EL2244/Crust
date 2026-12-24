import Common.Regularity.Proof.WindowsEnv
import Common.Regularity.Proof.Num
/-! # Sums of powers of the envelopes of windows

High powers are summed over the main lobe by computation. Low powers follow from Parseval's identity and the sum of
fourth powers. -/
noncomputable section
set_option exponentiation.threshold 1000
namespace Common.Regularity.Windows
open Classical Finset Real _root_.Common.Regularity.Num

theorem shape_mix {c : ℝ} (c0 : 0 ≤ c) (c1 : c ≤ 1) {f : Fq → ℝ} (h : Shape f) : Shape (mix c f) :=
  ⟨by simp [mix, h.1], fun x => ⟨by unfold mix; nlinarith [h.2 x], by unfold mix; nlinarith [h.2 x]⟩⟩

theorem mix_le {c : ℝ} (c0 : 0 ≤ c) {f : Fq → ℝ} (h : Shape f) (x : Fq) : mix c f x ≤ f x + c := by
  unfold mix; nlinarith [h.2 x]

theorem shape_lift {t : ℝ} (t0 : 0 ≤ t) {f : Fq → ℝ} (h : Shape f) : Shape (lift t f) := by
  refine ⟨by rw [lift, h.1, one_pow, div_self (by positivity)], fun x => ⟨by unfold lift; positivity, ?_⟩⟩
  rw [lift, div_le_one (by positivity)]
  nlinarith [h.2 x]

theorem lift_le {t : ℝ} (t0 : 0 ≤ t) (f : Fq → ℝ) (x : Fq) : lift t f x ≤ f x ^ 2 + t :=
  div_le_self (by positivity) (by linarith)

/-- A parabola with a quartic term, in units of 10^-16. -/
def lobe (a b n : ℕ) : ℕ := 10000400000000000 + b * n ^ 4 - a * n ^ 2

theorem le_lobe (a b n : ℕ) : (1.00004 : ℝ) - a / 10 ^ 16 * n ^ 2 + b / 10 ^ 16 * n ^ 4 ≤ lobe a b n / 10 ^ 16 := by
  have h : ((10000400000000000 + b * n ^ 4 : ℕ) : ℝ) ≤ lobe a b n + (a * n ^ 2 : ℕ) := by
    exact_mod_cast (le_tsub_add : 10000400000000000 + b * n ^ 4 ≤ lobe a b n + a * n ^ 2)
  push_cast at h
  rw [le_div_iff₀ (by norm_num)]
  norm_num at h ⊢
  linarith

theorem power_le_lobe {psi : Fq → ℝ} (hs : Shape psi) {a b N : ℕ} (hN : 4 * N ≤ 4190208)
    (near : ∀ x : Fq, x.valMinAbs.natAbs ≤ N → psi x ≤ lobe a b x.valMinAbs.natAbs / 10 ^ 16)
    (mid : ∀ x : Fq, N < x.valMinAbs.natAbs → psi x ≤ 0.533) (far : ∀ x : Fq, 4 * N < x.valMinAbs.natAbs → psi x ≤ 0.16)
    (m S : ℕ) (hS : ∑ n ∈ Ioc 0 N, lobe a b n ^ m ≤ S * 10 ^ (16 * m - 2)) (hm : 0 < m) :
    power psi m ≤ 1.00004 ^ m + 2 * (S / 100 + 3 * N * 0.533 ^ m + 4190208 * 0.16 ^ m) := by
  let phi : ℕ → ℝ := fun n => if n ≤ N then lobe a b n / 10 ^ 16 else if n ≤ 4 * N then 0.533 else 0.16
  have p0 (n : ℕ) : 0 ≤ phi n := by simp only [phi]; split_ifs <;> positivity
  have le (x : Fq) : psi x ≤ phi x.valMinAbs.natAbs := by
    simp only [phi]
    split_ifs with h1 h2
    exacts [near x h1, mid x (by omega), far x (by omega)]
  refine ((sum_le_sum fun x _ => pow_le_pow_left₀ (hs.2 x).1 (le x) m).trans
    (sum_size_le q (fun n => phi n ^ m) fun n => pow_nonneg (p0 n) _)).trans ?_
  rw [show q / 2 = 4190208 from rfl, ← sum_Ioc_consecutive _ (Nat.zero_le (4 * N)) hN,
    ← sum_Ioc_consecutive _ (Nat.zero_le N) (show N ≤ 4 * N by omega)]
  have z : phi 0 = 1.00004 := by simp only [phi, lobe]; norm_num
  have h1 : ∑ n ∈ Ioc 0 N, phi n ^ m ≤ S / 100 := by
    rw [sum_congr rfl fun n hn => show phi n ^ m = ((lobe a b n ^ m : ℕ) : ℝ) / 10 ^ (16 * m) by
      simp only [phi, if_pos (mem_Ioc.1 hn).2]; rw [div_pow, ← pow_mul]; push_cast; rfl, ← sum_div, ← Nat.cast_sum,
      div_le_div_iff₀ (by positivity) (by norm_num), show 16 * m = (16 * m - 2) + 2 by omega, pow_add]
    have : ((∑ n ∈ Ioc 0 N, lobe a b n ^ m : ℕ) : ℝ) ≤ S * 10 ^ (16 * m - 2) := by exact_mod_cast hS
    nlinarith
  have h2 : ∑ n ∈ Ioc N (4 * N), phi n ^ m ≤ 3 * N * 0.533 ^ m := by
    rw [sum_congr rfl fun n hn => show phi n ^ m = 0.533 ^ m by
      simp only [phi, if_neg (not_le.2 (mem_Ioc.1 hn).1), if_pos (mem_Ioc.1 hn).2], sum_const, Nat.card_Ioc,
      show 4 * N - N = 3 * N by omega, nsmul_eq_mul]
    push_cast; rfl
  have h3 : ∑ n ∈ Ioc (4 * N) 4190208, phi n ^ m ≤ 4190208 * 0.16 ^ m := by
    rw [sum_congr rfl fun n hn => show phi n ^ m = 0.16 ^ m by
      have := (mem_Ioc.1 hn).1
      simp only [phi, if_neg (show ¬n ≤ N by omega), if_neg (show ¬n ≤ 4 * N by omega)], sum_const, Nat.card_Ioc,
      nsmul_eq_mul]
    gcongr
    exact_mod_cast Nat.sub_le _ _
  rw [z]
  linarith

/-- The envelope for a coefficient of the response. -/
abbrev gz : Fq → ℝ := mix chiZ (dir 32768)
/-- The envelope for a coefficient of the low part. -/
abbrev fr : Fq → ℝ := mix chiR (dir 8192)

theorem chi_range : (0.03165 ≤ chiZ ∧ chiZ ≤ 0.03166) ∧ 0.03204 ≤ chiR ∧ chiR ≤ 0.03205 := by
  unfold chiZ chiR; norm_num [q]

variable (D : Dirichlet)
include D

theorem shapeG : Shape (dir 32768) := (D 32768 (by norm_num) (by norm_num [q])).1
theorem shapeF : Shape (dir 8192) := (D 8192 (by norm_num) (by norm_num [q])).1
theorem shape_gz : Shape gz := shape_mix (by linarith [chi_range.1.1]) (by linarith [chi_range.1.2]) (shapeG D)
theorem shape_fr : Shape fr := shape_mix (by linarith [chi_range.2.1]) (by linarith [chi_range.2.2]) (shapeF D)

theorem gz_from {r : ℕ} (r0 : 0 < r) (r1 : r ≤ 10000) {d : ℝ} (hd : 8380417 / (3.1415 * 32768 * r) + 0.03166 ≤ d)
    (x : Fq) (h : r ≤ x.valMinAbs.natAbs) : gz x ≤ d := by
  have a := dir_le_beyond D (W := 32768) (by norm_num) (by norm_num [q]) r0 r1 h
  have b := mix_le (c := chiZ) (by linarith [chi_range.1.1]) (shapeG D) x
  push_cast at a
  linarith [chi_range.1.2]

theorem fr_from {r : ℕ} (r0 : 0 < r) (r1 : r ≤ 10000) {d : ℝ} (hd : 8380417 / (3.1415 * 8192 * r) + 0.03205 ≤ d)
    (x : Fq) (h : r ≤ x.valMinAbs.natAbs) : fr x ≤ d := by
  have a := dir_le_beyond D (W := 8192) (by norm_num) (by norm_num [q]) r0 r1 h
  have b := mix_le (c := chiR) (by linarith [chi_range.2.1]) (shapeF D) x
  push_cast at a
  linarith [chi_range.2.2]

theorem gz_near (x : Fq) (h : x.valMinAbs.natAbs ≤ 162) :
    gz x ≤ lobe 239600000000 1919000 x.valMinAbs.natAbs / 10 ^ 16 := by
  have h' : (x.valMinAbs.natAbs : ℝ) ≤ 162 := by exact_mod_cast h
  have a := dir_le_near D (W := 32768) (x := x) (by norm_num) (by norm_num [q]) (by push_cast; linarith) (by omega)
  refine le_trans ?_ (le_lobe _ _ _)
  have c := chi_range.1
  have s := (shapeG D).2 x
  unfold gz mix
  generalize (x.valMinAbs.natAbs : ℝ) = n at *
  have e : (1 - chiZ) * dir 32768 x + chiZ ≤ (1 - 0.03166) * dir 32768 x + 0.03166 := by nlinarith
  refine e.trans ?_
  push_cast at a ⊢
  nlinarith [sq_nonneg n, sq_nonneg (n ^ 2)]

theorem fr_near (x : Fq) (h : x.valMinAbs.natAbs ≤ 651) :
    fr x ≤ lobe 14969000000 7491 x.valMinAbs.natAbs / 10 ^ 16 := by
  have h' : (x.valMinAbs.natAbs : ℝ) ≤ 651 := by exact_mod_cast h
  have a := dir_le_near D (W := 8192) (x := x) (by norm_num) (by norm_num [q]) (by push_cast; linarith) (by omega)
  refine le_trans ?_ (le_lobe _ _ _)
  have c := chi_range.2
  have s := (shapeF D).2 x
  unfold fr mix
  generalize (x.valMinAbs.natAbs : ℝ) = n at *
  have e : (1 - chiR) * dir 8192 x + chiR ≤ (1 - 0.03205) * dir 8192 x + 0.03205 := by nlinarith
  refine e.trans ?_
  push_cast at a ⊢
  nlinarith [sq_nonneg n, sq_nonneg (n ^ 2)]

theorem high_powers : (power gz 42 ≤ 56 ∧ power gz 32 ≤ 64 ∧ power gz 16 ≤ 90.1) ∧
    power fr 42 ≤ 224 ∧ power fr 32 ≤ 256 ∧ power fr 16 ≤ 360.5 := by
  have g := power_le_lobe (shape_gz D) (N := 162) (by norm_num) (gz_near D)
    (fun x h => gz_from D (r := 163) (by norm_num) (by norm_num) (by norm_num) x h)
    (fun x h => gz_from D (r := 649) (by norm_num) (by norm_num) (by norm_num) x h)
  have f := power_le_lobe (shape_fr D) (N := 651) (by norm_num) (fr_near D)
    (fun x h => fr_from D (r := 652) (by norm_num) (by norm_num) (by norm_num) x h)
    (fun x h => fr_from D (r := 2605) (by norm_num) (by norm_num) (by norm_num) x h)
  exact ⟨⟨(g 42 2745 (by decide +kernel) (by norm_num)).trans (by norm_num),
      (g 32 3145 (by decide +kernel) (by norm_num)).trans (by norm_num),
      (g 16 4448 (by decide +kernel) (by norm_num)).trans (by norm_num)⟩,
    (f 42 11120 (by decide +kernel) (by norm_num)).trans (by norm_num),
    (f 32 12730 (by decide +kernel) (by norm_num)).trans (by norm_num),
    (f 16 17945 (by decide +kernel) (by norm_num)).trans (by norm_num)⟩

end Common.Regularity.Windows
