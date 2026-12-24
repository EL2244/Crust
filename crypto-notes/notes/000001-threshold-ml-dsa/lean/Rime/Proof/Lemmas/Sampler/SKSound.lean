import Rime.Proof.Lemmas.Sampler.SCertSums
import Rime.Proof.Lemmas.Sampler.SHaarBasic
import Rime.Proof.Lemmas.Sampler.SKRep
import Rime.Proof.Lemmas.Sampler.WAllS

open scoped BigOperators Nat
open Finset PowerSeries

namespace Rime.Lemmas.Sampler.S.K
open Rime.Lemmas.Sampler Rime.Lemmas.Sampler.S

structure PartB : Prop where
  rep_ex : ∀ w N a : ℕ, Rep w (N + 1) (exP w N a) (exT N a) ((N ! : ℝ) • eS a)
  rep_g : ∀ w N A : ℕ, Rep w (N + 1) (evP w N (gG N A)) (evT N (gG N A)) (((2 ^ N * N ! : ℕ) : ℝ) • gS A)
  rep_pr : ∀ (w N : ℕ) (m : List ℕ), dOK m = true →
    Rep w (N + 1) (evP w N (dG (dI m))) (evT N (dG (dI m))) ((2432902008176640000 : ℝ) • prS m)
  rep_cos : ∀ (w N : ℕ) (m : List ℕ) (l : ℕ), (∀ l, m.getD l 0 ≤ 14) →
    Rep w (N + 1) (lvP w N m l 0) (lvT N m l 0) (((2 ^ ml m l * N ! : ℕ) : ℝ) • cosS m l)
  rep_sin : ∀ (w N : ℕ) (m : List ℕ) (l : ℕ), (∀ l, m.getD l 0 ≤ 14) →
    Rep w (N + 1) (lvP w N m l 1) (lvT N m l 1) (((2 ^ ml m l * N ! : ℕ) : ℝ) • sinS m l)
  rep_os : ∀ (w N : ℕ) (m : List ℕ) (b D σ : ℕ), (∀ l, m.getD l 0 ≤ 14) → D ≤ 5 → σ < 2 ^ D →
    Rep w (N + 1) (osP w N m b D σ) (osT N m b D σ) ((((2 ^ nbK m b D * N ! : ℕ) : ℝ) / 2 ^ D) • OS m b D σ)

theorem muK_eq' (m : List ℕ) (b D : ℕ) : muK m b D = mu m b D := by
  unfold muK mu; rw [sumTo_eq]; rfl

theorem chS_succ (N : ℕ) (m : List ℕ) (j k : ℕ) :
    chS N m j (k + 1) = chS N m j k * (2 ^ ml m (j - (k + 1)) * N !) := by
  rw [← fct_eq]; rfl

theorem chS_pos (N : ℕ) (m : List ℕ) (j : ℕ) : ∀ k, 0 < chS N m j k
  | 0 => by
    have : chS N m j 0 = 2432902008176640000 * (2 ^ N * fct N) := rfl
    rw [this, fct_eq]; positivity
  | k + 1 => by rw [chS_succ]; have := chS_pos N m j k; positivity

section
variable (hB : PartB) {m : List ℕ} (hm : ∀ l, m.getD l 0 ≤ 14) (hd : dOK m = true) (w N : ℕ)
include hB hm hd

theorem rep_ch : ∀ k ≤ m.length, Rep w (N + 1) (chP w N m (dI m) (Asum m 1).toNat m.length k)
    (chT N m (dI m) (Asum m 1).toNat m.length k) ((chS N m m.length k : ℝ) • (PS m * cup m (m.length - k)))
  | 0, _ => by
    have h := rep_mul (hB.rep_pr w N m hd) (hB.rep_g w N (Asum m 1).toNat)
    refine h.congr ?_
    have e : (((Asum m 1).toNat : ℕ) : ℝ) = (Asum m 1 : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (WAll.Asum_nonneg m 1)
    have e2 : chS N m m.length 0 = 2432902008176640000 * (2 ^ N * N !) := by rw [← fct_eq]; rfl
    rw [e, e2, smul_mul_smul_comm, Nat.sub_zero, cup, Finset.Ico_self, Finset.prod_empty, mul_one, PS]
    push_cast; rfl
  | k + 1, hk => by
    have h := rep_mul (rep_ch k (by omega)) (hB.rep_cos w N m (m.length - (k + 1)) hm)
    refine h.congr ?_
    have e : cup m (m.length - (k + 1)) = cosS m (m.length - (k + 1)) * cup m (m.length - k) := by
      unfold cup
      rw [Finset.prod_eq_prod_Ico_succ_bot (by omega), show m.length - (k + 1) + 1 = m.length - k by omega]
    rw [smul_mul_smul_comm, chS_succ, e]
    push_cast
    congr 1; ring

theorem rep_ks {l : ℕ} (hl : l < m.length) : Rep w (N + 1) (ksP w N m (dI m) (Asum m 1).toNat m.length l)
    (ksT N m (dI m) (Asum m 1).toNat m.length l) ((chS N m m.length (m.length - l) : ℝ) • KS m l) := by
  have h := rep_mul (rep_ch hB hm hd w N (m.length - (l + 1)) (by omega)) (hB.rep_sin w N m l hm)
  refine h.congr ?_
  rw [smul_mul_smul_comm, show m.length - l = (m.length - (l + 1)) + 1 by omega, chS_succ,
    show m.length - (m.length - (l + 1) + 1) = l by omega, show m.length - (m.length - (l + 1)) = l + 1 by omega, KS]
  push_cast
  congr 1; ring

omit hB hm hd in
theorem absS_smul {c : ℝ} (hc : 0 ≤ c) (f : PowerSeries ℝ) : absS (c • f) = c • absS f := by
  ext n; simp [coeff_absS, abs_mul, abs_of_nonneg hc]

omit hB hm hd in
theorem zS_pos (j l b D : ℕ) : 0 < zS N m j l b D := by
  have : zS N m j l b D = chS N m j (j - l) * 2 ^ nbK m b D * (fct N * fct N) := rfl
  rw [this, fct_eq]; have := chS_pos N m j (j - l); positivity

theorem dig_zP (hw : 0 < w) {l D σ : ℕ} (hl : l < m.length) (hD : D ≤ 5) (hσ : σ < 2 ^ D)
    (hok : zOK w N m (dI m) (Asum m 1).toNat m.length l (l - D) D σ = true) {n : ℕ} (hn : n ≤ N) :
    majC m l D σ n = (dig w (zP w N m (dI m) (Asum m 1).toNat m.length l (l - D) D σ) n : ℝ) * 2 ^ D /
      zS N m m.length l (l - D) D := by
  set c1 : ℝ := ((chS N m m.length (m.length - l) : ℕ) : ℝ)
  set c2 : ℝ := ((2 ^ nbK m (l - D) D * N ! : ℕ) : ℝ) / 2 ^ D
  have hc1 : 0 < c1 := Nat.cast_pos.2 (chS_pos N m _ _)
  have hc2 : 0 < c2 := by positivity
  have h1 := rep_mul (rep_ks hB hm hd w N hl) (hB.rep_os w N m (l - D) D σ hm hD hσ)
  rw [smul_mul_smul_comm] at h1
  set t := ksT N m (dI m) (Asum m 1).toNat m.length l * osT N m (l - D) D σ
  set e := exT N (muK m 0 (l - D))
  have hok' : 4 * e * t ≤ 2 ^ w := Nat.le_of_ble_eq_true hok
  have he : 1 ≤ e := by
    have h0 : exD N (muK m 0 (l - D)) 0 = N ! := by
      have : exD N (muK m 0 (l - D)) 0 = fct N / fct 0 * muK m 0 (l - D) ^ 0 := rfl
      rw [this, fct_eq, fct_eq]; simp
    have h2 : exD N (muK m 0 (l - D)) 0 ≤ e := by
      simp only [e, exT, sumTo_eq]
      exact Finset.single_le_sum (f := exD N (muK m 0 (l - D))) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.2 (Nat.succ_pos N))
    have := Nat.factorial_pos N
    omega
  have hp : 0 < 2 ^ w := by positivity
  have ht1 : 2 * t < 2 ^ w := by nlinarith
  have ht2 : e * t < 2 ^ w := by nlinarith
  have h2 := rep_mul (hB.rep_ex w N (muK m 0 (l - D))) (rep_abs h1 hw ht1)
  rw [absS_smul (mul_pos hc1 hc2).le, smul_mul_smul_comm, muK_eq'] at h2
  have h3 := dig_of_nonneg h2 (pmul_lt _ _ _ _) (fun i _ => by
    rw [map_smul, smul_eq_mul]
    exact mul_nonneg (by positivity) (coeff_eS_absS_nonneg (Nat.cast_nonneg _) _ i)) (by rwa [← muK_eq'])
    (Nat.lt_succ_of_le hn)
  have e1 : zP w N m (dI m) (Asum m 1).toNat m.length l (l - D) D σ = pmul w (N + 1) (exP w N (mu m 0 (l - D)))
      (pack w (adig w (off w (N + 1) (pmul w (N + 1) (ksP w N m (dI m) (Asum m 1).toNat m.length l)
        (osP w N m (l - D) D σ)))) (N + 1)) := by rw [← muK_eq', zP, Nat.pow_eq, absP_eq _ _ hσ]; rfl
  have e2 : (zS N m m.length l (l - D) D : ℝ) = c1 * 2 ^ nbK m (l - D) D * ((N ! : ℝ) * N !) := by
    have : zS N m m.length l (l - D) D = chS N m m.length (m.length - l) * 2 ^ nbK m (l - D) D * (fct N * fct N) := rfl
    rw [this, fct_eq]; push_cast; rfl
  rw [e1, h3, e2, map_smul, smul_eq_mul, majC]
  have hf : (0 : ℝ) < N ! := by exact_mod_cast Nat.factorial_pos N
  simp only [c2]
  push_cast
  field_simp

theorem lev2_le (hw : 0 < w) {l D n : ℕ} (hl : l < m.length) (hD : D ≤ 5) (hdep : dep l n = D) (hn : n ≤ N)
    (hok : ∀ σ < 2 ^ D, zOK w N m (dI m) (Asum m 1).toNat m.length l (l - D) D σ = true) :
    lev2 m l n * 2 ^ 64 ≤ l2K w N m (dI m) (Asum m 1).toNat m.length l (l - D) D n := by
  have hz := zS_pos (m := m) N m.length l (l - D) D
  rw [l2K, sqSum_eq]
  refine le_trans (le_of_eq ?_) (cdiv_spec _ (pow_pos hz 2))
  have e : ∀ a b : ℕ, Nat.shiftLeft a b = a * 2 ^ b := Nat.shiftLeft_eq
  rw [lev2, hdep, e, sumTo_eq, Finset.sum_congr rfl fun σ hσ => by
    rw [dig_zP hB hm hd w N hw hl hD (Finset.mem_range.1 hσ) (hok σ (Finset.mem_range.1 hσ)) hn]]
  have hz' : (0 : ℝ) < zS N m m.length l (l - D) D := by exact_mod_cast hz
  simp only [Nat.pow_eq, Nat.add_eq]
  push_cast
  rw [Finset.sum_div, Finset.sum_mul, Finset.sum_mul, Finset.sum_div]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [pow_add]
  field_simp

theorem levS_le (hw : 0 < w) {l D n : ℕ} (hl : l < m.length) (hD : D ≤ 5) (hdep : dep l n = D) (hn : n ≤ N)
    (hok : ∀ σ < 2 ^ D, zOK w N m (dI m) (Asum m 1).toNat m.length l (l - D) D σ = true) :
    levS m l n * 2 ^ 64 ≤ lsK w N m (dI m) (Asum m 1).toNat m.length l (l - D) D n := by
  have hz := zS_pos (m := m) N m.length l (l - D) D
  have hz' : (0 : ℝ) < zS N m m.length l (l - D) D := by exact_mod_cast hz
  rw [lsK, most_eq]
  refine le_trans ?_ (cdiv_spec _ hz)
  have e : ∀ a b : ℕ, Nat.shiftLeft a b = a * 2 ^ b := Nat.shiftLeft_eq
  rw [e, ← le_div_iff₀ (by positivity), levS]
  subst hdep
  refine ciSup_le fun σ => ?_
  rw [dig_zP hB hm hd w N hw hl hD σ.2 (hok σ σ.2) hn]
  have h1 := le_maxTo (fun σ => dig w (zP w N m (dI m) (Asum m 1).toNat m.length l (l - dep l n) (dep l n) σ) n)
    (Nat.pow 2 (dep l n)) σ σ.2
  have h2 : ((dig w (zP w N m (dI m) (Asum m 1).toNat m.length l (l - dep l n) (dep l n) σ) n : ℕ) : ℝ) ≤ _ :=
    Nat.cast_le.2 h1
  simp only [Nat.add_eq]
  push_cast
  rw [pow_add, div_div, div_le_div_iff₀ hz' (by positivity)]
  have h3 : (0 : ℝ) ≤ 2 ^ dep l n * (zS N m m.length l (l - dep l n) (dep l n) * 2 ^ 64) := by positivity
  nlinarith [mul_le_mul_of_nonneg_right h2 h3]

theorem adig_rho (hw : 0 < w) (hok : rhoOK w N m (dI m) (Asum m 1).toNat m.length = true) {n : ℕ} (hn : n ≤ N) :
    |coeff n (rhoS m)| = (adig w (rhoP w N m (dI m) (Asum m 1).toNat m.length) n : ℝ) /
      chS N m m.length m.length := by
  have h1 := rep_sub (rep_ch hB hm hd w N m.length le_rfl) (rep_const w (N + 1) (chS N m m.length m.length)
    (Nat.succ_pos N))
  rw [Nat.sub_self, ← smul_sub] at h1
  have hc := chS_pos N m m.length m.length
  have hc' : (0 : ℝ) < chS N m m.length m.length := by exact_mod_cast hc
  have hok' : 4 * (chT N m (dI m) (Asum m 1).toNat m.length m.length + chS N m m.length m.length) ≤ 2 ^ w :=
    Nat.le_of_ble_eq_true hok
  have h2 := adig_eq h1 hw (by omega) (Nat.lt_succ_of_le hn)
  have e : rhoP w N m (dI m) (Asum m 1).toNat m.length = off w (N + 1)
    (psub w (N + 1) (chP w N m (dI m) (Asum m 1).toNat m.length m.length) (chS N m m.length m.length)) := rfl
  rw [e, h2, map_smul, smul_eq_mul, abs_mul, abs_of_pos hc', rhoS]
  field_simp

end

theorem cdiv_sq (a : ℕ) {c : ℕ} (hc : 0 < c) :
    ((a : ℝ) / c) ^ 2 * 2 ^ 64 ≤ cdiv (Nat.shiftLeft (Nat.pow a 2) 64) (Nat.pow c 2) := by
  have e : ∀ a b : ℕ, Nat.shiftLeft a b = a * 2 ^ b := Nat.shiftLeft_eq
  refine le_trans (le_of_eq ?_) (cdiv_spec _ (pow_pos hc 2))
  rw [e]
  simp only [Nat.pow_eq]
  push_cast
  field_simp
  norm_num

theorem cdiv_one (a : ℕ) {c : ℕ} (hc : 0 < c) : (a : ℝ) / c * 2 ^ 64 ≤ cdiv (Nat.shiftLeft a 64) c := by
  have e : ∀ a b : ℕ, Nat.shiftLeft a b = a * 2 ^ b := Nat.shiftLeft_eq
  refine le_trans (le_of_eq ?_) (cdiv_spec _ hc)
  rw [e]
  push_cast
  field_simp
  norm_num

theorem add_sum_le {a : ℝ} {f : ℕ → ℝ} {A j : ℕ} {F : ℕ → ℕ} (h1 : a * 2 ^ 64 ≤ A)
    (h2 : ∀ l < j, f l * 2 ^ 64 ≤ F l) : (a + ∑ l ∈ range j, f l) * 2 ^ 64 ≤ (Nat.add A (sumTo F j) : ℕ) := by
  rw [Nat.add_eq, sumTo_eq, add_mul, Finset.sum_mul]
  push_cast
  exact add_le_add h1 (Finset.sum_le_sum fun l hl => h2 l (Finset.mem_range.1 hl))

theorem brec_and (a b : Bool) : (Bool.rec false a b : Bool) = true ↔ b = true ∧ a = true := by
  cases a <;> cases b <;> simp

theorem okG (zf : ℕ → ℕ → List ℕ → List ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool) (r : Bool) (u1 u2 : ℕ) (m d : List ℕ)
    (A j : ℕ) (h : (Bool.rec false (allTo (fun l => Bool.rec false
      (allTo (fun σ => zf u1 26 m d A j l (Nat.sub l 5) (dp l) σ) (Nat.pow 2 (dp l)))
      (zf u2 96 m d A j l l 0 0)) j) r : Bool) = true) :
    r = true ∧ ∀ l < j, zf u2 96 m d A j l l 0 0 = true ∧
      ∀ σ < Nat.pow 2 (dp l), zf u1 26 m d A j l (Nat.sub l 5) (dp l) σ = true := by
  rw [brec_and, allTo_iff] at h
  refine ⟨h.1, fun l hl => ?_⟩
  have h1 := h.2 l hl
  rw [brec_and, allTo_iff] at h1
  exact h1

theorem dp_eq (l : ℕ) : dp l = min 5 l := by unfold dp; simp only [Nat.sub_eq]; omega

theorem level_le (hB : PartB) {m : List ℕ} (hm : ∀ l, m.getD l 0 ≤ 14) (hd : dOK m = true) {u1 u2 : ℕ}
    (hw1 : 0 < u1) (hw2 : 0 < u2) {l n : ℕ} (hl : l < m.length) (hn : n ≤ 96)
    (h2 : zOK u2 96 m (dI m) (Asum m 1).toNat m.length l l 0 0 = true)
    (h3 : ∀ σ < Nat.pow 2 (dp l), zOK u1 26 m (dI m) (Asum m 1).toNat m.length l (Nat.sub l 5) (dp l) σ = true) :
    lev2 m l n * 2 ^ 64 ≤ ((Bool.rec (l2K u2 96 m (dI m) (Asum m 1).toNat m.length l l 0 n)
        (l2K u1 26 m (dI m) (Asum m 1).toNat m.length l (Nat.sub l 5) (dp l) n) (Nat.ble n 26) : ℕ) : ℝ) ∧
      levS m l n * 2 ^ 64 ≤ ((Bool.rec (lsK u2 96 m (dI m) (Asum m 1).toNat m.length l l 0 n)
        (lsK u1 26 m (dI m) (Asum m 1).toNat m.length l (Nat.sub l 5) (dp l) n) (Nat.ble n 26) : ℕ) : ℝ) := by
  have hb : Nat.sub l 5 = l - dp l := by rw [dp_eq]; simp only [Nat.sub_eq]; omega
  by_cases h26 : n ≤ 26
  · have hdep : dep l n = dp l := by rw [dp_eq]; unfold dep N1 DP; rw [if_pos h26]
    rw [Nat.ble_eq_true_of_le h26]
    rw [hb] at h3 ⊢
    have h5 : dp l ≤ 5 := by rw [dp_eq]; omega
    exact ⟨lev2_le hB hm hd u1 26 hw1 hl h5 hdep h26 h3, levS_le hB hm hd u1 26 hw1 hl h5 hdep h26 h3⟩
  · have hdep : dep l n = 0 := by unfold dep N1; rw [if_neg h26]
    have hf : Nat.ble n 26 = false := by
      cases hb26 : Nat.ble n 26 with
      | true => exact absurd (Nat.le_of_ble_eq_true hb26) h26
      | false => rfl
    rw [hf]
    have h4 : ∀ σ < 2 ^ 0, zOK u2 96 m (dI m) (Asum m 1).toNat m.length l (l - 0) 0 σ = true := by
      intro σ hσ
      obtain rfl : σ = 0 := by omega
      rw [Nat.sub_zero]
      exact h2
    have h5 := lev2_le hB hm hd u2 96 hw2 hl (Nat.zero_le 5) hdep hn h4
    have h6 := levS_le hB hm hd u2 96 hw2 hl (Nat.zero_le 5) hdep hn h4
    rw [Nat.sub_zero] at h5 h6
    exact ⟨h5, h6⟩

theorem sums_le (hB : PartB) {m : List ℕ} (hm : ∀ l, m.getD l 0 ≤ 14) (hd : dOK m = true) {u1 u2 : ℕ}
    (hw1 : 0 < u1) (hw2 : 0 < u2) (hok : okK u1 u2 m (dI m) (Asum m 1).toNat m.length = true) {n : ℕ} (hn : n ≤ 96) :
    (coeff n (rhoS m) ^ 2 + ∑ l ∈ range m.length, lev2 m l n) * 2 ^ 64 ≤
      (sK u1 u2 m (dI m) (Asum m 1).toNat m.length n : ℝ) ∧
    (|coeff n (rhoS m)| + ∑ l ∈ range m.length, levS m l n) * 2 ^ 64 ≤
      (mK u1 u2 m (dI m) (Asum m 1).toNat m.length n : ℝ) := by
  unfold okK at hok
  obtain ⟨hrho, hlv⟩ := okG zOK _ u1 u2 m (dI m) (Asum m 1).toNat m.length hok
  have hr := adig_rho hB hm hd u2 96 hw2 hrho hn
  have hc := chS_pos 96 m m.length m.length
  have key := fun l (hl : l < m.length) => level_le hB hm hd hw1 hw2 hl hn (hlv l hl).1 (hlv l hl).2
  constructor
  · unfold sK
    refine add_sum_le ?_ fun l hl => (key l hl).1
    rw [← sq_abs, hr]
    exact cdiv_sq _ hc
  · unfold mK
    refine add_sum_le ?_ fun l hl => (key l hl).2
    rw [hr]
    exact cdiv_one _ hc

theorem heavy_eq (m : List ℕ) : heavy m =
    (dOK m && m.all (fun x => Nat.ble x 14) && okK (w1 m.length) (w2 m.length) m (dI m) (Asum m 1).toNat m.length,
    (List.range 97).map (sK (w1 m.length) (w2 m.length) m (dI m) (Asum m 1).toNat m.length),
    (List.range 97).map (mK (w1 m.length) (w2 m.length) m (dI m) (Asum m 1).toNat m.length)) := rfl

theorem getD_map_range (f : ℕ → ℕ) {n : ℕ} (hn : n ≤ 96) : ((List.range 97).map f).getD n 0 = f n := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega)]; rfl

theorem heavy_sound_of (hB : PartB) (m : List ℕ) (h : (heavy m).1 = true) :
    Cert.SumsOK m (heavy m).2.1 (heavy m).2.2 := by
  rw [heavy_eq] at h ⊢
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨hd, h14⟩, hok⟩ := h
  have hm : ∀ l, m.getD l 0 ≤ 14 := by
    intro l
    rw [List.getD_eq_getElem?_getD]
    cases hl : m[l]? with
    | none => simp
    | some x => exact Nat.le_of_ble_eq_true (h14 x (List.mem_of_getElem? hl))
  have hw1 : 0 < w1 m.length := by unfold w1; omega
  have hw2 : 0 < w2 m.length := by unfold w2; omega
  intro n hn
  have hn' : n ≤ 96 := hn
  dsimp only
  rw [getD_map_range _ hn', getD_map_range _ hn']
  exact sums_le hB hm hd hw1 hw2 hok hn'

end Rime.Lemmas.Sampler.S.K
