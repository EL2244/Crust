import Moulin.Proof.Nonce.TabDbl
import Moulin.Proof.Nonce.TabMeh
import Moulin.Proof.Nonce.TabPair

open Finset
open Moulin.Proof.Renyi

set_option linter.constructorNameAsVariable false

namespace Moulin.Proof.Nonce
open Moulin.Proof.Nonce.Htab Moulin.Proof.Nonce.Hcnt Moulin.Proof.Nonce.Hpair
open Moulin.Proof.Renyi.H.Htab (cdiv mulU pwU)

namespace Hasm

theorem vec_good {W P k m x0 : ℕ} {g kc : ℕ → ℕ} {F : ℕ → ℝ} {α : ℝ} {κ : ℕ → ℝ} (hW : 0 < W)
    (hPW : P ≤ W) (hmk : m ≤ k) (hk : k ≤ 16) (hm : m ≤ 15)
    (hg : ∀ n, Real.exp (α * 2 ^ n) * 2 ^ P ≤ g n) (hkc : ∀ i ≤ 16, Real.exp (κ i) * 2 ^ P ≤ kc i)
    (hF : ∀ i s, F (2 ^ i + s) = F s * Real.exp (α * 2 ^ (i + 1) * s) * Real.exp (κ i))
    (hF0 : ∀ s, 0 ≤ F s) (hx0 : F 0 ≤ x0)
    (hB : dblB P g (kc k) k m (qB P g kc x0 k) < 2 ^ (W - P)) :
    Good W (2 ^ k + 2 ^ m) (dbl W P 15 g (kc k) k m (qv W P 15 g kc x0 k)) F
      (dblB P g (kc k) k m (qB P g kc x0 k)) := by
  have hle : qB P g kc x0 k ≤ dblB P g (kc k) k m (qB P g kc x0 k) := le_max_left _ _
  have hq := qv_good (K := 15) hW hPW hg (fun i hi => hkc i (by omega)) hF hF0 hx0 k (by omega)
    (lt_of_le_of_lt hle hB)
  refine (dbl_good (K := 15) hW hPW hmk hm hg (hkc k hk) hq hF0 hB).mono (fun s _ => ?_) le_rfl
  split_ifs with h'
  · exact le_rfl
  · have := hF k (s - 2 ^ k)
    rw [show 2 ^ k + (s - 2 ^ k) = s by omega] at this
    rw [this]

theorem vecE_good {W P Q r0 r1 : ℕ} {a : ℝ} (hW : 0 < W) (hPW : P ≤ W) (hPQ : P ≤ Q)
    (h0 : Real.exp a * 2 ^ Q ≤ r0) (h1 : Real.exp (-a) * 2 ^ Q ≤ r1)
    (hB : bndE P Q r0 r1 < 2 ^ (W - P)) :
    Good W (2 ^ 16 + 2 ^ 12) (vecE W P Q r0 r1) (fun s => Real.exp (a * ((s : ℝ) - T) ^ 2) * 2 ^ P)
      (bndE P Q r0 r1) := by
  refine vec_good (α := a) (κ := fun i => a * ((2 : ℝ) ^ i * 2 ^ i - 2 ^ (i + 1) * T)) hW hPW
    (by norm_num) le_rfl (by norm_num) (fun n => cdiv_shift hPQ (sqs_ge h0 n)) (fun i hi => ?_)
    (fun i s => ?_) (fun s => by positivity) ?_ hB
  · have h16 : 2 ^ i ≤ 2 ^ 16 := Nat.pow_le_pow_right (by norm_num) hi
    have hle : 2 ^ i ≤ 2 * T := h16.trans (by unfold T; norm_num)
    have hn : 2 ^ i * (2 * T - 2 ^ i) < 2 ^ 40 :=
      lt_of_le_of_lt (Nat.mul_le_mul h16 (Nat.sub_le _ _)) (by unfold T; norm_num)
    have h := cdiv_shift hPQ (pwU_ge h1 40 _ hn)
    have e : -a * ((2 ^ i * (2 * T - 2 ^ i) : ℕ) : ℝ) = a * ((2 : ℝ) ^ i * 2 ^ i - 2 ^ (i + 1) * T) := by
      rw [Nat.cast_mul, Nat.cast_sub hle]; push_cast; ring
    rw [e] at h
    exact h
  · have e : a * (((2 ^ i + s : ℕ) : ℝ) - T) ^ 2 = a * ((s : ℝ) - T) ^ 2 + a * 2 ^ (i + 1) * s +
        a * ((2 : ℝ) ^ i * 2 ^ i - 2 ^ (i + 1) * T) := by push_cast; ring
    rw [e, Real.exp_add, Real.exp_add]; ring
  · have h := cdiv_shift hPQ (pwU_ge h0 40 (T * T) (by unfold T; norm_num))
    have e : a * ((T * T : ℕ) : ℝ) = a * (((0 : ℕ) : ℝ) - T) ^ 2 := by push_cast; ring
    rw [e] at h
    exact h

theorem vecG_good {W P Q k m s0 : ℕ} {g : ℝ} (hW : 0 < W) (hPW : P ≤ W) (hPQ : P ≤ Q) (hmk : m ≤ k)
    (hk : k ≤ 16) (hm : m ≤ 15) (h0 : Real.exp (-g) * 2 ^ Q ≤ s0)
    (hB : bndG P Q k m s0 < 2 ^ (W - P)) :
    Good W (2 ^ k + 2 ^ m) (vecG W P Q k m s0) (fun d => Real.exp (-g * (d : ℝ) ^ 2) * 2 ^ P)
      (bndG P Q k m s0) := by
  refine vec_good (α := -g) (κ := fun i => -g * 2 ^ (2 * i)) hW hPW hmk hk hm
    (fun n => cdiv_shift hPQ (sqs_ge h0 n)) (fun i _ => cdiv_shift hPQ (sqs_ge h0 (2 * i)))
    (fun i s => ?_) (fun s => by positivity) (by simp) hB
  have e : -g * ((2 ^ i + s : ℕ) : ℝ) ^ 2 = -g * (s : ℝ) ^ 2 + -g * 2 ^ (i + 1) * s + -g * 2 ^ (2 * i) := by
    push_cast; ring
  rw [e, Real.exp_add, Real.exp_add]; ring

lemma mehler_eq (z a b : ℝ) (hz0 : 0 ≤ z) (hz1 : z < 1) :
    mehler z a b = (√(1 - z ^ 2))⁻¹ *
      Real.exp (z / (2 * (1 + z)) * (a ^ 2 + b ^ 2) - z / (2 * (1 - z ^ 2)) * (a - b) ^ 2) := by
  unfold mehler
  have h1 : 1 - z ^ 2 ≠ 0 := by nlinarith
  have h2 : 1 + z ≠ 0 := by linarith
  congr 2
  field_simp
  ring

lemma V4_pos : (0 : ℝ) < V4 := by unfold V4; norm_num

lemma expo (z t u : ℝ) (hz0 : 0 ≤ z) (hz1 : z < 1) :
    z / (2 * (1 + z)) * ((t / σ) ^ 2 + (u / σ) ^ 2) - z / (2 * (1 - z ^ 2)) * (t / σ - u / σ) ^ 2 =
      z / ((1 + z) * (V4 / 2)) * t ^ 2 + z / ((1 + z) * (V4 / 2)) * u ^ 2 +
        -(z / ((1 - z ^ 2) * (V4 / 2))) * (t - u) ^ 2 := by
  have hs := σ_sq
  have hV := V4_pos
  have h1 : 1 - z ^ 2 ≠ 0 := by nlinarith
  have h2 : 1 + z ≠ 0 := by linarith
  have e1 : (t / σ) ^ 2 + (u / σ) ^ 2 = (t ^ 2 + u ^ 2) / (V4 / 4) := by rw [div_pow, div_pow, hs]; ring
  have e2 : (t / σ - u / σ) ^ 2 = (t - u) ^ 2 / (V4 / 4) := by rw [← sub_div, div_pow, hs]
  rw [e1, e2]
  field_simp
  ring

lemma vsum_sub_head {W n c : ℕ} {a : ℕ → ℕ} (hn : 0 < n) (hc : c ≤ a 0) :
    vsum W n a - c = vsum W n (fun i => if i = 0 then a 0 - c else a i) := by
  have e : vsum W n (fun i => if i = 0 then c else 0) = c := by
    unfold vsum
    rw [sum_eq_single_of_mem 0 (mem_range.2 hn) (fun i _ hi => by simp [hi])]
    simp
  have h := vsum_sub (W := W) (n := n) (a := a) (b := fun i => if i = 0 then c else 0) (fun i _ => by
    split_ifs with h
    · rw [h]; exact hc
    · exact Nat.zero_le _)
  rw [e] at h
  rw [h]
  refine vsum_congr fun i _ => ?_
  split_ifs with h
  · rw [h]
  · rfl

lemma two_pow_pred {n : ℕ} (h : 0 < n) : 2 ^ n = 2 * 2 ^ (n - 1) := by
  rw [← pow_succ', Nat.sub_add_cancel h]

lemma sum_room {W P b x : ℕ} (hPW : P ≤ W) (hP : 22 ≤ P) (hb : b < 2 ^ (W - P)) (h : x ≤ 2 ^ 21 * b) :
    x < 2 ^ W - 1 := by
  have h1 : 2 ^ 21 * 2 ^ (W - P) ≤ 2 ^ (W - 1) := by
    rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2 := two_pow_pred (n := W) (by omega)
  have h3 : 2 ^ 21 * b + 2 ^ 21 ≤ 2 ^ 21 * 2 ^ (W - P) := by
    rw [← mul_add_one]; exact Nat.mul_le_mul_left _ hb
  generalize 2 ^ (W - P) = u at *
  generalize 2 ^ (W - 1) = v at *
  omega

lemma half_le {P x : ℕ} (hP : 0 < P) (h : 2 ^ P ≤ x) : 2 ^ P ≤ 2 * (x - 2 ^ (P - 1)) := by
  have h2 := two_pow_pred hP
  generalize 2 ^ (P - 1) = v at *
  omega

lemma final_arith {c Z Y : ℝ} {cnum cexp mm e P : ℕ} (hc : c ≤ (cnum : ℝ) / 2 ^ cexp) (hZ0 : 0 ≤ Z)
    (hZ : Z ≤ 2 * Y / 2 ^ (3 * P))
    (hfin : (cnum : ℝ) * Y * 2 ^ e ≤ (2 ^ e + mm) * (2 ^ cexp * 2 ^ 41 * 2 ^ (3 * P))) :
    c / 2 ^ 42 * Z ≤ 1 + (mm : ℝ) / 2 ^ e :=
  calc c / 2 ^ 42 * Z ≤ ((cnum : ℝ) / 2 ^ cexp) / 2 ^ 42 * (2 * Y / 2 ^ (3 * P)) :=
        mul_le_mul (div_le_div_of_nonneg_right hc (by norm_num)) hZ hZ0 (by positivity)
    _ = (cnum : ℝ) * Y * 2 ^ e / (2 ^ cexp * 2 ^ 41 * 2 ^ (3 * P) * 2 ^ e) := by
        field_simp
    _ ≤ (2 ^ e + mm) * (2 ^ cexp * 2 ^ 41 * 2 ^ (3 * P)) / (2 ^ cexp * 2 ^ 41 * 2 ^ (3 * P) * 2 ^ e) :=
        div_le_div_of_nonneg_right hfin (by positivity)
    _ = 1 + (mm : ℝ) / 2 ^ e := by field_simp

theorem Mbound {W P Q k m r0 r1 s0 cnum cexp mm e : ℕ} {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1)
    (hPW : P ≤ W) (hP : 22 ≤ P) (hPQ : P ≤ Q) (hmk : m ≤ k) (hk : k ≤ 16) (hm : m ≤ 15)
    (er0 : Real.exp (z / ((1 + z) * (V4 / 2))) * 2 ^ Q ≤ r0)
    (er1 : Real.exp (-(z / ((1 + z) * (V4 / 2)))) * 2 ^ Q ≤ r1)
    (es0 : Real.exp (-(z / ((1 - z ^ 2) * (V4 / 2)))) * 2 ^ Q ≤ s0)
    (hc : (√(1 - z ^ 2))⁻¹ ≤ (cnum : ℝ) / 2 ^ cexp)
    (hchk : chkV W P Q k m r0 r1 s0 cnum cexp mm e = true) :
    ∑ ω : Om, ∑ ω' : Om, 1 / 2 ^ 42 * mehler z (law.val ω) (law.val ω') ≤ 1 + (mm : ℝ) / 2 ^ e := by
  have hW : 0 < W := by omega
  have hW22 : 22 ≤ W := by omega
  have hP0 : 0 < P := by omega
  have hTn : 2 * T < 2 * (2 * T + 1) + (2 ^ k + 2 ^ m) := lt_of_lt_of_le (by omega) (Nat.le_add_right _ _)
  generalize haR : z / ((1 + z) * (V4 / 2)) = aR at er0 er1
  generalize hgR : z / ((1 - z ^ 2) * (V4 / 2)) = gR at es0
  have hg0 : 0 ≤ gR := by
    rw [← hgR]
    have := V4_pos
    have : 0 < 1 - z ^ 2 := by nlinarith
    positivity
  unfold chkV at hchk
  simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at hchk
  obtain ⟨⟨⟨hbE, hbG⟩, hcar⟩, hfin⟩ := hchk
  have hW2 : 2 ^ (W - P) ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _)
  obtain ⟨ea, hEa, hEb⟩ := vecE_good hW hPW hPQ er0 er1 hbE
  obtain ⟨ga, hGa, hGb⟩ := vecG_good hW hPW hPQ hmk hk hm es0 hbG
  have hT1 : 2 * T + 1 ≤ 2 ^ 16 + 2 ^ 12 := by unfold T; norm_num
  have hT2 : 2 * T + 1 ≤ 2 ^ 17 := by unfold T; norm_num
  have hA : vecA W P Q r0 r1 = vsum W (2 * T + 1) (fun s => cnt s * ea s) := by
    unfold vecA
    rw [rep_eq, pmfP_vsum, hEa]
    exact pmul_eq hW hW22 hT2 hT1 (fun s _ => lt_of_le_of_lt (cnt_le s) (by norm_num))
      (fun i hi => lt_of_le_of_lt (hEb i hi).2 (lt_of_lt_of_le hbE hW2))
  generalize hSA : ∑ s ∈ range (2 * T + 1), cnt s * ea s = SA
  have hSAle : SA ≤ 2 ^ 21 * bndE P Q r0 r1 := by
    rw [← hSA, ← sum_cnt, sum_mul]
    exact sum_le_sum fun s hs => Nat.mul_le_mul_left _ (hEb s (lt_of_lt_of_le (mem_range.1 hs) hT1)).2
  have hSAlt : SA < 2 ^ W - 1 := sum_room hPW hP hbE hSAle
  have hmod : vecA W P Q r0 r1 % (2 ^ W - 1) = SA := by
    rw [hA, vsum_mod, hSA, Nat.mod_eq_of_lt hSAlt]
  rw [hmod] at hcar hfin
  have hnG : 0 < 2 ^ k + 2 ^ m := by positivity
  have hga0 : 2 ^ P ≤ ga 0 := by
    have h := (hGb 0 hnG).1
    simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      Real.exp_zero, one_mul] at h
    exact_mod_cast h
  have hG' := vsum_sub_head (W := W) (a := ga) (c := 2 ^ (P - 1)) hnG
    ((Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _)).trans hga0)
  have hgB : ∀ j < 2 ^ k + 2 ^ m, (fun i => if i = 0 then ga 0 - 2 ^ (P - 1) else ga i) j ≤ bndG P Q k m s0 := by
    intro j hj
    dsimp only
    split_ifs
    · exact (Nat.sub_le _ _).trans (hGb 0 hnG).2
    · exact (hGb j hj).2
  have hcar' : (∑ s ∈ range (2 * T + 1), cnt s * ea s) ^ 2 * bndG P Q k m s0 < 2 ^ W := by
    rw [hSA, pow_two]; exact hcar
  rw [hGa, hG', hA, central_eq hW (bndG P Q k m s0) hgB hcar' (2 * T) hTn] at hfin
  generalize hS : coef3 (2 * T + 1) (2 ^ k + 2 ^ m) (fun s => cnt s * ea s)
    (fun i => if i = 0 then ga 0 - 2 ^ (P - 1) else ga i) (2 * T) = S at hfin
  have hGD : ∀ d : ℕ, 2 ^ k + 2 ^ m ≤ d →
      Real.exp (-gR * (((-(d : ℤ) : ℤ) : ℝ)) ^ 2) * 2 ^ P ≤ gD Q P k m s0 := by
    intro d hd
    have h1 : 2 ^ k ≤ 2 ^ 16 := Nat.pow_le_pow_right (by norm_num) hk
    have h2 : 2 ^ m ≤ 2 ^ 15 := Nat.pow_le_pow_right (by norm_num) hm
    have hn : (2 ^ k + 2 ^ m) * (2 ^ k + 2 ^ m) < 2 ^ 40 :=
      lt_of_le_of_lt (Nat.mul_le_mul (Nat.add_le_add h1 h2) (Nat.add_le_add h1 h2)) (by norm_num)
    refine le_trans ?_ (cdiv_shift hPQ (pwU_ge es0 40 _ hn))
    have hd' : (((2 ^ k + 2 ^ m) * (2 ^ k + 2 ^ m) : ℕ) : ℝ) ≤ (d : ℝ) ^ 2 := by
      rw [pow_two]; exact_mod_cast Nat.mul_le_mul hd hd
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (by positivity)
    rw [Int.cast_neg, Int.cast_natCast, neg_sq]
    exact mul_le_mul_of_nonpos_left hd' (neg_nonpos.2 hg0)
  have hpb := pair_bound T (2 ^ k + 2 ^ m) P (gD Q P k m s0) cnt ea
    (fun i => if i = 0 then ga 0 - 2 ^ (P - 1) else ga i)
    (fun t : ℤ => Real.exp (aR * (t : ℝ) ^ 2)) (fun d : ℤ => Real.exp (-gR * (d : ℝ) ^ 2))
    (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le) (by simp)
    (fun s hs => by
      have h := (hEb s (lt_of_lt_of_le hs hT1)).1
      rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
      exact h)
    (fun d hd h0 => by
      have h := (hGb d hd).1
      rw [if_neg h0.ne', Int.cast_neg, Int.cast_natCast, neg_sq]
      exact h)
    (fun _ => by rw [if_pos rfl]; exact half_le hP0 hga0) hGD
  rw [hS, ← Nat.cast_sum, hSA] at hpb
  have hfold := atoms_fold (fun t : ℤ => Real.exp (aR * (t : ℝ) ^ 2))
    (fun d : ℤ => Real.exp (-gR * (d : ℝ) ^ 2)) (fun t => by rw [Int.cast_neg, neg_sq])
    (fun t => by rw [Int.cast_neg, neg_sq])
  have hval := atoms_values (fun t u : ℤ => Real.exp (aR * (t : ℝ) ^ 2) * Real.exp (aR * (u : ℝ) ^ 2) *
    Real.exp (-gR * ((t + u : ℤ) : ℝ) ^ 2) * φ (t + u))
  have hsum := (hfold.trans hval).trans_le hpb
  have hM1 : ∑ ω : Om, ∑ ω' : Om, 1 / 2 ^ 42 * mehler z (law.val ω) (law.val ω') =
      (√(1 - z ^ 2))⁻¹ / 2 ^ 42 * ∑ ω : Om, ∑ ω' : Om, Real.exp (aR * (tv ω : ℝ) ^ 2) *
        Real.exp (aR * (tv ω' : ℝ) ^ 2) * Real.exp (-gR * ((tv ω - tv ω' : ℤ) : ℝ) ^ 2) := by
    rw [mul_sum]
    refine sum_congr rfl fun ω _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun ω' _ => ?_
    show 1 / 2 ^ 42 * mehler z ((tv ω : ℝ) / σ) ((tv ω' : ℝ) / σ) = _
    rw [mehler_eq z _ _ hz0 hz1, expo z _ _ hz0 hz1, haR, hgR, Real.exp_add, Real.exp_add, Int.cast_sub]
    ring
  rw [hM1]
  have hS0 : 0 ≤ ∑ ω : Om, ∑ ω' : Om, Real.exp (aR * (tv ω : ℝ) ^ 2) *
      Real.exp (aR * (tv ω' : ℝ) ^ 2) * Real.exp (-gR * ((tv ω - tv ω' : ℤ) : ℝ) ^ 2) :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => by positivity
  have hfin' : (cnum : ℝ) * (S + gD Q P k m s0 * (SA : ℝ) ^ 2) * 2 ^ e ≤
      (2 ^ e + mm) * (2 ^ cexp * 2 ^ 41 * 2 ^ (3 * P)) := by
    have h := (Nat.cast_le (α := ℝ)).2 hfin
    rw [pow_add, pow_add] at h
    push_cast at h
    rw [pow_two]
    refine h.trans (le_of_eq ?_)
    norm_num
  exact final_arith hc hS0 hsum hfin'

def up (x : ℚ) : ℚ := 1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 60
def dn (x : ℚ) : ℚ := 1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24

lemma taylor (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    Real.exp x ≤ 1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 60 ∧
    Real.exp (-x) ≤ 1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24 := by
  constructor
  · have h := Real.exp_bound' h0 h1 (n := 5) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
    norm_num at h
    nlinarith [pow_nonneg h0 5]
  · have hS := Real.sum_le_exp_of_nonneg h0 6
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hS
    norm_num at hS
    have hpos : 0 < 1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120 := by positivity
    have hprod : 1 ≤ (1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120) *
        (1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24) := by
      nlinarith [pow_nonneg h0 5, pow_nonneg h0 6, pow_nonneg h0 7, pow_nonneg h0 8,
        pow_nonneg h0 9]
    rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos x)]
    nlinarith [Real.exp_pos x]

def zz (y : ℚ) : ℚ := y * (160 / 161)
def aa (y : ℚ) : ℚ := zz y / ((1 + zz y) * (V4 / 2))
def gg (y : ℚ) : ℚ := zz y / ((1 - zz y ^ 2) * (V4 / 2))

structure PtOK (y : ℚ) (k m r0 r1 s0 cnum : ℕ) : Prop where
  y0 : 0 ≤ y
  y1 : y ≤ 1
  a0 : 0 ≤ aa y
  a1 : aa y ≤ 1
  g0 : 0 ≤ gg y
  g1 : gg y ≤ 1
  r0 : up (aa y) * 2 ^ 128 ≤ r0
  r1 : dn (aa y) * 2 ^ 128 ≤ r1
  s0 : dn (gg y) * 2 ^ 128 ≤ s0
  c : 2 ^ 240 ≤ (cnum : ℚ) ^ 2 * (1 - zz y ^ 2)
  mle : m ≤ k
  k16 : k ≤ 16
  m15 : m ≤ 15

lemma exp_up {x : ℚ} {r : ℕ} (h0 : 0 ≤ x) (h1 : x ≤ 1) (h : up x * 2 ^ 128 ≤ r) :
    Real.exp (x : ℝ) * 2 ^ 128 ≤ (r : ℝ) := by
  have ht := (taylor (x : ℝ) (by exact_mod_cast h0) (by exact_mod_cast h1)).1
  have h' : ((up x * 2 ^ 128 : ℚ) : ℝ) ≤ ((r : ℚ) : ℝ) := by exact_mod_cast h
  unfold up at h'; push_cast at h'
  nlinarith [Real.exp_pos (x : ℝ)]

lemma exp_dn {x : ℚ} {r : ℕ} (h0 : 0 ≤ x) (h1 : x ≤ 1) (h : dn x * 2 ^ 128 ≤ r) :
    Real.exp (-(x : ℝ)) * 2 ^ 128 ≤ (r : ℝ) := by
  have ht := (taylor (x : ℝ) (by exact_mod_cast h0) (by exact_mod_cast h1)).2
  have h' : ((dn x * 2 ^ 128 : ℚ) : ℝ) ≤ ((r : ℚ) : ℝ) := by exact_mod_cast h
  unfold dn at h'; push_cast at h'
  nlinarith [Real.exp_pos (-(x : ℝ))]

lemma c_le {z : ℝ} {cnum : ℕ} (hz0 : 0 ≤ z) (hz1 : z < 1) (h : 2 ^ 240 ≤ (cnum : ℝ) ^ 2 * (1 - z ^ 2)) :
    (√(1 - z ^ 2))⁻¹ ≤ (cnum : ℝ) / 2 ^ 120 := by
  have hp : 0 < 1 - z ^ 2 := sub_pos.2 (pow_lt_one₀ hz0 hz1 two_ne_zero)
  have hs : 0 < √(1 - z ^ 2) := Real.sqrt_pos.2 hp
  rw [inv_le_iff_one_le_mul₀ hs]
  have h2 : (2 : ℝ) ^ 120 ≤ cnum * √(1 - z ^ 2) := by
    have : ((2 : ℝ) ^ 120) ^ 2 ≤ (cnum * √(1 - z ^ 2)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hp.le]; nlinarith
    have hc : 0 ≤ (cnum : ℝ) * √(1 - z ^ 2) := by positivity
    exact (sq_le_sq₀ (by positivity) hc).1 this
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; linarith

theorem Xbound {y : ℚ} {k m r0 r1 s0 cnum mm e : ℕ} (hp : PtOK y k m r0 r1 s0 cnum)
    (hchk : chkV 216 56 128 k m r0 r1 s0 cnum 120 mm e = true) (n : ℕ) :
    ∑ j ∈ range n, law.d rho j ^ 2 * (y : ℝ) ^ j ≤ (mm : ℝ) / 2 ^ e := by
  have hz : (y : ℝ) * rho ^ 2 = ((zz y : ℚ) : ℝ) := by rw [rho_sq]; unfold zz; push_cast; ring
  have hy0 : (0 : ℝ) ≤ y := by exact_mod_cast hp.y0
  have hy1 : (y : ℝ) ≤ 1 := by exact_mod_cast hp.y1
  have hz0 : 0 ≤ (y : ℝ) * rho ^ 2 := by positivity
  have hz1 : (y : ℝ) * rho ^ 2 < 1 := by rw [rho_sq]; linarith
  have h1 := Hmeh.partial_le hy0 (specMehlerSum (y : ℝ) hy0 hz1) n
  have haa : ((aa y : ℚ) : ℝ) = (y : ℝ) * rho ^ 2 / ((1 + (y : ℝ) * rho ^ 2) * (V4 / 2)) := by
    rw [hz]; unfold aa; push_cast; ring
  have hgg : ((gg y : ℚ) : ℝ) = (y : ℝ) * rho ^ 2 / ((1 - ((y : ℝ) * rho ^ 2) ^ 2) * (V4 / 2)) := by
    rw [hz]; unfold gg; push_cast; ring
  have hc : (√(1 - ((y : ℝ) * rho ^ 2) ^ 2))⁻¹ ≤ (cnum : ℝ) / 2 ^ 120 := by
    refine c_le hz0 hz1 ?_
    have h' := (Rat.cast_le (K := ℝ)).2 hp.c
    rw [hz]
    simpa only [Rat.cast_pow, Rat.cast_mul, Rat.cast_sub, Rat.cast_one, Rat.cast_natCast,
      Rat.cast_ofNat] using h'
  have hM := Mbound hz0 hz1 (by norm_num) (by norm_num) (by norm_num) hp.mle hp.k16 hp.m15
    (haa ▸ exp_up hp.a0 hp.a1 hp.r0) (haa ▸ exp_dn hp.a0 hp.a1 hp.r1) (hgg ▸ exp_dn hp.g0 hp.g1 hp.s0)
    hc hchk
  linarith

end Hasm

end Moulin.Proof.Nonce
