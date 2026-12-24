import Rime.Proof.Lemmas.Sampler.SAsmDefs

open scoped BigOperators

namespace Rime.Lemmas.Sampler.S.Asm
open Rime.Lemmas.Sampler

theorem TT_sq (m : List ℕ) : TT m ^ 2 = 4 * 4 ^ m.length := by
  unfold TT
  have : ((2 : ℝ) ^ (m.length + 1)) ^ 2 = ((2 : ℝ) ^ 2) ^ (m.length + 1) := by
    rw [← pow_mul, ← pow_mul, mul_comm]
  rw [this, pow_succ]; norm_num; ring

theorem TT_pos (m : List ℕ) : 0 < TT m := by unfold TT; positivity

theorem ndiv_bounds (a b : ℕ) (hb : 0 < b) :
    ((a / b : ℕ) : ℝ) ≤ (a : ℝ) / b ∧ (a : ℝ) / b < ((a / b : ℕ) : ℝ) + 1 := by
  refine ⟨Nat.cast_div_le, ?_⟩
  have h := Nat.lt_div_mul_add (a := a) hb
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  rw [div_lt_iff₀ hb']
  have : (a : ℝ) < ((a / b : ℕ) : ℝ) * b + b := by exact_mod_cast h
  linarith

theorem q_bounds (num den : ℕ) (hden : 0 < den) (c : ℕ) :
    ((c * num / (4 ^ jj num den * den) : ℕ) : ℝ) ≤ c * V0 num den ∧
      (c : ℝ) * V0 num den < ((c * num / (4 ^ jj num den * den) : ℕ) : ℝ) + 1 := by
  have hb : 0 < 4 ^ jj num den * den := by positivity
  have h := ndiv_bounds (c * num) (4 ^ jj num den * den) hb
  have e : ((c * num : ℕ) : ℝ) / ((4 ^ jj num den * den : ℕ) : ℝ) = c * V0 num den := by
    unfold V0 VV; push_cast
    have : (den : ℝ) ≠ 0 := by exact_mod_cast hden.ne'
    field_simp
  rw [e] at h
  exact h

theorem cnt_i (num den : ℕ) (hden : 0 < den) (hP : Par (ladder num den) (4 * VV num den)) :
    124 ≤ V0 num den ∧ V0 num den ≤ 496 ∧ V0 num den - 1 ≤ vv num den ∧ vv num den ≤ V0 num den ∧
    496 ≤ VV num den ∧ 0 < UU num den ∧ 4 * VV num den = TT (ladder num den) ^ 2 * V0 num den ∧
    UU num den = TT (ladder num den) ^ 2 * vv num den ∧ 0 < num := by
  set m := ladder num den with hm
  have hT2 := TT_sq m
  have hTp := TT_pos m
  have h4 : (0 : ℝ) < 4 ^ m.length := by positivity
  have hW : 4 * VV num den = TT m ^ 2 * V0 num den := by
    unfold V0 jj; rw [← hm, hT2]; field_simp
  have hU : UU num den = TT m ^ 2 * vv num den := by
    unfold vv; rw [← hm]; field_simp
  have hlo := hP.lo
  have hhi := hP.hi
  have ha1 := hP.a1
  have hA0 : (0 : ℝ) ≤ (Asum m 1 : ℝ) := by exact_mod_cast (show (0 : ℤ) ≤ Asum m 1 by
      unfold Asum; exact List.sum_nonneg (by intro x hx; simp only [List.mem_map] at hx; obtain ⟨a, _, rfl⟩ := hx; positivity))
  have hT2p : 0 < TT m ^ 2 := by positivity
  have h1 : 124 ≤ V0 num den := by
    rw [hW] at hlo; exact le_of_mul_le_mul_left (by linarith) hT2p
  have h2 : V0 num den ≤ 496 := by
    rw [hW] at hhi; exact le_of_mul_le_mul_left (by linarith) hT2p
  have hUv : UU num den = TT m ^ 2 * V0 num den - (Asum m 1 : ℝ) := by unfold UU; rw [hW]
  have h3 : V0 num den - 1 ≤ vv num den := by
    have : TT m ^ 2 * (V0 num den - 1) ≤ TT m ^ 2 * vv num den := by rw [← hU, hUv]; nlinarith
    exact le_of_mul_le_mul_left this hT2p
  have h4' : vv num den ≤ V0 num den := by
    have : TT m ^ 2 * vv num den ≤ TT m ^ 2 * V0 num den := by rw [← hU, hUv]; linarith
    exact le_of_mul_le_mul_left this hT2p
  have hj1 : 1 ≤ m.length := hP.j1
  have h5 : 496 ≤ VV num den := by
    have e : VV num den = V0 num den * 4 ^ m.length := by unfold V0 jj; rw [← hm]; field_simp
    have : (4 : ℝ) ≤ 4 ^ m.length := by
      calc (4 : ℝ) = 4 ^ 1 := by norm_num
        _ ≤ 4 ^ m.length := pow_le_pow_right₀ (by norm_num) hj1
    rw [e]; nlinarith
  have h6 : 0 < UU num den := by
    rw [hU]; have : 0 < vv num den := by linarith
    positivity
  have h7 : 0 < num := by
    by_contra hc
    have : num = 0 := by omega
    have : VV num den = 0 := by unfold VV; rw [this]; simp
    linarith
  exact ⟨h1, h2, h3, h4', h5, h6, hW, hU, h7⟩

theorem sq_le_q (num den : ℕ) (k : ℕ) (c : ℕ) (hk : k ≤ Nat.sqrt (c * num / (4 ^ jj num den * den))) :
    k ^ 2 ≤ c * num / (4 ^ jj num den * den) :=
  (Nat.le_sqrt'.1 hk)

theorem cut_sq_le (num den : ℕ) : cutN num den ^ 2 ≤ 144 * num / (4 ^ jj num den * den) := by
  apply sq_le_q; unfold cutN; exact min_le_right _ _

theorem cut_k1_core (c a q p : ℕ) (hc : c ^ 2 ≤ q) (hp : p < (a + 1) ^ 2) (hqp : 100 * q < 144 * p + 144)
    (hq : q ≤ 64944) : c ≤ a + 43 := by
  by_contra h
  push_neg at h
  have h1 : (a + 44) ^ 2 ≤ q := le_trans (Nat.pow_le_pow_left (by omega) 2) hc
  have h2 : p + 1 ≤ (a + 1) ^ 2 := hp
  have h3 : 100 * (a + 44) ^ 2 < 144 * (a + 1) ^ 2 := by nlinarith
  have h4 : 216 ≤ a + 1 := by nlinarith
  nlinarith

theorem cnt_ii (num den : ℕ) (hden : 0 < den) (hP : Par (ladder num den) (4 * VV num den)) :
    (cutN num den : ℝ) * TT (ladder num den) ≤ 12 * √(4 * VV num den) ∧
    ((cutN num den : ℝ) + 11) * TT (ladder num den) ≤ 13 * √(4 * VV num den) ∧
    k1N num den ≤ cutN num den ∧ cutN num den ≤ k1N num den + 43 ∧
    ((k1N num den : ℕ) : ℝ) ^ 2 ≤ 100 * V0 num den := by
  obtain ⟨h1, h2, -, -, -, -, hW, -, -⟩ := cnt_i num den hden hP
  set m := ladder num den with hm
  have hTp := TT_pos m
  have hq144 := q_bounds num den hden 144
  have hq100 := q_bounds num den hden 100
  simp only [Nat.cast_ofNat] at hq144 hq100
  set q144 := 144 * num / (4 ^ jj num den * den) with hq144d
  set q100 := 100 * num / (4 ^ jj num den * den) with hq100d
  have hcsq : ((cutN num den : ℕ) : ℝ) ^ 2 ≤ 144 * V0 num den := by
    have := cut_sq_le num den
    have : ((cutN num den ^ 2 : ℕ) : ℝ) ≤ (q144 : ℝ) := by exact_mod_cast this
    push_cast at this; linarith [hq144.1]
  have hk1sq : ((k1N num den : ℕ) : ℝ) ^ 2 ≤ 100 * V0 num den := by
    have : k1N num den ^ 2 ≤ q100 := Nat.sqrt_le' q100
    have : ((k1N num den ^ 2 : ℕ) : ℝ) ≤ (q100 : ℝ) := by exact_mod_cast this
    push_cast at this; linarith [hq100.1]
  have hVW : 0 ≤ 4 * VV num den := by rw [hW]; positivity
  have hA : (cutN num den : ℝ) * TT m ≤ 12 * √(4 * VV num den) := by
    have hx : 0 ≤ (cutN num den : ℝ) * TT m / 12 := by positivity
    have : (cutN num den : ℝ) * TT m / 12 ≤ √(4 * VV num den) := by
      rw [Real.le_sqrt hx hVW, hW]
      have : ((cutN num den : ℝ) * TT m / 12) ^ 2 = (cutN num den : ℝ) ^ 2 * TT m ^ 2 / 144 := by ring
      rw [this]
      have := mul_le_mul_of_nonneg_right hcsq (sq_nonneg (TT m))
      nlinarith
    linarith
  have hB : 11 * TT m ≤ √(4 * VV num den) := by
    rw [Real.le_sqrt (by positivity) hVW, hW]
    have : (11 * TT m) ^ 2 = 121 * TT m ^ 2 := by ring
    rw [this]; nlinarith [sq_nonneg (TT m)]
  have hk1c : k1N num den ≤ cutN num den := by
    unfold cutN; apply le_min
    · have : (k1N num den : ℝ) ≤ 255 := by nlinarith
      exact_mod_cast this
    · unfold k1N; apply Nat.sqrt_le_sqrt
      exact Nat.div_le_div_right (by omega)
  have hck : cutN num den ≤ k1N num den + 43 := by
    by_cases hV : V0 num den ≤ 451
    · have hq : q144 ≤ 64944 := by
        have : (q144 : ℝ) ≤ 64944 := by linarith [hq144.1]
        exact_mod_cast this
      have hqp : 100 * q144 < 144 * q100 + 144 := by
        have : (100 * q144 : ℝ) < 144 * q100 + 144 := by nlinarith [hq144.1, hq100.2]
        exact_mod_cast this
      exact cut_k1_core _ _ _ _ (cut_sq_le num den) (Nat.lt_succ_sqrt' q100) hqp hq
    · push_neg at hV
      have hq : 45100 ≤ q100 := by
        have : (45100 : ℝ) < q100 + 1 := by nlinarith [hq100.2]
        have : 45100 < q100 + 1 := by exact_mod_cast this
        omega
      have hk : 212 ≤ k1N num den := by
        unfold k1N; rw [Nat.le_sqrt']; omega
      have : cutN num den ≤ 255 := by unfold cutN; exact min_le_left _ _
      omega
  exact ⟨hA, by nlinarith, hk1c, hck, hk1sq⟩

theorem cnt_iii (num den : ℕ) (hden : 0 < den) (hP : Par (ladder num den) (4 * VV num den)) :
    (cutN num den < 255 → 144 * V0 num den < ((cutN num den : ℝ) + 1) ^ 2) ∧
    (cutN num den = 255 ∨ cutN num den < 255) ∧
    (∀ Vb : ℕ, num ≤ Vb * den → Vb ≤ 451 * 4 ^ jj num den → cutN num den < 255) ∧
    (∀ k < 256, inCut num den (jj num den) k = true ↔ k ≤ cutN num den) := by
  have hq144 := q_bounds num den hden 144
  simp only [Nat.cast_ofNat] at hq144
  set q144 := 144 * num / (4 ^ jj num den * den) with hq144d
  have hcut : cutN num den = min 255 (Nat.sqrt q144) := rfl
  have hb : 0 < 4 ^ jj num den * den := by positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    have hc : cutN num den = Nat.sqrt q144 := by
      rw [hcut] at h ⊢; omega
    have h1 : q144 < (Nat.sqrt q144 + 1) ^ 2 := Nat.lt_succ_sqrt' q144
    rw [← hc] at h1
    have h2 : ((q144 : ℕ) : ℝ) + 1 ≤ ((cutN num den : ℝ) + 1) ^ 2 := by
      have : q144 + 1 ≤ (cutN num den + 1) ^ 2 := h1
      exact_mod_cast this
    linarith [hq144.2]
  · have : cutN num den ≤ 255 := by rw [hcut]; exact min_le_left _ _
    omega
  · intro Vb hVb hVb2
    have h1 : 144 * num ≤ 64944 * (4 ^ jj num den * den) := by
      have : num ≤ 451 * 4 ^ jj num den * den := le_trans hVb (Nat.mul_le_mul_right den hVb2)
      nlinarith
    have h2 : q144 ≤ 64944 := Nat.div_le_of_le_mul (by linarith)
    have h3 : Nat.sqrt q144 < 255 := by rw [Nat.sqrt_lt']; omega
    rw [hcut]; omega
  · intro k hk
    unfold inCut
    rw [decide_eq_true_iff, hcut, le_min_iff, Nat.le_sqrt', hq144d, Nat.le_div_iff_mul_le hb]
    constructor
    · intro h; exact ⟨by omega, by rw [← mul_assoc]; exact h⟩
    · intro h; rw [mul_assoc]; exact h.2

theorem cnt_iv (num den : ℕ) (hden : 0 < den) (hP : Par (ladder num den) (4 * VV num den)) :
    bound num den = 2 ^ jj num den * (cutN num den : ℤ) + half (ladder num den) ∧
    3 * 2 ^ jj num den ≤ half (ladder num den) ∧
    2 * half (ladder num den) = (mu (ladder num den) 0 (ladder num den).length : ℤ) ∧
    2 * (half (ladder num den) : ℝ) ≤ 10.2 * 2 ^ jj num den := by
  set m := ladder num den with hm
  have h2h := two_half m hP.even
  have h2hR : 2 * (half m : ℝ) = (mu m 0 m.length : ℝ) := by exact_mod_cast h2h
  have hT : TT m = 2 * 2 ^ jj num den := by unfold TT jj; rw [← hm, pow_succ]; ring
  refine ⟨rfl, ?_, h2h, ?_⟩
  · have h1 := hP.muLo
    rw [hT, ← h2hR] at h1
    have : (3 * 2 ^ jj num den : ℝ) ≤ (half m : ℝ) := by linarith
    exact_mod_cast this
  · have h1 := hP.muHi
    rw [hT, ← h2hR] at h1
    linarith

theorem cnt_facts (num den : ℕ) (hden : 0 < den) (hP : Par (ladder num den) (4 * VV num den)) :
    (124 ≤ V0 num den ∧ V0 num den ≤ 496 ∧ V0 num den - 1 ≤ vv num den ∧ vv num den ≤ V0 num den ∧
      496 ≤ VV num den ∧ 0 < UU num den ∧ 4 * VV num den = TT (ladder num den) ^ 2 * V0 num den ∧
      UU num den = TT (ladder num den) ^ 2 * vv num den ∧ 0 < num) ∧
    ((cutN num den : ℝ) * TT (ladder num den) ≤ 12 * √(4 * VV num den) ∧
      ((cutN num den : ℝ) + 11) * TT (ladder num den) ≤ 13 * √(4 * VV num den) ∧
      k1N num den ≤ cutN num den ∧ cutN num den ≤ k1N num den + 43 ∧
      ((k1N num den : ℕ) : ℝ) ^ 2 ≤ 100 * V0 num den) ∧
    ((cutN num den < 255 → 144 * V0 num den < ((cutN num den : ℝ) + 1) ^ 2) ∧
      (cutN num den = 255 ∨ cutN num den < 255) ∧
      (∀ Vb : ℕ, num ≤ Vb * den → Vb ≤ 451 * 4 ^ jj num den → cutN num den < 255) ∧
      (∀ k < 256, inCut num den (jj num den) k = true ↔ k ≤ cutN num den)) ∧
    (bound num den = 2 ^ jj num den * (cutN num den : ℤ) + half (ladder num den) ∧
      3 * 2 ^ jj num den ≤ half (ladder num den) ∧
      2 * half (ladder num den) = (mu (ladder num den) 0 (ladder num den).length : ℤ) ∧
      2 * (half (ladder num den) : ℝ) ≤ 10.2 * 2 ^ jj num den) :=
  ⟨cnt_i num den hden hP, cnt_ii num den hden hP, cnt_iii num den hden hP, cnt_iv num den hden hP⟩

end Rime.Lemmas.Sampler.S.Asm
