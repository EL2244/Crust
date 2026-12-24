import MoulinTracked.Proof.Lines18.KernMom

open Finset
open scoped Classical

namespace MoulinTracked.Proof.Lines18.Kern

open Moulin.Proof.Renyi MoulinTracked.Proof.Signs MoulinTracked.Proof.Signs.Names MoulinTracked.Proof.Lines18.High

structure TypOK (T : Typ) (t n5 : ℕ) : Prop where
  perm : (List.ofFn fun x : Fin 93 => Zero.wt t x).Perm (pat T T.n1 T.n2 T.n3 T.n4 ++ List.replicate n5 0)
  perm' : (List.ofFn fun x : Fin 93 => Zero.wt t x).Perm (List.replicate T.n1 T.w1 ++ (List.replicate T.n2 T.w2 ++
    (List.replicate T.n3 T.w3 ++ (List.replicate T.n4 T.w4 ++ List.replicate n5 0))))
  nodup : [T.w1, T.w2, T.w3, T.w4, 0].Nodup
  num : T.N + n5 = 93 ∧ T.n1 + T.n2 + T.n3 + T.n4 = T.N ∧ agr T 2 T.n1 T.n2 T.n3 T.n4 = 6618
  sum : agr T 1 T.n1 T.n2 T.n3 T.n4 ≤ 778 ∧ agr T 1 T.n1 T.n2 T.n3 T.n4 % 2 = 0

structure SettOK (S : Sett) (T : Typ) (w x κ : ℝ) : Prop where
  pos : 0 < S.ad ∧ 0 < S.kd
  A : w * x ^ 4 = S.an / S.ad
  ka : κ = S.kn / S.kd
  eu : Real.exp (κ * (agr T 4 T.n1 T.n2 T.n3 T.n4 / 6618 ^ 2)) * 2 ^ 64 ≤ S.eu
  lo : S.lo ≤ w * x ^ 4 * 2 ^ 64
  poly : (S.pd = 0 ∧ x = 1 ∧ (w * (1 + 1300 / 2 ^ 40) - 1) * 2 ^ 64 ≤ S.low) ∨ (0 < S.pd ∧
    w * ((x - x ^ 4) * (165 / 166)) / 11391608 * S.pd = S.c1 ∧
    w * ((x ^ 2 - x ^ 4) * (165 / 166) ^ 2) / (2 * 11391608 ^ 2) * S.pd = S.c2 ∧
    w * ((x ^ 3 - x ^ 4) * (165 / 166) ^ 3) / (6 * 11391608 ^ 3) * S.pd = S.c3 ∧ w * x ^ 4 * (1 + 1300 / 2 ^ 40) * 2 ^ 64 ≤ S.low)

lemma agr_eq (T : Typ) (j k1 k2 k3 k4 : ℕ) :
    agr T j k1 k2 k3 k4 = k1 * T.w1 ^ j + k2 * T.w2 ^ j + (k3 * T.w3 ^ j + k4 * T.w4 ^ j) := rfl

lemma ps_pat (T : Typ) {j : ℕ} (hj : j ≠ 0) (k1 k2 k3 k4 k : ℕ) {l : List ℕ} (h : l.Perm (pat T k1 k2 k3 k4 ++ List.replicate k 0)) :
    ps j l = agr T j k1 k2 k3 k4 := by
  rw [ps, (h.map _).sum_eq, agr_eq]
  simp [pat, hj]
  ring

lemma pat_sum (T : Typ) (k1 k2 k3 k4 : ℕ) : (pat T k1 k2 k3 k4).sum = agr T 1 k1 k2 k3 k4 ∧
    (pat T k1 k2 k3 k4).length = k1 + k2 + k3 + k4 := by
  simp [pat, agr_eq]
  constructor <;> ring

variable {T : Typ} {n5 : ℕ} {a : Fin H}

def kc (a : Fin H) (ζ : Fin 93 → Bool) (v : ℕ) : ℕ := (side (wl a) ζ true).count v

lemma TypOK.split (h : TypOK T (lineType a) n5) (ζ : Fin 93 → Bool) :
    (kc a ζ T.w1 ≤ T.n1 ∧ kc a ζ T.w2 ≤ T.n2 ∧ kc a ζ T.w3 ≤ T.n3 ∧ kc a ζ T.w4 ≤ T.n4 ∧ kc a ζ 0 ≤ n5) ∧
    (side (wl a) ζ true).Perm (pat T (kc a ζ T.w1) (kc a ζ T.w2) (kc a ζ T.w3) (kc a ζ T.w4) ++ List.replicate (kc a ζ 0) 0) ∧
    (side (wl a) ζ false).Perm (pat T (T.n1 - kc a ζ T.w1) (T.n2 - kc a ζ T.w2) (T.n3 - kc a ζ T.w3) (T.n4 - kc a ζ T.w4) ++
      List.replicate (n5 - kc a ζ 0) 0) ∧ (side (wl a) ζ false).count T.w1 + kc a ζ T.w1 = T.n1 := by
  have p := (side_perm (wl a) ζ).trans h.perm
  have hm : ∀ v ∈ side (wl a) ζ true ++ side (wl a) ζ false, v ∈ [T.w1, T.w2, T.w3, T.w4, 0] := fun v hv => by
    have := p.mem_iff.1 hv
    simp only [pat, List.mem_append, List.mem_replicate] at this
    simp only [List.mem_cons]
    tauto
  have c := fun v => p.count_eq v
  have hd := h.nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hd
  obtain ⟨⟨a1, a2, a3, a4⟩, ⟨b1, b2, b3⟩, ⟨c1, c2⟩, d1, -⟩ := hd
  have e1 := c T.w1; have e2 := c T.w2; have e3 := c T.w3; have e4 := c T.w4; have e5 := c 0
  simp only [pat, List.count_append, List.count_replicate, beq_iff_eq, if_true, a1, a2, a3, a4, b1, b2, b3, c1, c2, d1,
    Ne.symm a1, Ne.symm a2, Ne.symm a3, Ne.symm a4, Ne.symm b1, Ne.symm b2, Ne.symm b3, Ne.symm c1, Ne.symm c2, Ne.symm d1,
    if_false, add_zero, zero_add] at e1 e2 e3 e4 e5
  have p2 := perm_pat T h.nodup fun v hv => hm v (List.mem_append_right _ hv)
  unfold kc
  refine ⟨by omega, perm_pat T h.nodup fun v hv => hm v (List.mem_append_left _ hv), ?_, by omega⟩
  rwa [← e1, ← e2, ← e3, ← e4, ← e5, Nat.add_sub_cancel_left, Nat.add_sub_cancel_left, Nat.add_sub_cancel_left,
    Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]

lemma k0_lt (ζ : Fin 4 → Bool) : k0 ζ < 5 := Nat.lt_succ_of_le ((card_filter_le _ _).trans (by simp))

variable {tb : List (List ℕ)} {cn : ℕ}

lemma khi_ge (h : TypOK T (lineType a) n5) (ht : TabOK tb al be) (hc : (√(1 - (165 / 166) ^ 2))⁻¹ * (2 : ℝ) ^ 64 ≤ cn)
    (ζl : Fin 4 → Bool) (ζ : Fin 93 → Bool) : mean (fun ω ω' => Kc (165 / 166) (zl a ω) (zl a ω')) (Fin.append ζl ζ) * 2 ^ 64 ≤
      khi tb cn T (kc a ζ T.w1) (kc a ζ T.w2) (kc a ζ T.w3) (kc a ζ T.w4) (k0 ζl) := by
  obtain ⟨⟨b1, b2, b3, b4, b5⟩, p1, p2, -⟩ := h.split ζ
  obtain ⟨n1, n2, -⟩ := h.num
  rw [mean_Kc a ζl ζ p1 p2, Nat.add_sub_cancel' b5]
  generalize kc a ζ T.w1 = k1 at *; generalize kc a ζ T.w2 = k2 at *; generalize kc a ζ T.w3 = k3 at *
  generalize kc a ζ T.w4 = k4 at *
  have s := pat_sum T k1 k2 k3 k4
  have s' := pat_sum T (T.n1 - k1) (T.n2 - k2) (T.n3 - k3) (T.n4 - k4)
  have st : agr T 1 k1 k2 k3 k4 + agr T 1 (T.n1 - k1) (T.n2 - k2) (T.n3 - k3) (T.n4 - k4) = agr T 1 T.n1 T.n2 T.n3 T.n4 := by
    simp only [agr_eq]; zify [b1, b2, b3, b4]; ring
  have hs := h.sum
  have d1 := dig_ge ht T k1 k2 k3 k4 rfl rfl (by omega) (by omega) (by omega) (k0_lt ζl)
  have d2 := dig_ge ht T (T.n1 - k1) (T.n2 - k2) (T.n3 - k3) (T.n4 - k4) rfl (l' := pat T k1 k2 k3 k4)
    (by rw [Nat.sub_sub_self b1, Nat.sub_sub_self b2, Nat.sub_sub_self b3, Nat.sub_sub_self b4]) (by omega) (by omega)
    (by omega) (show 4 - k0 ζl < 5 by omega)
  have e : khi tb cn T k1 k2 k3 k4 (k0 ζl) = (cn * (dig (prod tb T k1 k2 k3 k4) (k0 ζl) +
      dig (prod tb T (T.n1 - k1) (T.n2 - k2) (T.n3 - k3) (T.n4 - k4)) (4 - k0 ζl))) >>> (42 + T.N) + 1 := rfl
  rw [e]
  refine le_of_mul_le_mul_right (a := (2 : ℝ) ^ (42 + T.N)) (le_trans ?_ (shr_ge _ _)) (by positivity)
  rw [Nat.cast_mul, Nat.cast_add]
  have e2 : (2 : ℝ) ^ n5 * 2 ^ T.N = 2 ^ 93 := by rw [← pow_add, add_comm, n1]
  have c0 : (0 : ℝ) ≤ (√(1 - (165 / 166) ^ 2))⁻¹ * 2 ^ 64 := by positivity
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left (add_le_add d1 d2) c0).trans
    (mul_le_mul_of_nonneg_right hc (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))))
  rw [pow_add, show (2 : ℝ) ^ 101 = 2 ^ 93 * 2 ^ 8 by norm_num, ← e2]
  field_simp
  ring

lemma mean_lin (c1 c2 c3 : ℝ) (f1 f2 f3 : LCoin 97 → LCoin 97 → ℝ) (ζ : Fin 97 → Bool) :
    mean (fun ω ω' => c1 * f1 ω ω' + c2 * f2 ω ω' + c3 * f3 ω ω') ζ = c1 * mean f1 ζ + c2 * mean f2 ζ + c3 * mean f3 ζ := by
  simp only [mean, sum_add_distrib, ← mul_sum]
  ring

lemma lc_low (a : Fin H) : lc lines rho a ∅ 1 = 0 ∧ lc lines rho a ∅ 2 = 0 ∧ lc lines rho a ∅ 3 = 0 := by
  have h := (Zero.line_le (K := 3) (by norm_num)).le a
  have h1 := h 1 le_rfl (by norm_num)
  have h2 := h 2 (by norm_num) (by norm_num)
  have h3 := h 3 (by norm_num) le_rfl
  simp only [dm, Tab.c_d.2.1, Tab.c_d.2.2.1, Tab.c_d.2.2.2.1, Rat.cast_zero, Real.sqrt_zero, abs_nonpos_iff] at h1 h2 h3
  exact ⟨h1, h2, h3⟩

lemma Delta_hat (w x : ℝ) (a : Fin H) (ζ : Fin 97 → Bool) : 1 + w * DeltaW (nHat x) a ζ =
    1 + mean (fun ω ω' => w * ((x - x ^ 4) * (165 / 166)) * (h 1 (zl a ω) * h 1 (zl a ω')) +
      w * ((x ^ 2 - x ^ 4) * (165 / 166) ^ 2) * (h 2 (zl a ω) * h 2 (zl a ω')) +
      w * ((x ^ 3 - x ^ 4) * (165 / 166) ^ 3) * (h 3 (zl a ω) * h 3 (zl a ω'))) ζ +
    w * x ^ 4 * (mean (fun ω ω' => Kc (165 / 166) (zl a ω) (zl a ω')) ζ - nT (165 / 166) a ∅) := by
  have e : ∀ k, ∑ T, lc lines rho a T k ^ 2 * chiT ζ T = (165 / 166) ^ k * mean (fun ω ω' => h k (zl a ω) * h k (zl a ω')) ζ :=
    fun k => by simp only [lc_sq, rho_sq, mul_assoc, ← mul_sum, coef_sum]
  have e0 : ∑ T, lc lines rho a T 0 ^ 2 * chiT ζ T = 1 := by simp [lc_zero, chiT]
  have z0 : lc lines rho a ∅ 0 = 1 := by simp [lc_zero]
  have e1 : ∑ T, nT (165 / 166) a T * chiT ζ T = _ := coef_sum (fun ω ω' => Kc (165 / 166) (zl a ω) (zl a ω')) ζ
  obtain ⟨z1, z2, z3⟩ := lc_low a
  rw [DeltaW_eq, mean_lin]
  simp only [nHat, sum_range_succ, sum_range_zero, add_mul, sum_add_distrib, mul_assoc, ← mul_sum, e0, e1, e 1, e 2, e 3,
    z0, z1, z2, z3, zero_mul, sum_const_zero]
  ring

lemma wl_eq (a : Fin H) (x : Fin 93) : (weight (lineType a) (4 + x.val) : ℝ) = wl a x := by
  have : (if 4 + x.val < 4 then (1 : ℤ) else weight (lineType a) (4 + x.val)) = _ := (Zero.typ a).w x
  rw [if_neg (by omega)] at this
  rw [this]; rfl

lemma corr_eq (a : Fin H) (ζl : Fin 4 → Bool) (ζ : Fin 93 → Bool) : corr a (Fin.append ζl ζ) =
    (ps 2 (side (wl a) ζ true) - ps 2 (side (wl a) ζ false)) / 6618 ∧
    uu a = (ps 4 (side (wl a) ζ true) + ps 4 (side (wl a) ζ false)) / 6618 ^ 2 := by
  simp only [ps, side_map, ← sum_sub_distrib, ← sum_add_distrib]
  constructor
  · refine congrArg (· / (6618 : ℝ)) ((Fin.sum_univ_add (a := 4) (b := 93) _).trans ?_)
    simp only [Fin.append_right, Fin.val_castAdd, Fin.is_lt, if_true, Fin.val_natAdd, add_lt_iff_neg_left, not_lt_zero,
      if_false, sum_const_zero, zero_add, wl_eq, sgn]
    exact sum_congr rfl fun x _ => by cases ζ x <;> simp
  · refine congrArg (· / (6618 : ℝ) ^ 2) ((Fin.sum_univ_add (a := 4) (b := 93) _).trans ?_)
    simp only [Fin.val_castAdd, Fin.is_lt, if_true, Fin.val_natAdd, add_lt_iff_neg_left, not_lt_zero,
      if_false, sum_const_zero, zero_add, wl_eq]
    exact sum_congr rfl fun x _ => by cases ζ x <;> simp

lemma mean_nonneg (a : Fin H) (ζ : Fin 97 → Bool) : 0 ≤ mean (fun ω ω' => Kc (165 / 166) (zl a ω) (zl a ω')) ζ :=
  div_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => by unfold Kc; positivity) (by positivity)

noncomputable def summand (w x κ : ℝ) (f : ℕ) (a : Fin H) (ζ : Fin 97 → Bool) : ℝ :=
  |1 + w * DeltaW (nHat x) a ζ| ^ f * Real.exp (-(f * κ * (corr a ζ ^ 2 - uu a)))

theorem summand_le (h : TypOK T (lineType a) n5) (ht : TabOK tb al be) (hc : (√(1 - (165 / 166) ^ 2))⁻¹ * (2 : ℝ) ^ 64 ≤ cn)
    {S : Sett} {w x κ : ℝ} (hS : SettOK S T w x κ) (ζl : Fin 4 → Bool) (ζ : Fin 93 → Bool) {k1 k2 k3 k4 : ℕ}
    (q1 : k1 = kc a ζ T.w1) (q2 : k2 = kc a ζ T.w2) (q3 : k3 = kc a ζ T.w3) (q4 : k4 = kc a ζ T.w4) :
    summand w x κ S.f a (Fin.append ζl ζ) * (2 ^ 64) ^ S.f ≤ one S (tilt S (dist (2 * agr T 2 k1 k2 k3 k4) 6618))
      (khi tb cn T k1 k2 k3 k4 (k0 ζl)) (pf T S (agr T 2 k1 k2 k3 k4) (agr T 4 k1 k2 k3 k4) (agr T 6 k1 k2 k3 k4) (k0 ζl)) := by
  have hK := khi_ge h ht hc ζl ζ
  obtain ⟨⟨b1, b2, b3, b4, -⟩, p1, p2, -⟩ := h.split ζ
  rw [← q1, ← q2, ← q3, ← q4] at hK p1 p2
  rw [← q1] at b1; rw [← q2] at b2; rw [← q3] at b3; rw [← q4] at b4
  have s1 := fun j (hj : j ≠ 0) => ps_pat T hj _ _ _ _ _ p1
  have s2 : ∀ j ≠ 0, ps j (side (wl a) ζ false) = agr T j T.n1 T.n2 T.n3 T.n4 - agr T j k1 k2 k3 k4 := fun j hj => by
    rw [ps_pat T hj _ _ _ _ _ p2]; simp only [agr_eq]; push_cast [b1, b2, b3, b4]; ring
  have w2 : (agr T 2 T.n1 T.n2 T.n3 T.n4 : ℝ) = 6618 := by exact_mod_cast h.num.2.2
  obtain ⟨hco, huu⟩ := corr_eq a ζl ζ
  rw [s1 2 two_ne_zero, s2 2 two_ne_zero, w2] at hco
  rw [s1 4 four_ne_zero, s2 4 four_ne_zero, add_sub_cancel] at huu
  have hE := tilt_ge (ρ := corr a (Fin.append ζl ζ)) (r := dist (2 * agr T 2 k1 k2 k3 k4) 6618) hS.pos.2 hS.ka (huu ▸ hS.eu) (by
    have : dist (2 * agr T 2 k1 k2 k3 k4) 6618 = 2 * agr T 2 k1 k2 k3 k4 - 6618 + (6618 - 2 * agr T 2 k1 k2 k3 k4) := rfl
    rw [hco, this]
    rcases le_total (2 * agr T 2 k1 k2 k3 k4) 6618 with g | g
    · rw [Nat.sub_eq_zero_of_le g, zero_add, Nat.cast_sub g]; push_cast; ring
    · rw [Nat.sub_eq_zero_of_le g, add_zero, Nat.cast_sub g]; push_cast; ring)
  have hP := mean_poly (w * ((x - x ^ 4) * (165 / 166))) (w * ((x ^ 2 - x ^ 4) * (165 / 166) ^ 2))
    (w * ((x ^ 3 - x ^ 4) * (165 / 166) ^ 3)) a ζl ζ (by rw [s1 2 two_ne_zero, s2 2 two_ne_zero, w2]; ring) rfl rfl rfl rfl
  rw [s1 2 two_ne_zero, s2 2 two_ne_zero, s1 4 four_ne_zero, s2 4 four_ne_zero, s1 6 (by norm_num), s2 6 (by norm_num), w2] at hP
  have hX := Delta_hat w x a (Fin.append ζl ζ)
  obtain ⟨n1, n2⟩ := nT_empty a
  have K0 := mean_nonneg a (Fin.append ζl ζ)
  generalize mean (fun ω ω' => Kc (165 / 166) (zl a ω) (zl a ω')) (Fin.append ζl ζ) = K at hK hX K0
  generalize nT (165 / 166) a ∅ = n at hX n1 n2
  generalize mean (fun ω ω' => w * ((x - x ^ 4) * (165 / 166)) * (Moulin.Proof.Renyi.h 1 (zl a ω) * Moulin.Proof.Renyi.h 1 (zl a ω')) +
      w * ((x ^ 2 - x ^ 4) * (165 / 166) ^ 2) * (Moulin.Proof.Renyi.h 2 (zl a ω) * Moulin.Proof.Renyi.h 2 (zl a ω')) +
      w * ((x ^ 3 - x ^ 4) * (165 / 166) ^ 3) * (Moulin.Proof.Renyi.h 3 (zl a ω) * Moulin.Proof.Renyi.h 3 (zl a ω'))) (Fin.append ζl ζ) = P at hP hX
  have A0 : 0 ≤ w * x ^ 4 := by rw [hS.A]; exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have g1 := mul_le_mul_of_nonneg_left n2 A0
  have g2 := mul_nonneg A0 K0
  rw [summand, show -(S.f * κ * (corr a (Fin.append ζl ζ) ^ 2 - uu a)) = S.f * -(κ * (corr a (Fin.append ζl ζ) ^ 2 - uu a)) by
    ring, Real.exp_nat_mul]
  generalize 1 + w * DeltaW (nHat x) a (Fin.append ζl ζ) = X at hX ⊢
  rcases hS.poly with ⟨d0, rfl, hl⟩ | ⟨d0, c1, c2, c3, hl⟩
  · have e : ∀ a2 a4 a6 k, ((pf T S a2 a4 a6 k : ℕ) : ℝ) = 2 ^ 64 := fun a2 a4 a6 k => by
      have : pf T S a2 a4 a6 k = cond (Nat.beq S.pd 0) (2 ^ 64) _ := rfl
      rw [this, d0, show Nat.beq 0 0 = true from rfl, cond_true, Nat.cast_pow, Nat.cast_ofNat]
    have hX' : X = 1 + 0 + w * 1 ^ 4 * (K - n) := hX.trans (by rw [hP]; ring)
    refine one_ge (P := 0) hS.pos.1 hS.A hX' hK n1 hS.lo (by rw [e]; norm_num) (Or.inl ?_) (Real.exp_pos _).le hE
    rw [hX']
    linarith
  · obtain ⟨f1, f2⟩ := pf_spec T (agr T 2 k1 k2 k3 k4) (agr T 4 k1 k2 k3 k4) (agr T 6 k1 k2 k3 k4) (k0 ζl) d0
      (Q := 1 + P) (by
        rw [hP]
        simp only [qc, uc, pc, r22, r31, r33]
        push_cast
        rw [← c1, ← c2, ← c3]
        generalize w * ((x - x ^ 4) * (165 / 166)) = u1
        generalize w * ((x ^ 2 - x ^ 4) * (165 / 166) ^ 2) = u2
        generalize w * ((x ^ 3 - x ^ 4) * (165 / 166) ^ 3) = u3
        ring)
    refine one_ge hS.pos.1 hS.A hX hK n1 hS.lo f1 (f2.imp (fun q => ?_) fun q => ?_) (Real.exp_pos _).le hE <;> rw [hX] <;>
      linarith

end MoulinTracked.Proof.Lines18.Kern
