import LowerBounds.Timelock.Proof.Kem.Injection
/-! The sum over views is at most the mean number of foreign keys. -/

namespace LowerBounds.Timelock.Count
open Finset
open scoped Classical

theorem room {a b kap len : ℕ} (h1 : a ≤ 2 ^ kap) (h2 : 2 ^ len ≤ b) (h : 2 * kap + 1 ≤ len) : 2 * a ^ 2 ≤ b := by
  refine le_trans ?_ h2
  calc 2 * a ^ 2 ≤ 2 * (2 ^ kap) ^ 2 := by gcongr
    _ ≤ 2 ^ len := by rw [← pow_mul, ← pow_succ']; exact Nat.pow_le_pow_right (by norm_num) (by omega)

theorem bits2 (b lam u r : ℕ) {kap len : ℕ} (hu : u ^ 2 ≤ 2 ^ lam)
    (hr : 2 * (b + lam) + 2 * r + 2 * (kap * r) + lam * r ≤ 2 * (len * r)) :
    2 ^ b * u ^ r * (2 * 2 ^ kap) ^ r * 2 ^ lam ≤ (2 ^ len) ^ r := by
  have h1 : (u ^ r) ^ 2 ≤ 2 ^ (lam * r) := by
    rw [← pow_mul, mul_comm r 2, pow_mul]
    calc (u ^ 2) ^ r ≤ (2 ^ lam) ^ r := Nat.pow_le_pow_left hu r
      _ = 2 ^ (lam * r) := by rw [← pow_mul]
  have e1 : (2 * 2 ^ kap) ^ r = 2 ^ (r + kap * r) := by rw [mul_pow, ← pow_mul, ← pow_add]
  have e2 : (2 ^ len) ^ r = 2 ^ (len * r) := by rw [← pow_mul]
  rw [e1, e2]
  have hsq : (2 ^ b * u ^ r * 2 ^ (r + kap * r) * 2 ^ lam) ^ 2 ≤ (2 ^ (len * r)) ^ 2 := by
    calc (2 ^ b * u ^ r * 2 ^ (r + kap * r) * 2 ^ lam) ^ 2
        = 2 ^ (2 * b + 2 * r + 2 * (kap * r) + 2 * lam) * (u ^ r) ^ 2 := by ring
      _ ≤ 2 ^ (2 * b + 2 * r + 2 * (kap * r) + 2 * lam) * 2 ^ (lam * r) := Nat.mul_le_mul_left _ h1
      _ = 2 ^ (2 * b + 2 * r + 2 * (kap * r) + 2 * lam + lam * r) := by rw [← pow_add]
      _ ≤ 2 ^ (2 * (len * r)) := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ = (2 ^ (len * r)) ^ 2 := by rw [← pow_mul]; ring_nf
  exact (Nat.pow_le_pow_iff_left (by norm_num)).1 hsq

variable {K Pb Ω : Type*} [Fintype K] [DecidableEq K] [Fintype Pb] [DecidableEq Pb] [Nonempty Pb] [Fintype Ω]

noncomputable def PrI (w : Ω → ℝ) (E : (K → Pb) → Ω → Prop) : ℝ :=
  (∑ ω, w ω * ∑ Γ ∈ Inj K Pb, (if E Γ ω then (1 : ℝ) else 0)) / (Inj K Pb).card

theorem count_records {Adv : Type*} [Fintype Adv] (A : Ω → Adv → Tree K Pb (List Pb)) (P : Ω → (K → Pb) → Adv)
    (w : Ω → ℝ) (hw0 : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1)
    (b lam u r : ℕ) {kap : ℕ} (hAdv : Fintype.card Adv ≤ 2 ^ b) (hK : Fintype.card K ≤ 2 ^ kap)
    {len : ℕ} (hPb : 2 ^ len ≤ Fintype.card Pb) (hlen : 2 * kap + 1 ≤ len) (hu2 : u ^ 2 ≤ 2 ^ lam) (hr0 : 1 ≤ r)
    (hr : 2 * (b + lam) + 2 * r + 2 * (kap * r) + lam * r ≤ 2 * (len * r)) (hu : ∀ ω p Γ, (Tree.run Γ (A ω p)).length ≤ u)
    (auth : ℕ → (K → Pb) → Ω → Finset Pb → Prop) (hmono : ∀ v Γ ω s t, s ⊆ t → auth v Γ ω s → auth v Γ ω t)
    (Rec : ℕ → (K → Pb) → Ω → Finset K) (hrec : ∀ Γ ω v v', v ≤ v' → Rec v Γ ω ⊆ Rec v' Γ ω)
    (hrec0 : ∀ Γ ω, Rec 0 Γ ω = (Tree.calls Γ (A ω (P ω Γ))).toFinset)
    (L : ℕ → (K → Pb) → Ω → Finset Pb) (hL : ∀ v Γ ω, L v Γ ω ⊆ (Tree.run Γ (A ω (P ω Γ))).toFinset) (R : ℕ)
    (a adv : ℕ → ℝ)
    (hA : ∀ v ∈ Finset.Icc 1 R, a v ≤ PrI w (fun Γ ω => auth v Γ ω ((Rec v Γ ω).image Γ ∩ L v Γ ω)))
    (hB : ∀ v ∈ Finset.Icc 1 R, PrI w (fun Γ ω => auth v Γ ω ((Rec (v - 1) Γ ω).image Γ ∩ L v Γ ω)) ≤ adv v) :
    ∑ v ∈ Finset.Icc 1 R, (a v - adv v) ≤ (r - 1) + u * ((2 : ℝ) ^ lam)⁻¹ := by
  have hKN : 2 * Fintype.card K ^ 2 ≤ Fintype.card Pb := room hK hPb hlen
  have hIpos : 0 < (Inj K Pb).card := by
    have h2 := half (Fintype.card Pb) (Fintype.card K) Fintype.card_pos hKN
    rw [← card_Inj] at h2
    have : 0 < Fintype.card Pb ^ Fintype.card K := pow_pos Fintype.card_pos _
    omega
  have hI : (0 : ℝ) < (Inj K Pb).card := by exact_mod_cast hIpos
  set F : (K → Pb) → Ω → ℕ := fun Γ ω => (foreign (A ω (P ω Γ)) Γ).card with hFdef
  set Av : ℕ → (K → Pb) → Ω → Prop := fun v Γ ω => auth v Γ ω ((Rec v Γ ω).image Γ ∩ L v Γ ω) with hAv
  set Bv : ℕ → (K → Pb) → Ω → Prop := fun v Γ ω => auth v Γ ω ((Rec (v - 1) Γ ω).image Γ ∩ L v Γ ω) with hBv
  have hpt : ∀ Γ ω, ∑ v ∈ Finset.Icc 1 R, ((if Av v Γ ω then (1 : ℝ) else 0) - (if Bv v Γ ω then (1 : ℝ) else 0)) ≤
      (r - 1) + u * (if r ≤ F Γ ω then (1 : ℝ) else 0) := by
    intro Γ ω
    have hx := xs_le_foreign (A ω (P ω Γ)) (fun v => auth v Γ ω) (fun v => hmono v Γ ω)
      (fun v Γ' => Rec v Γ' ω) (fun v Γ' => L v Γ' ω) R Γ (fun v v' h => hrec Γ ω v v' h) (hrec0 Γ ω)
      (fun v => hL v Γ ω)
    have hFu : F Γ ω ≤ u := (card_le_card (filter_subset _ _)).trans ((List.toFinset_card_le _).trans (hu ω _ Γ))
    have h1 : ∑ v ∈ Finset.Icc 1 R, ((if Av v Γ ω then (1 : ℝ) else 0) - (if Bv v Γ ω then (1 : ℝ) else 0)) ≤
        ∑ v ∈ Finset.Icc 1 R, (if Xv (fun v => auth v Γ ω) (fun v Γ' => Rec v Γ' ω) (fun v Γ' => L v Γ' ω) Γ v
          then (1 : ℝ) else 0) := by
      refine sum_le_sum fun v _ => ?_
      simp only [Xv, hAv, hBv]
      split_ifs <;> simp_all
    rw [sum_boole] at h1
    have h2 : (((Finset.Icc 1 R).filter fun v => Xv (fun v => auth v Γ ω) (fun v Γ' => Rec v Γ' ω)
        (fun v Γ' => L v Γ' ω) Γ v).card : ℝ) ≤ F Γ ω := by exact_mod_cast hx
    have h3 : (F Γ ω : ℝ) ≤ (r - 1) + u * (if r ≤ F Γ ω then (1 : ℝ) else 0) := by
      split_ifs with h
      · have : (F Γ ω : ℝ) ≤ u := by exact_mod_cast hFu
        have : (1 : ℝ) ≤ r := by exact_mod_cast hr0
        linarith
      · push Not at h
        have : (F Γ ω : ℝ) + 1 ≤ r := by exact_mod_cast h
        linarith
    exact h1.trans (h2.trans h3)
  have htail : ∀ ω, ∑ Γ ∈ Inj K Pb, (if r ≤ F Γ ω then (1 : ℝ) else 0) ≤ ((2 : ℝ) ^ lam)⁻¹ * (Inj K Pb).card := by
    intro ω
    have hs := sparse_inj (A ω) u r hr0 hKN (hu ω) (P ω)
    have hb := bits2 b lam u r hu2 hr
    replace hs : ((Inj K Pb).filter fun Γ => r ≤ F Γ ω).card * (2 ^ len) ^ r ≤
        2 ^ b * u ^ r * (2 * 2 ^ kap) ^ r * (Inj K Pb).card :=
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hPb r)).trans (hs.trans (by gcongr))
    have hpos : 0 < (2 ^ len) ^ r := by positivity
    have h4 : ((Inj K Pb).filter fun Γ => r ≤ F Γ ω).card * 2 ^ lam ≤ (Inj K Pb).card := by
      apply Nat.le_of_mul_le_mul_right _ hpos
      calc ((Inj K Pb).filter fun Γ => r ≤ F Γ ω).card * 2 ^ lam * (2 ^ len) ^ r
          = ((Inj K Pb).filter fun Γ => r ≤ F Γ ω).card * (2 ^ len) ^ r * 2 ^ lam := by ring
        _ ≤ 2 ^ b * u ^ r * (2 * 2 ^ kap) ^ r * (Inj K Pb).card * 2 ^ lam := Nat.mul_le_mul_right _ hs
        _ = 2 ^ b * u ^ r * (2 * 2 ^ kap) ^ r * 2 ^ lam * (Inj K Pb).card := by ring
        _ ≤ (2 ^ len) ^ r * (Inj K Pb).card := Nat.mul_le_mul_right _ hb
        _ = _ := by ring
    rw [sum_boole, inv_mul_eq_div, le_div_iff₀ (by positivity)]
    exact_mod_cast h4
  have hsum : ∑ v ∈ Finset.Icc 1 R, (PrI w (Av v) - PrI w (Bv v)) ≤ (r - 1) + u * ((2 : ℝ) ^ lam)⁻¹ := by
    unfold PrI
    simp only [← sub_div, ← sum_sub_distrib, ← mul_sub]
    rw [← sum_div, div_le_iff₀ hI, sum_comm]
    calc ∑ ω, ∑ v ∈ Finset.Icc 1 R, w ω * ∑ Γ ∈ Inj K Pb,
          ((if Av v Γ ω then (1 : ℝ) else 0) - (if Bv v Γ ω then (1 : ℝ) else 0))
        ≤ ∑ ω, w ω * (((r - 1) + u * ((2 : ℝ) ^ lam)⁻¹) * (Inj K Pb).card) := by
          refine sum_le_sum fun ω _ => ?_
          rw [← mul_sum, sum_comm]
          apply mul_le_mul_of_nonneg_left _ (hw0 ω)
          have h5 := sum_le_sum fun Γ (_ : Γ ∈ Inj K Pb) => hpt Γ ω
          rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum] at h5
          have h6 := mul_le_mul_of_nonneg_left (htail ω) (Nat.cast_nonneg u : (0 : ℝ) ≤ u)
          nlinarith
      _ = _ := by rw [← sum_mul, hw1, one_mul]
  have := sum_le_sum fun v (hv : v ∈ Finset.Icc 1 R) =>
    (show a v - adv v ≤ PrI w (Av v) - PrI w (Bv v) by linarith [hA v hv, hB v hv])
  linarith

end LowerBounds.Timelock.Count
