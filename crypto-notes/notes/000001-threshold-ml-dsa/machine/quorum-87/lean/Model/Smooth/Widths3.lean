import Model.Smooth.Widths1
import Model.Smooth.Widths2
set_option linter.unusedSectionVars false
namespace Sm.W
open Lean.Grind Sig Sig.Exp
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] sumTo th G eps exp pI SS S64 negHi choose cF Bt bt kap

theorem DD_pos : 0 < DD := Nat.pow_pos SS_pos

theorem widen_ok (σ B : Nat) :
    4 * (256 * (B * B)) ≤ 25 * (max σ ((32 * B + 4) / 5) * max σ ((32 * B + 4) / 5)) := by
  have h : 32 * B ≤ 5 * max σ ((32 * B + 4) / 5) := by omega
  have := Nat.mul_le_mul h h
  generalize max σ ((32 * B + 4) / 5) = s at *
  have e1 : 32 * B * (32 * B) = 4 * (256 * (B * B)) := by grind
  have e2 : 5 * s * (5 * s) = 25 * (s * s) := by grind
  rwa [e1, e2] at this

theorem num_bd {σ mB m : Nat} (hσ : 0 < σ) (hm : m < 257) (ok : okN σ mB m = true) :
    Bd σ m (((num σ mB m : Nat) : ℝ) / ((DD : Nat) : ℝ)) := by
  obtain ⟨b1, b2, b3, b4⟩ := tabs_ok m hm
  have hσσ := Nat.mul_pos hσ hσ
  unfold num DD
  by_cases h : m < mB
  · rw [if_pos h, ← div_pow _ _ _ SS_pos]
    exact bd_R hσ (Nat.le_max_left _ _) b1 b2 SS_pos (widen_ok σ (Bt m))
      (le_div_succ_mul _ (Nat.mul_pos (by decide) hσ))
  · rw [if_neg h, cast_mul, ← mul_div, ← div_pow _ _ _ SS_pos, cast_pow]
    simp only [okN, okB, h, decide_false, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at ok
    have a1 : bt m * bt m ≤ 8 * (σ * σ) * 2 ^ 18 :=
      Nat.le_trans ok.2 (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by decide)))
    exact bd_B (hi := hi1 σ (bt m)) (hi' := hi2 σ (bt m)) (h := hB σ (bt m)) hσ b3 b4 SS_pos
      (enc_neg isExp S64_pos (Nat.mul_pos (by decide) hσσ) a1).2 (enc_neg isExp S64_pos hσσ ok.2).2 ok.1
      (le_div_succ_mul _ (Nat.sub_pos_of_lt ok.1))
      (le_div_succ_mul _ (Nat.mul_pos (Nat.mul_pos S64_pos hσ) (by decide)))

theorem second_bd {σ mB m : Nat} (hσ : 0 < σ) (hm : m < 257) (ok : ok2 σ mB m = true) :
    ∃ a : ℝ, 1 ≤ a ∧ Bd σ m a ∧ a ^ 8 - 1 ≤ ((N2 σ mB m : Nat) : ℝ) / ((D2 σ m : Nat) : ℝ) ∧ 0 < D2 σ m := by
  obtain ⟨b1, b2, _, _⟩ := tabs_ok m hm
  unfold N2 D2
  by_cases h : 0 < kS σ m
  · rw [if_pos h, if_pos h]
    refine ⟨_, (S_pow h).1, bd_S hσ b1 b2 h ?_, (S_pow h).2, Nat.two_pow_pos _⟩
    exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.min_le_right _ _)) (Nat.div_mul_le_self _ _)
  · rw [if_neg h, if_neg h]
    simp only [ok2, h, decide_false, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at ok
    refine ⟨_, le_div (cast_pos DD_pos) ?_, num_bd hσ hm ok.1, ?_, Nat.pow_pos DD_pos⟩
    · rw [Semiring.one_mul]; exact cast_le ok.2
    · rw [← div_pow _ _ _ DD_pos]; exact sub_one_le _

def Row (σ₁ σ₂ X m : Nat) (π a : ℝ) : Prop :=
  (∀ T, IsSub T → ones 256 T = m → pI T ((σ₁ * σ₁ : Nat) : ℝ) ≤ π * G ((σ₁ * σ₁ : Nat) : ℝ) ^ 256) ∧ Bd σ₂ m a ∧
  (choose 256 m : ℝ) * (π ^ 7 * (a ^ 8 - 1)) * ((2 ^ X * 8192 : Nat) : ℝ) ≤ (wt m : ℝ)

theorem row {σ₁ m₁ σ₂ m₂ X m : Nat} (h1 : 0 < σ₁) (h2 : 0 < σ₂) (hm : m < 257) (h : chk σ₁ m₁ σ₂ m₂ X m = true) :
    ∃ p : ℝ × ℝ, 0 ≤ p.1 ∧ 1 ≤ p.2 ∧ Row σ₁ σ₂ X m p.1 p.2 := by
  simp only [chk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨o1, o2⟩, o3⟩ := h
  obtain ⟨a, a1, a2, a3, a4⟩ := second_bd h2 hm o2
  have Q : 0 < 𝐪ₙ ^ m := Nat.pow_pos (by decide)
  have QD : 0 < 𝐪ₙ ^ m * DD := Nat.mul_pos Q DD_pos
  refine ⟨(((num σ₁ m₁ m : Nat) : ℝ) / ((𝐪ₙ ^ m * DD : Nat) : ℝ), a), div_nonneg (cast_nonneg _) (cast_pos QD), a1,
    fun T hT e => ?_, a2, ?_⟩
  · have b := num_bd h1 hm o1 T hT e
    show _ ≤ ((num σ₁ m₁ m : Nat) : ℝ) / ((𝐪ₙ ^ m * DD : Nat) : ℝ) * _
    rw [cast_mul (𝐪ₙ ^ m), cast_pow]
    exact pi_alg (Noise.pow_pos' (cast_pos (by decide)) m) (cast_pos DD_pos) b
  · rw [cF_eq] at o3
    exact term_le QD a4 a3 o3

theorem wt_sum : sumTo 256 (fun i => ((wt (i + 1) : Nat) : ℝ)) ≤ 7935 := by
  have e : sumTo 256 (fun i => ((wt (i + 1) : Nat) : ℝ))
      = sumTo 255 (fun i => ((wt (i + 1) : Nat) : ℝ)) + ((wt (255 + 1) : Nat) : ℝ) := sumTo_succ 255 _
  have e1 : sumTo 255 (fun i => ((wt (i + 1) : Nat) : ℝ)) = sumTo 255 (fun _ => (1 : ℝ)) :=
    sumTo_congr (fun i hi => by rw [show wt (i + 1) = 1 from if_neg (by omega), cast_one])
  rw [e, e1, sumTo_const, show wt (255 + 1) = 7680 from rfl, cast_ofNat 255, cast_ofNat 7680]
  exact fin_a2

theorem budget_nat {X k : Nat} (h : 18 + X ≤ 27 * k) : 245760 * 2 ^ X ≤ 2 ^ (27 * k) :=
  Nat.le_trans (Nat.mul_le_mul_right _ (by decide : 245760 ≤ 2 ^ 18))
    (by rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by omega) h)

theorem first_term {t₁ t₂ : ℝ} {k : Nat} (hk : 0 < k) (h1 : (k : ℝ) ≤ t₁) (h2 : (k : ℝ) ≤ t₂) :
    (1 + eps t₁) ^ 1792 * (1 + eps t₂) ^ 2048 ≤ 1 + 2 * (3840 * ((2 ^ (27 * k) : Nat) : ℝ)⁻¹) := by
  have k0 : (0 : ℝ) < (k : ℝ) := cast_pos hk
  have N0 : (0 : ℝ) < ((2 ^ (27 * k) : Nat) : ℝ) := cast_pos (Nat.two_pow_pos _)
  obtain ⟨i0, i1⟩ := inv_two_pow hk
  have e1 := le_inv N0 (eps_le_pow k hk h1)
  have e2 := le_inv N0 (eps_le_pow k hk h2)
  have p1 := one_add_nonneg (eps_nonneg (Std.lt_of_lt_of_le k0 h1))
  have p2 := one_add_nonneg (eps_nonneg (Std.lt_of_lt_of_le k0 h2))
  generalize ((2 ^ (27 * k) : Nat) : ℝ)⁻¹ = η at *
  have a := Noise.mul_le_mul4 (pow_nonneg' p1 1792) (pow_le_pow_left' p1 (one_add_le e1) 1792)
    (pow_nonneg' p2 2048) (pow_le_pow_left' p2 (one_add_le e2) 2048)
  rw [← Semiring.pow_add] at a
  have b := one_add_pow_le (Std.le_of_lt i0) 3840 (by rw [cast_ofNat 3840]; exact fin_a1 i1 i0)
  rw [cast_ofNat 3840] at b
  exact Std.le_trans a b

theorem mean_of_chk {σ₁ m₁ σ₂ m₂ X : Nat} (h1 : 200 ≤ σ₁) (h2 : 200 ≤ σ₂) (hX : X ≤ 5000)
    (h : ∀ i, i < 256 → chk σ₁ m₁ σ₂ m₂ X (i + 1) = true) :
    (Noise.avgVec 𝐪ₙ 14336 (fun v => kap 3840 2048 (tv ((σ₁ * σ₁ : Nat) : ℝ) ((σ₂ * σ₂ : Nat) : ℝ)) (phi (matOf v))) - 1)
      * ((2 ^ X : Nat) : ℝ) ≤ 1 := by
  have s1 : 0 < σ₁ := by omega
  have s2 : 0 < σ₂ := by omega
  have ex : ∀ m : Nat, ∃ p : ℝ × ℝ, 0 ≤ p.1 ∧ 1 ≤ p.2 ∧ (0 < m → m ≤ 256 → Row σ₁ σ₂ X m p.1 p.2) := by
    intro m
    by_cases c : 0 < m ∧ m ≤ 256
    · have hc := h (m - 1) (by omega)
      rw [show m - 1 + 1 = m by omega] at hc
      obtain ⟨p, a, b, r⟩ := row s1 s2 (by omega) hc
      exact ⟨p, a, b, fun _ _ => r⟩
    · exact ⟨(0, 1), Std.le_refl _, Std.le_refl _, fun a b => absurd ⟨a, b⟩ c⟩
  obtain ⟨p, hp⟩ := Classical.axiomOfChoice ex
  have mk := mean_kap (cast_pos (Nat.mul_pos s1 s1)) (cast_pos (Nat.mul_pos s2 s2)) (fun m => (p m).1) (fun m => (p m).2)
    (fun T hT h0 => ((hp _).2.2 h0 (ones_le hT)).1 T hT rfl) (fun T hT h0 => ((hp _).2.2 h0 (ones_le hT)).2.1 T hT rfl)
    (fun m => (hp m).2.1) (fun m => (hp m).1)
  obtain ⟨k, hk⟩ : ∃ k, k = 200 := ⟨_, rfl⟩
  have k0 : 0 < k := by omega
  have f := first_term (k := k) k0
    (cast_le (K := ℝ) (Nat.le_trans (by omega : k ≤ σ₁) (Nat.le_mul_of_pos_left _ s1)))
    (cast_le (K := ℝ) (Nat.le_trans (by omega : k ≤ σ₂) (Nat.le_mul_of_pos_left _ s2)))
  have N0 : (0 : ℝ) < ((2 ^ (27 * k) : Nat) : ℝ) := cast_pos (Nat.two_pow_pos _)
  refine fin_alg mk f (cast_nonneg _) ?_ ?_
  · rw [← cast_ofNat 8192, ← cast_mul, ← sumTo_mul_right]
    exact Std.le_trans (sumTo_le (fun i hi => ((hp (i + 1)).2.2 (by omega) (by omega)).2.2)) wt_sum
  · have b := cast_le (K := ℝ) (budget_nat (X := X) (k := k) (by omega))
    rw [cast_mul, cast_ofNat 245760] at b
    have c := Noise.mul_le_right (Std.le_of_lt (Noise.inv_pos' N0)) b
    rwa [Field.mul_inv_cancel (ne_of_pos N0)] at c

end Sm.W
