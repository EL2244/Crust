import Model.Lighter.Sm2B
import Model.Lighter.Sm2C
import Model.Smooth.Cond5
/-! From the check to the share of matrices that do not smooth. -/
set_option linter.unusedSectionVars false
set_option exponentiation.threshold 60000
namespace Lighter.Sm2
open Lean.Grind Sig Sig.Exp Sm
attribute [local instance] Semiring.natCast Ring.intCast
variable {k l : Nat}
section
open Sm.W
attribute [local irreducible] sumTo th G eps exp pI SS S64 negHi choose cF Bt bt kap

theorem S_b2 {e : ℝ} (h : 16384 * e ≤ 1) : 2 * (2048 * (4 * e)) ≤ 1 := by grind
theorem S_b3 {e y z : ℝ} (b : z ≤ y) (a : y ≤ 1 + 2 * (2048 * (4 * e))) : z - 1 ≤ 16384 * e := by grind
theorem pow_mono {x : ℝ} (h : 1 ≤ x) {a b : Nat} (hab : a ≤ b) : x ^ a ≤ x ^ b := by
  obtain ⟨c, rfl⟩ : ∃ c, b = a + c := ⟨b - a, by omega⟩
  have := Noise.mul_le_left (pow_nonneg' (show 0 ≤ x by grind) a) (Noise.one_le_pow' h c)
  rwa [Semiring.mul_one, ← Semiring.pow_add] at this

theorem S_powG {j : Nat} (hj : 0 < j) (hk : k ≤ 8) :
    ((1 + 4 * ((2 ^ (27 * j) : Nat) : ℝ)⁻¹) ^ 256) ^ k - 1 ≤ ((2 ^ 14 : Nat) : ℝ) / ((2 ^ (27 * j) : Nat) : ℝ) := by
  obtain ⟨i0, i1⟩ := inv_two_pow hj
  rw [Field.div_eq_mul_inv, ← Noise.pow_mul', show 2 ^ 14 = 16384 from rfl, cast_ofNat 16384]
  generalize ((2 ^ (27 * j) : Nat) : ℝ)⁻¹ = e at *
  have a := one_add_pow_le (x := 4 * e) (S_a1 i0) 2048 (by rw [cast_ofNat 2048]; exact S_b2 i1)
  rw [cast_ofNat 2048] at a
  exact S_b3 (pow_mono (one_le_one_add (S_a1 i0)) (by omega)) a

theorem second_bdG {σ mB m : Nat} (hk : k ≤ 8) (hσ : 0 < σ) (hm : m < 257) (ok : ok2 σ mB m = true) :
    ∃ a : ℝ, 1 ≤ a ∧ Bd σ m a ∧ a ^ k - 1 ≤ ((N2G k σ mB m : Nat) : ℝ) / ((D2G k σ m : Nat) : ℝ) ∧ 0 < D2G k σ m := by
  obtain ⟨b1, b2, _, _⟩ := tabs_ok m hm
  unfold N2G D2G
  by_cases h : 0 < kS σ m
  · rw [if_pos h, if_pos h]
    refine ⟨_, (S_pow h).1, bd_S hσ b1 b2 h ?_, S_powG h hk, Nat.two_pow_pos _⟩
    exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.min_le_right _ _)) (Nat.div_mul_le_self _ _)
  · rw [if_neg h, if_neg h]
    simp only [ok2, h, decide_false, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at ok
    refine ⟨_, le_div (cast_pos DD_pos) ?_, num_bd hσ hm ok.1, ?_, Nat.pow_pos DD_pos⟩
    · rw [Semiring.one_mul]; exact cast_le ok.2
    · rw [← div_pow _ _ _ DD_pos]; exact sub_one_le _

theorem term_leG {C N₁ D₁ N₂ D₂ W w : Nat} {y : ℝ} (h1 : 0 < D₁) (h2 : 0 < D₂) (hy : y ≤ (N₂ : ℝ) / (D₂ : ℝ))
    (h : C * N₁ ^ l * N₂ * W ≤ w * D₁ ^ l * D₂) :
    (C : ℝ) * (((N₁ : ℝ) / (D₁ : ℝ)) ^ l * y) * (W : ℝ) ≤ (w : ℝ) := by
  have d1 : (0 : ℝ) < (D₁ : ℝ) := cast_pos h1
  have d2 : (0 : ℝ) < (D₂ : ℝ) := cast_pos h2
  have c := cast_le (K := ℝ) h
  rw [cast_mul, cast_mul, cast_mul, cast_mul, cast_mul, cast_pow, cast_pow] at c
  have m1 : ((N₁ : ℝ) / (D₁ : ℝ)) ^ l * (D₁ : ℝ) ^ l = (N₁ : ℝ) ^ l := by rw [← CommSemiring.mul_pow, div_mul _ d1]
  have m2 := div_mul (N₂ : ℝ) d2
  have p0 := pow_nonneg' (div_nonneg (Sm.cast_nonneg (K := ℝ) N₁) d1) l
  have a := Noise.mul_le_left (Noise.mul_nonneg' (Noise.mul_nonneg' (Sm.cast_nonneg (K := ℝ) C) p0) (Sm.cast_nonneg (K := ℝ) W)) hy
  exact T_alg (Noise.pow_pos' d1 l) d2 a (by rw [m1, m2]; exact c)

def LineG (k l σ₁ σ₂ X m : Nat) (π a : ℝ) : Prop :=
  (∀ T, IsSub T → ones 256 T = m → pI T ((σ₁ * σ₁ : Nat) : ℝ) ≤ π * G ((σ₁ * σ₁ : Nat) : ℝ) ^ 256) ∧ Bd σ₂ m a ∧
  (choose 256 m : ℝ) * (π ^ l * (a ^ k - 1)) * ((2 ^ X * 8192 : Nat) : ℝ) ≤ (wt m : ℝ)

theorem lineG {σ₁ m₁ σ₂ m₂ X m : Nat} (hk : k ≤ 8) (h1 : 0 < σ₁) (h2 : 0 < σ₂) (hm : m < 257)
    (h : chkG k l σ₁ m₁ σ₂ m₂ X m = true) : ∃ p : ℝ × ℝ, 0 ≤ p.1 ∧ 1 ≤ p.2 ∧ LineG k l σ₁ σ₂ X m p.1 p.2 := by
  simp only [chkG, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨o1, o2⟩, o3⟩ := h
  obtain ⟨a, a1, a2, a3, a4⟩ := second_bdG hk h2 hm o2
  have Q : 0 < 𝐪ₙ ^ m := Nat.pow_pos (by decide)
  have QD : 0 < 𝐪ₙ ^ m * DD := Nat.mul_pos Q DD_pos
  refine ⟨(((num σ₁ m₁ m : Nat) : ℝ) / ((𝐪ₙ ^ m * DD : Nat) : ℝ), a), div_nonneg (Sm.cast_nonneg _) (cast_pos QD), a1,
    fun T hT e => ?_, a2, ?_⟩
  · have b := num_bd h1 hm o1 T hT e
    show _ ≤ ((num σ₁ m₁ m : Nat) : ℝ) / ((𝐪ₙ ^ m * DD : Nat) : ℝ) * _
    rw [cast_mul (𝐪ₙ ^ m), cast_pow]
    exact pi_alg (Noise.pow_pos' (cast_pos (by decide)) m) (cast_pos DD_pos) b
  · rw [cF_eq] at o3
    exact term_leG QD a4 a3 o3

theorem fin_b1 {η : ℝ} (h : 16384 * η ≤ 1) (_h0 : 0 < η) : 2 * (4096 * η) ≤ 1 := by grind
theorem first_termG {t₁ t₂ : ℝ} {j : Nat} (hd : l * 256 + k * 256 ≤ 4096) (hk : 0 < j) (h1 : (j : ℝ) ≤ t₁) (h2 : (j : ℝ) ≤ t₂) :
    (1 + eps t₁) ^ (l * 256) * (1 + eps t₂) ^ (k * 256) ≤ 1 + 2 * (4096 * ((2 ^ (27 * j) : Nat) : ℝ)⁻¹) := by
  have k0 : (0 : ℝ) < (j : ℝ) := cast_pos hk
  have N0 : (0 : ℝ) < ((2 ^ (27 * j) : Nat) : ℝ) := cast_pos (Nat.two_pow_pos _)
  obtain ⟨i0, i1⟩ := inv_two_pow hk
  have e1 := le_inv N0 (eps_le_pow j hk h1)
  have e2 := le_inv N0 (eps_le_pow j hk h2)
  have p1 := one_add_nonneg (eps_nonneg (Std.lt_of_lt_of_le k0 h1))
  have p2 := one_add_nonneg (eps_nonneg (Std.lt_of_lt_of_le k0 h2))
  generalize ((2 ^ (27 * j) : Nat) : ℝ)⁻¹ = η at *
  have a := Noise.mul_le_mul4 (pow_nonneg' p1 (l * 256)) (pow_le_pow_left' p1 (one_add_le e1) (l * 256))
    (pow_nonneg' p2 (k * 256)) (pow_le_pow_left' p2 (one_add_le e2) (k * 256))
  rw [← Semiring.pow_add] at a
  have b := one_add_pow_le (Std.le_of_lt i0) 4096 (by rw [cast_ofNat 4096]; exact fin_b1 i1 i0)
  rw [cast_ofNat 4096] at b
  exact Std.le_trans a (Std.le_trans (pow_mono (one_le_one_add (Std.le_of_lt i0)) hd) b)

theorem fin_algG {av a s η V : ℝ} (h : av ≤ a + s) (ha : a ≤ 1 + 2 * (4096 * η)) (hV : 0 ≤ V)
    (hs : s * (V * 8192) ≤ 7935) (hη : 262144 * V * η ≤ 1) : (av - 1) * V ≤ 1 := by
  have b := Noise.mul_le_right hV (show av - 1 ≤ 8192 * η + s by grind)
  grind

def MeanG (k l σ₁ σ₂ X : Nat) : Prop :=
  (Noise.avgVec 𝐪ₙ (k * (l * 256)) (fun v => kap (l * 256 + k * 256) (k * 256)
    (tvG l ((σ₁ * σ₁ : Nat) : ℝ) ((σ₂ * σ₂ : Nat) : ℝ)) (phiG k l (matG l v))) - 1) * ((2 ^ X : Nat) : ℝ) ≤ 1

theorem mean_of_chkG {σ₁ m₁ σ₂ m₂ X : Nat} (hl : 0 < l) (hl8 : l ≤ 8) (hk8 : k ≤ 8) (h1 : 200 ≤ σ₁) (h2 : 200 ≤ σ₂) (hX : X ≤ 5000)
    (h : ∀ i, i < 256 → chkG k l σ₁ m₁ σ₂ m₂ X (i + 1) = true) : MeanG k l σ₁ σ₂ X := by
  have s1 : 0 < σ₁ := by omega
  have s2 : 0 < σ₂ := by omega
  have ex : ∀ m : Nat, ∃ p : ℝ × ℝ, 0 ≤ p.1 ∧ 1 ≤ p.2 ∧ (0 < m → m ≤ 256 → LineG k l σ₁ σ₂ X m p.1 p.2) := by
    intro m
    by_cases c : 0 < m ∧ m ≤ 256
    · have hc := h (m - 1) (by omega)
      rw [show m - 1 + 1 = m by omega] at hc
      obtain ⟨p, a, b, r⟩ := lineG hk8 s1 s2 (by omega) hc
      exact ⟨p, a, b, fun _ _ => r⟩
    · exact ⟨(0, 1), Std.le_refl _, Std.le_refl _, fun a b => absurd ⟨a, b⟩ c⟩
  obtain ⟨p, hp⟩ := Classical.axiomOfChoice ex
  have mk := mean_kapG (k := k) hl (cast_pos (Nat.mul_pos s1 s1)) (cast_pos (Nat.mul_pos s2 s2)) (fun m => (p m).1) (fun m => (p m).2)
    (fun T hT h0 => ((hp _).2.2 h0 (ones_le hT)).1 T hT rfl) (fun T hT h0 => ((hp _).2.2 h0 (ones_le hT)).2.1 T hT rfl)
    (fun m => (hp m).2.1) (fun m => (hp m).1)
  obtain ⟨j, hj⟩ : ∃ j, j = 200 := ⟨_, rfl⟩
  have k0 : 0 < j := by omega
  have f := first_termG (k := k) (l := l) (j := j) (by omega) k0
    (cast_le (K := ℝ) (Nat.le_trans (by omega : j ≤ σ₁) (Nat.le_mul_of_pos_left _ s1)))
    (cast_le (K := ℝ) (Nat.le_trans (by omega : j ≤ σ₂) (Nat.le_mul_of_pos_left _ s2)))
  have N0 : (0 : ℝ) < ((2 ^ (27 * j) : Nat) : ℝ) := cast_pos (Nat.two_pow_pos _)
  refine fin_algG mk f (Sm.cast_nonneg _) ?_ ?_
  · rw [← cast_ofNat 8192, ← cast_mul, ← sumTo_mul_right]
    exact Std.le_trans (sumTo_le (fun i hi => ((hp (i + 1)).2.2 (by omega) (by omega)).2.2)) wt_sum
  · have b0 : 262144 * 2 ^ X ≤ 2 ^ (27 * j) := by
      rw [show 262144 = 2 ^ 18 from rfl, ← Nat.pow_add]; exact Nat.pow_le_pow_right (by omega) (by omega)
    have b := cast_le (K := ℝ) b0
    rw [cast_mul, cast_ofNat 262144] at b
    have c := Noise.mul_le_right (Std.le_of_lt (Noise.inv_pos' N0)) b
    rwa [Field.mul_inv_cancel (ne_of_pos N0)] at c
end

attribute [local irreducible] sumTo prodTo tsum th G eps rho exp kap
open Classical in
noncomputable def badG (k l : Nat) (t₁ t₂ e : ℝ) : ℝ :=
  Noise.avgVec 𝐪ₙ (k * (l * 256)) (fun v => (iv (¬ Smooth (l * 256 + k * 256) (k * 256) (tvG l t₁ t₂) (phiG k l (matG l v)) e) : ℝ))
theorem tvG_pos {t₁ t₂ : ℝ} (h1 : 0 < t₁) (h2 : 0 < t₂) (i : Nat) : 0 < tvG l t₁ t₂ i := by
  unfold tvG; split <;> assumption
open Classical in
theorem badG_nonneg (k l : Nat) (t₁ t₂ e : ℝ) : 0 ≤ badG k l t₁ t₂ e :=
  Noise.avgVec_nonneg _ (by decide) (fun _ _ => Noise.iv_nonneg _)

open Classical in
theorem share_of_meanG {σ₁ σ₂ X : Nat} (hd : l * 256 + k * 256 ≤ 4096) (h : MeanG k l σ₁ σ₂ X) (hσ₁ : 1000 ≤ σ₁) (hσ₂ : 1000 ≤ σ₂) (hX : X ≤ 50000)
    (Y : Nat) (hY : Y < X) :
    badG k l ((σ₁ * σ₁ : Nat) : ℝ) ((σ₂ * σ₂ : Nat) : ℝ) (((2 ^ Y : Nat) : ℝ)⁻¹) * ((2 ^ (X - Y - 1) : Nat) : ℝ) ≤ 1 := by
  have ht : ∀ i, i < (l * 256 + k * 256) → 0 < tvG l ((σ₁ * σ₁ : Nat) : ℝ) ((σ₂ * σ₂ : Nat) : ℝ) i :=
    fun i _ => tvG_pos (C5.sq_pos hσ₁) (C5.sq_pos hσ₂) i
  have hN : 32 * (l * 256 + k * 256) * 2 ^ X ≤ 2 ^ (27 * 2000) := by
    have a : 2 ^ (17 + X) ≤ 2 ^ (27 * 2000) := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.pow_add] at a
    exact Nat.le_trans (Nat.mul_le_mul_right _ (by omega)) a
  have hA : 2 ^ X = 2 * (2 ^ Y * 2 ^ (X - Y - 1)) := by
    rw [← Nat.pow_add, Nat.mul_comm, ← Nat.pow_succ]; congr 1; omega
  have e1 := C5.eps_quarter hσ₁
  have e2 := C5.eps_quarter hσ₂
  have n0 : (0 : ℝ) < ((2 ^ (27 * 2000) : Nat) : ℝ) := Noise.cast_pos (Nat.two_pow_pos _)
  have hN' := Noise.cast_le (K := ℝ) hN
  have hA' := congrArg (fun n : Nat => (n : ℝ)) hA
  rw [Noise.cast_mul, Noise.cast_mul] at hN'
  simp only [Noise.cast_mul] at hA'
  rw [Noise.cast_lit 32] at hN'
  rw [Noise.cast_lit 2] at hA'
  have b1 : (1 : ℝ) ≤ ((2 ^ Y : Nat) : ℝ) := by
    have := Noise.cast_le (K := ℝ) (Nat.two_pow_pos Y); rwa [Noise.cast_one] at this
  have c1 : (1 : ℝ) ≤ ((2 ^ (X - Y - 1) : Nat) : ℝ) := by
    have := Noise.cast_le (K := ℝ) (Nat.two_pow_pos (X - Y - 1)); rwa [Noise.cast_one] at this
  have d0 : (0 : ℝ) ≤ ((l * 256 + k * 256 : Nat) : ℝ) := Noise.cast_nonneg _
  have s0 := badG_nonneg k l ((σ₁ * σ₁ : Nat) : ℝ) ((σ₂ * σ₂ : Nat) : ℝ) (((2 ^ Y : Nat) : ℝ)⁻¹)
  unfold MeanG at h
  unfold badG at *
  generalize ((2 ^ (27 * 2000) : Nat) : ℝ) = N at *
  generalize ((2 ^ X : Nat) : ℝ) = A at *
  generalize ((2 ^ Y : Nat) : ℝ) = B at *
  generalize ((2 ^ (X - Y - 1) : Nat) : ℝ) = C at *
  have ni := Field.mul_inv_cancel (a := N) (by grind)
  have np := Noise.inv_pos' n0
  have bi := Field.mul_inv_cancel (a := B) (by grind)
  have bp := Noise.inv_pos' (a := B) (by grind)
  have hη : ∀ i, i < (l * 256 + k * 256) → eps (tvG l ((σ₁ * σ₁ : Nat) : ℝ) ((σ₂ * σ₂ : Nat) : ℝ) i / 4) ≤ N⁻¹ := fun i _ => by
    apply Noise.le_of_mul_le n0
    unfold tvG; split <;> grind
  have x0 := Noise.mul_nonneg' d0 (Std.le_of_lt np)
  have xA : 32 * (((l * 256 + k * 256 : Nat) : ℝ) * N⁻¹ * A) ≤ 1 := by
    have := Noise.mul_le_right (Std.le_of_lt np) hN'; grind
  have bc := Noise.mul_le_mul4 (a := 1) (c := 1) (by grind) b1 (by grind) c1
  have xa := Noise.mul_le_left x0 (show 1 ≤ A by grind)
  have EA : B⁻¹ * A = 2 * C := by grind
  have E1 : B⁻¹ ≤ 1 := by have := Noise.mul_le_right (Std.le_of_lt bp) b1; grind
  have A0 : 0 < A := by grind
  have ge := fun v => kap_ge (phiG_hom (k := k) (l := l) (matG l v)) ht hη (by grind)
  have sm := fun v => smooth_of_kap (e := B⁻¹ - 16 * (((l * 256 + k * 256 : Nat) : ℝ) * N⁻¹)) (phiG_hom (k := k) (l := l) (matG l v)) ht hη (by grind)
    (by apply Noise.le_of_mul_le A0; grind) (by grind)
  generalize ((l * 256 + k * 256 : Nat) : ℝ) * N⁻¹ = x at *
  rw [show B⁻¹ - 16 * x + 16 * x = B⁻¹ by grind] at sm
  have mk := Noise.avgVec_le (N := 𝐪ₙ) (k * (l * 256))
    (F := fun v => (iv (¬ Smooth (l * 256 + k * 256) (k * 256) (tvG l ((σ₁ * σ₁ : Nat) : ℝ) ((σ₂ * σ₂ : Nat) : ℝ)) (phiG k l (matG l v)) B⁻¹) : ℝ)
      * (B⁻¹ - 12 * x))
    (G := fun v => kap (l * 256 + k * 256) (k * 256) (tvG l ((σ₁ * σ₁ : Nat) : ℝ) ((σ₂ * σ₂ : Nat) : ℝ)) (phiG k l (matG l v)) + (4 * x - 1))
    (fun v _ => by
      have g := ge v
      unfold iv; split
      · next hb =>
        have : ¬ kap (l * 256 + k * 256) (k * 256) (tvG l ((σ₁ * σ₁ : Nat) : ℝ) ((σ₂ * σ₂ : Nat) : ℝ)) (phiG k l (matG l v)) ≤ 1 + (B⁻¹ - 16 * x) :=
          fun hk => hb (sm v hk)
        grind
      · grind)
  rw [Noise.avgVec_mul_right, C5.avgVec_add, Noise.avgVec_const (by decide)] at mk
  generalize Noise.avgVec 𝐪ₙ (k * (l * 256))
    (fun v => kap (l * 256 + k * 256) (k * 256) (tvG l ((σ₁ * σ₁ : Nat) : ℝ) ((σ₂ * σ₂ : Nat) : ℝ)) (phiG k l (matG l v))) = μ at *
  generalize Noise.avgVec (K := ℝ) 𝐪ₙ (k * (l * 256)) _ = s at *
  have k1 := Noise.mul_le_right (Std.le_of_lt A0) mk
  have k2 := Noise.mul_le_left s0 (show 13 * C ≤ 8 * ((B⁻¹ - 12 * x) * A) by grind)
  grind

theorem share65 : badG 6 5 ((70000 * 70000 : Nat) : ℝ) ((7800 * 7800 : Nat) : ℝ) (((2 ^ 1000 : Nat) : ℝ)⁻¹) * ((2 ^ (2100 - 1000 - 1) : Nat) : ℝ) ≤ 1 :=
  share_of_meanG (by decide) (mean_of_chkG (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) chk65)
    (by decide) (by decide) (by decide) 1000 (by decide)
theorem share87 : badG 8 7 ((69000 * 69000 : Nat) : ℝ) ((7000 * 7000 : Nat) : ℝ) (((2 ^ 1000 : Nat) : ℝ)⁻¹) * ((2 ^ (2100 - 1000 - 1) : Nat) : ℝ) ≤ 1 :=
  share_of_meanG (by decide) (mean_of_chkG (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) chk87)
    (by decide) (by decide) (by decide) 1000 (by decide)
theorem share44 : badG 4 4 ((14000 * 14000 : Nat) : ℝ) ((5000 * 5000 : Nat) : ℝ) (((2 ^ 1000 : Nat) : ℝ)⁻¹) * ((2 ^ (2100 - 1000 - 1) : Nat) : ℝ) ≤ 1 :=
  share_of_meanG (by decide) (mean_of_chkG (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) chk44)
    (by decide) (by decide) (by decide) 1000 (by decide)
end Lighter.Sm2
