import Model.Reject.Assemble3
set_option linter.unusedSectionVars false
namespace Rej
open Lean.Grind Sig Sig.Exp Sig.Nonce Sm
open Sig.RealForm (sqrt sqrt_spec sqrt_le)
open Sig.Real (ofRat)
open Sig.Noise (mul_le_left mul_le_right mul_nonneg' mul_pos')
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] sumTo
attribute [local irreducible] prodTo expPow vecE sumVec sumSub EA blockR
set_option exponentiation.threshold 400
namespace Asm
open Classical

theorem renyi_pt {g u L κ : ℝ} (e : Nat) (hg : 0 ≤ g) (hgu : g ≤ u) (k0 : 1 / 2 ^ 20 ≤ κ) (k1 : κ ≤ 1 / 256)
    (hL : 1 - e0 - κ ≤ L) (hu : u - L ≤ 254 / 10 ^ 14 + e0 + 200606 / 10 ^ 5 * κ) :
    g ^ (e + 2) / L ^ (e + 1) ≤ L + ((e : ℝ) + 2) * (u - L) + ((e : ℝ) + 2) * ((e : ℝ) + 1) / 2
      * (1 + 202 / 100 * κ + 3 / 10 ^ 12) ^ e * (1 + 2 * κ) * ((u - L) * (u - L)) := by
  have ε0 := e0_pos
  have ε1 := e0_le
  have κ0 : 0 ≤ κ := by grind
  have L0 : 0 < L := by grind
  have iL := Noise.inv_pos' L0
  have mL := Field.mul_inv_cancel (a := L) (by grind)
  have kk := mul_le_left κ0 k1
  have kε := mul_le_left κ0 ε1
  have m1 : (1 : ℝ) ≤ 1 + 202 / 100 * κ + 3 / 10 ^ 12 := by grind
  have x0 : 0 ≤ u * L⁻¹ := mul_nonneg' (by grind) (Std.le_of_lt iL)
  have xm : u * L⁻¹ ≤ 1 + 202 / 100 * κ + 3 / 10 ^ 12 := by
    apply Noise.le_of_mul_le L0
    have a := mul_le_left (c := 202 / 100 * κ + 3 / 10 ^ 12) (by grind) hL
    have e1 : L * (u * L⁻¹) = u * (L * L⁻¹) := by grind
    rw [e1, mL]
    generalize e0 = ε at *
    grind
  have iL2 : L⁻¹ ≤ 1 + 2 * κ := by
    apply Noise.le_of_mul_le L0
    have a := mul_le_right (c := 1 + 2 * κ) (by grind) hL
    rw [mL]
    generalize e0 = ε at *
    grind
  have t := mul_le_left (Std.le_of_lt L0) (pow_taylor x0 m1 xm e)
  have p1 := pow_le_pow_left' hg hgu (e + 2)
  have pL := Noise.pow_pos' L0 (e + 1)
  have ip := Noise.inv_pos' pL
  have mp := Field.mul_inv_cancel (a := L ^ (e + 1)) (by grind)
  have pp := Noise.pow_mul_inv_pow (a := L) (by grind) (e + 1)
  have q : (L ^ (e + 1))⁻¹ = L⁻¹ ^ (e + 1) := by
    generalize (L ^ (e + 1))⁻¹ = a at *
    generalize L⁻¹ ^ (e + 1) = c at *
    generalize L ^ (e + 1) = d at *
    calc a = (d * c) * a := by rw [pp, Semiring.one_mul]
      _ = (d * a) * c := by grind
      _ = c := by rw [mp, Semiring.one_mul]
  have e2 : L * (u * L⁻¹) ^ (e + 2) = u ^ (e + 2) * L⁻¹ ^ (e + 1) := by
    rw [CommSemiring.mul_pow, Semiring.pow_succ L⁻¹ (e + 1)]
    have : L * (u ^ (e + 2) * (L⁻¹ ^ (e + 1) * L⁻¹)) = u ^ (e + 2) * L⁻¹ ^ (e + 1) * (L * L⁻¹) := by grind
    rw [this, mL, Semiring.mul_one]
  have p2 := mul_le_right (Std.le_of_lt ip) p1
  rw [Field.div_eq_mul_inv]
  rw [q] at p2 ⊢
  rw [e2] at t
  have c0 : 0 ≤ ((e : ℝ) + 2) * ((e : ℝ) + 1) / 2 * (1 + 202 / 100 * κ + 3 / 10 ^ 12) ^ e := by
    have := Noise.cast_nonneg (K := ℝ) e
    have a := mul_nonneg' (a := (e : ℝ) + 2) (b := (e : ℝ) + 1) (by grind) (by grind)
    exact mul_nonneg' (by grind) (pow_nonneg' (by grind) e)
  have s := mul_le_left (mul_nonneg' c0 (sq_nn (u - L))) iL2
  generalize ((e : ℝ) + 2) * ((e : ℝ) + 1) / 2 * (1 + 202 / 100 * κ + 3 / 10 ^ 12) ^ e = C at *
  generalize g ^ (e + 2) * L⁻¹ ^ (e + 1) = z1 at *
  generalize u ^ (e + 2) * L⁻¹ ^ (e + 1) = z2 at *
  generalize (e : ℝ) + 2 = a at *
  generalize L⁻¹ = j at *
  have e3 : L * (1 + a * (u * j - 1) + C * ((u * j - 1) * (u * j - 1)))
      = L + a * (u * (L * j) - L) + C * (u * u * j * (L * j) - 2 * u * (L * j) + L) := by grind
  have e4 : C * ((u - L) * (u - L)) * j = C * (u * u * j - 2 * u * (L * j) + L * (L * j)) := by grind
  rw [e3, mL] at t
  rw [e4, mL] at s
  grind

variable {κ τ f r s : ℝ} {PS : PolySide κ τ f r s} {N : Nat}

noncomputable def DD (PS : PolySide κ τ f r s) (N : Nat) (ν : Nat → Int) (b : Nat → Bool) (y : Nat → ℝ) : ℝ :=
  ER (gr.E 𝐧 N) (vis b) (fun z => Fm PS N (sub ν b z) - Fm PS N z) y

theorem merge_sub (ν : Nat → Int) (b : Nat → Bool) (y y' : Nat → ℝ) :
    merge (vis b) (sub ν b y) y' = sub ν b (merge (vis b) y y') := by
  funext i; unfold merge sub shR; split <;> grind

theorem ER_diff (PS : PolySide κ τ f r s) (N : Nat) (ν : Nat → Int) (b : Nat → Bool) (y : Nat → ℝ) :
    ER (gr.E 𝐧 N) (vis b) (FF N) (sub ν b y) - ER (gr.E 𝐧 N) (vis b) (FF N) y
      = DD PS N ν b y + ER (gr.E 𝐧 N) (vis b) (Fr PS N) (sub ν b y) - ER (gr.E 𝐧 N) (vis b) (Fr PS N) y := by
  have M := gr.mean_E 𝐧 N
  unfold DD ER
  simp only [FF_split PS, merge_sub]
  rw [M.add, M.add, lin_sub M.toLinExp]
  grind

namespace At
variable (H : At PS N) {ν : Nat → Int} (hν : Adm ν) (b : Nat → Bool)
  {p : Nat → ℝ} {A : Nat → Nat → (Nat → Int) → ℝ} {ok : Nat → (Nat → Int) → Prop} {Cw : Nat → ℝ}
  (hT : TestSide ν p A ok Cw) {v : Nat → Nat} (hv : Noise.InRange 𝐏ₙ 4 v)
include H hν hT hv

theorem u_sup {y : Nat → ℝ} (g1 : g0 PS N b (sub ν b y)) (g2 : g0 PS N b y) :
    1 - e0 - κ ≤ L0 (gr.h N) (gr.K N) b y ∧
    Lup N ν p A ok v b y - L0 (gr.h N) (gr.K N) b y ≤ 254 / 10 ^ 14 + e0 + 200606 / 10 ^ 5 * κ := by
  have a := H.Lup_le hν b hT hv y
  have c := (H.L0_le b y).2
  have x1 : X0 PS N b (sub ν b y) = 0 := (H.pcs b).Xs_good g1
  have x2 : X0 PS N b y = 0 := (H.pcs b).Xs_good g2
  rw [x1] at a; rw [x2] at c
  constructor <;> grind

theorem u_ab (y : Nat → ℝ) : ab (Lup N ν p A ok v b y - L0 (gr.h N) (gr.K N) b y)
    ≤ 254 / 10 ^ 14 + e0 + (606 / 10 ^ 5 * Ga (gr.E 𝐧 N) (vis b) (FF N) (sub ν b y) + (ab (DD PS N ν b y)
      + (Ga (gr.E 𝐧 N) (vis b) (Fr PS N) (sub ν b y) + Ga (gr.E 𝐧 N) (vis b) (Fr PS N) y))) := by
  have M := gr.mean_E 𝐧 N
  have a := Lup_near H.hid e0_le hν hT hv b y
  have c := L0_near H.hid b y
  have d := ER_diff PS N ν b y
  have g1 := ab_ER_le (vs := vis b) M (Fr PS N) (sub ν b y)
  have g2 := ab_ER_le (vs := vis b) M (Fr PS N) y
  have a' := le_ab (Lup N ν p A ok v b y - (1 + ER (gr.E 𝐧 N) (vis b) (FF N) (fun i => y i - shR ν b i)))
  have c' := le_ab (L0 (gr.h N) (gr.K N) b y - (1 + ER (gr.E 𝐧 N) (vis b) (FF N) y))
  have d' := le_ab (DD PS N ν b y)
  have g1' := le_ab (ER (gr.E 𝐧 N) (vis b) (Fr PS N) (sub ν b y))
  have g2' := le_ab (ER (gr.E 𝐧 N) (vis b) (Fr PS N) y)
  unfold sub at *
  apply ab_le <;> grind

theorem u_sq (hκ : κ ≤ 1 / 256) (hf : 0 ≤ f) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    EA (gr.h N) (gr.K N) 𝐧 (fun k => inI N ν b k * gg PS N ν b k *
      ((Lup N ν p A ok v b (pt (gr.h N) k) - L0 (gr.h N) (gr.K N) b (pt (gr.h N) k))
        * (Lup N ν p A ok v b (pt (gr.h N) k) - L0 (gr.h N) (gr.K N) b (pt (gr.h N) k)))) ≤ UG f r s * UG f r s := by
  have M := mean_EA (gr.h N) (gr.K N) 𝐧
  have ME := gr.mean_E 𝐧 N
  have PM := Pos.of_mean M
  have ε0 := e0_pos
  have ε1 := e0_le
  have hr2 : gr.E 𝐧 N (fun y => Fr PS N y * Fr PS N y) ≤ r * r := by
    have := H.rest; simp only [Semiring.pow_two] at this; exact this
  have hf2 : gr.E 𝐧 N (fun y => FF N y * FF N y) ≤ f * f := by
    have := H.l2; simp only [Semiring.pow_two] at this; exact this
  have m4 : EA (gr.h N) (gr.K N) 𝐧 (fun k => Ga (gr.E 𝐧 N) (vis b) (Fr PS N) (pt (gr.h N) k) ^ (2 * 1)) ≤ r ^ (2 * 1) := by
    simp only [pow21]
    exact Std.le_trans (E_Ga_sq ME (gr.E_merge 𝐧 N (vis b)) (Fr PS N)) hr2
  have m3 := H.sq_mass hν b hκ (Fr PS N) hr (H.Ga_Fr b) hr2
  have m2 : EA (gr.h N) (gr.K N) 𝐧 (fun k => ab (DD PS N ν b (pt (gr.h N) k)) ^ (2 * 1)) ≤ s ^ (2 * 1) := by
    simp only [pow21]
    have a := H.shift ν b hν
    simp only [Semiring.pow_two] at a
    refine Std.le_trans ?_ (Std.le_trans (E_Ga_sq ME (gr.E_merge 𝐧 N (vis b))
      (fun z => Fm PS N (sub ν b z) - Fm PS N z)) a)
    rw [E_def]
    apply M.mono; intro k
    have c := ab_ER_le (vs := vis b) ME (fun z => Fm PS N (sub ν b z) - Fm PS N z) (pt (gr.h N) k)
    exact Noise.mul_le_mul4 (ab_nonneg _) c (ab_nonneg _) c
  have m1' := H.sq_mass hν b hκ (FF N) hf (H.Ga_FF b) hf2
  have m1 : EA (gr.h N) (gr.K N) 𝐧 (fun k => (606 / 10 ^ 5 * (inI N ν b k * (iv (g0 PS N b (sub ν b (pt (gr.h N) k)))
      * Ga (gr.E 𝐧 N) (vis b) (FF N) (sub ν b (pt (gr.h N) k))))) ^ (2 * 1))
      ≤ (606 / 10 ^ 5 * (17321 / 10000 * f + 11 / 10 ^ 15)) ^ (2 * 1) := by
    simp only [CommSemiring.mul_pow (606 / 10 ^ 5 : ℝ)]
    rw [M.smul]
    exact mul_le_left (even_pow_nonneg _ 1) m1'
  have m0 : EA (gr.h N) (gr.K N) 𝐧 (fun _ => (254 / 10 ^ 14 + e0) ^ (2 * 1)) ≤ (254 / 10 ^ 14 + e0) ^ (2 * 1) := by
    rw [M.const]; exact Std.le_refl _
  have k34 := PM.mink 1 (by omega) _ _ (by grind) hr m3 m4
  have k2 := PM.mink 1 (by omega) _ _ hs (by grind) m2 k34
  have k1 := PM.mink 1 (by omega) _ _ (by grind) (by grind) m1 k2
  have k0 := PM.mink 1 (by omega) _ _ (by grind) (by grind) m0 k1
  refine Std.le_trans (M.mono _ _ (fun k => ?_)) (Std.le_trans k0 ?_)
  · have u := H.u_ab hν b hT hv (pt (gr.h N) k)
    have z := even_pow_nonneg (254 / 10 ^ 14 + e0 + (606 / 10 ^ 5 * (inI N ν b k * (iv (g0 PS N b (sub ν b (pt (gr.h N) k)))
      * Ga (gr.E 𝐧 N) (vis b) (FF N) (sub ν b (pt (gr.h N) k)))) + (ab (DD PS N ν b (pt (gr.h N) k))
      + (inI N ν b k * (iv (g0 PS N b (sub ν b (pt (gr.h N) k))) * Ga (gr.E 𝐧 N) (vis b) (Fr PS N) (sub ν b (pt (gr.h N) k)))
      + Ga (gr.E 𝐧 N) (vis b) (Fr PS N) (pt (gr.h N) k))))) 1
    unfold gg
    rcases inI_01 N ν b k with e | e
    · rw [e] at z ⊢; rw [Semiring.zero_mul, Semiring.zero_mul]; exact z
    rcases iv_cases (g0 PS N b (sub ν b (pt (gr.h N) k))) with ⟨_, e1⟩ | ⟨_, e1⟩
    · rw [e1] at z ⊢; rw [Semiring.zero_mul (iv _), Semiring.mul_zero, Semiring.zero_mul]; exact z
    rcases iv_cases (g0 PS N b (pt (gr.h N) k)) with ⟨_, e2⟩ | ⟨_, e2⟩
    · rw [e2, Semiring.mul_zero, Semiring.mul_zero, Semiring.zero_mul]; exact z
    rw [e, e1, e2, pow21]
    simp only [Semiring.one_mul]
    rw [← ab_sq (Lup N ν p A ok v b (pt (gr.h N) k) - L0 (gr.h N) (gr.K N) b (pt (gr.h N) k))]
    exact Noise.mul_le_mul4 (ab_nonneg _) u (ab_nonneg _) u
  · rw [pow21]
    have : 254 / 10 ^ 14 + e0 + (606 / 10 ^ 5 * (17321 / 10000 * f + 11 / 10 ^ 15)
        + (s + (17321 / 10000 * r + 11 / 10 ^ 15 + r))) ≤ UG f r s := by unfold UG; grind
    exact Noise.mul_le_mul4 (by grind) this (by grind) this

end At
end Asm
end Rej
