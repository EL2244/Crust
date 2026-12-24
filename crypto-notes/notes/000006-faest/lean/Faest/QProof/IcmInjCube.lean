import Faest.QProof.IcmInjCubeRun
import Faest.QProof.IcmInjCubeLeaf
/-! A3, with all cipher calls counted as calls in superposition. -/
namespace Faest.QI.Cube
open Prog hiding pure bind
open Ideal Ideal.Inj
variable {κ m d b : Nat} {α : Type}

variable {H : Fn m}

theorem runC_avg {n : Nat} (E : Cipher κ 128) (B : CP (RO m) κ 128 m d α) (ψ) (K : BitVec n → α → QState d → Rat) :
    runC H (roH H) (ans E) (ans E) B () ψ (fun a _ χ => avg fun x => K x a χ) =
      avg fun x => runC H (roH H) (ans E) (ans E) B () ψ fun a _ χ => K x a χ := by
  simpa only [expect_bits] using runC_expect (H := H) (h := roH H) (Gc := ans E) (Gq := ans E) (bits n)
    (fun x a _ χ => K x a χ) B () ψ

theorem core (hb : b ≤ 4) (h2 : 2 ≤ b) (hκ : 2 * κ = 128 * b) (L : Nat) {B : CP (RO m) κ 128 m d α} {p : Nat}
    (hS : Sups B p) (ls : α → Pairs) {η : Rat} (hη : 0 < η) :
    injVal hb L H B ls * (2 * ff (2 ^ 128) b * ff (2 ^ 128) b) ≤
      (1 + η) * (L * (4.04 * 2.17 * 2 ^ κ * ff (2 ^ 128) b + 101 * (2 ^ κ * 2 ^ κ))) +
      (1 + 1 / η) * (b * b * p ^ 3 * (16 * (2 ^ 128) ^ b)) := by
  let Φ : CState κ 128 d := fun _ => qinit d
  have hn : nn Φ ≤ 1 := expect_le _ fun _ => qn_qinit
  have hk : (0 : Rat) < 2 ^ κ := Rat.pow_pos (by decide)
  have hM : (0 : Rat) ≤ ff (2 ^ 128) b := by
    have : b = 2 ∨ b = 3 ∨ b = 4 := by omega
    rcases this with rfl | rfl | rfl <;> decide +kernel
  have hNb : (0 : Rat) < (2 ^ 128) ^ b := Rat.pow_pos (by decide +kernel)
  have e0 := runF_link (H := H) B Φ (fun E a χ => ind (Wins hb L E (ls a)) * qnorm χ) fun _ _ => by
    rw [qnorm_zero, Rat.mul_zero]
  have e1 := runF_link (H := H) B Φ (fun E a χ => avg fun X : Block => avg fun k : BitVec κ =>
    ind ((ls a).length ≤ L ∧ (X, gE hb E k X) ∈ ls a) * qnorm χ) fun _ _ => by simp only [qnorm_zero, Rat.mul_zero, avg_zero]
  have e2 := runF_link (H := H) B Φ (fun _ (_ : α) χ => qnorm χ) fun _ _ => qnorm_zero
  simp only [runC_avg] at e1
  have b1 := qinj0 hb h2 hκ L H (roH H) (fun E => ans E) (fun E => ans E) B ls () (qinit d)
  have b2 : runF H B Φ (fun _ => nn) ≤ 1 := by
    refine Rat.le_trans (Std.le_of_eq e2.symm) (expect_le _ fun E => ?_)
    have := runC_le_mul (H := H) (h := roH H) (Gc := ans E) (Gq := ans E) (K := fun _ _ χ => qnorm χ) (c := 1) (by decide)
      (fun _ _ _ => by grind) B () (qinit d)
    have := qn_qinit (d := d)
    grind
  have b3 := dyn (H := H) (t := 0) (Φ := Φ) hb hS (Infl.degS_const _)
  rw [DD_const] at b3
  have b3 := b3.zero (Rat.mul_nonneg Rat.natCast_nonneg (rest_nonneg Φ))
  have b4 := runF_mono (H := H) (K := fun a Ψ => (2 * ff (2 ^ 128) b * ff (2 ^ 128) b) *
      icm (fun E => ind (Wins hb L E (ls a)) * qnorm (Ψ E)) + 0 * nn Ψ)
    (K' := fun a Ψ => (1 + η) * (4.04 * (2 ^ 128 * 2 ^ κ * 2 ^ κ * ff (2 ^ 128) b) * hon hb L (ls a) Ψ +
      101 * L * (2 ^ κ * 2 ^ κ) * nn Ψ) + ((1 + 1 / η) * (2 ^ 128 * 2 ^ κ * 2 ^ κ * (2 ^ 128) ^ b)) * DD hb Ψ)
    (fun a Ψ => by have := leaf hb L (ls a) Ψ hη; grind) B Φ
  rw [runF_lin, runF_lin, runF_lin, ← e0] at b4
  have c1 : runF H B Φ (fun a => hon hb L (ls a)) ≤ 2.17 * L / (2 ^ 128 * 2 ^ κ) := by
    refine Rat.le_trans (Std.le_of_eq e1.symm) (Rat.le_trans b1 ?_)
    have := Rat.mul_le_mul_of_nonneg_left (qn_qinit (d := d)) (c := 2.17 * L / (2 ^ 128 * 2 ^ κ)) (by
      rw [Rat.div_def]
      exact Rat.mul_nonneg (Rat.mul_nonneg (by decide +kernel) Rat.natCast_nonneg)
        (Rat.le_of_lt (Rat.inv_pos.2 (Rat.mul_pos (by decide +kernel) hk))))
    grind
  have c3 : runF H B Φ (fun _ => DD hb) ≤ p * (8 / 2 ^ κ * (b * b) * (1 / (2 ^ κ * 2 ^ 128) * (2 * p * p))) := by
    refine Rat.le_trans b3 ?_
    simp only [Rat.one_mul]
    refine Rat.mul_le_mul_of_nonneg_left (Rat.mul_le_mul_of_nonneg_left ?_ (c1_nonneg b)) Rat.natCast_nonneg
    have := Rat.mul_le_mul_of_nonneg_left hn (c3_nonneg (κ := κ) p 0)
    simp only [Rat.natCast_ofNat] at this ⊢
    grind
  have hL : (0 : Rat) ≤ L := Rat.natCast_nonneg
  have hi := one_div_pos hη
  have d1 := Rat.mul_le_mul_of_nonneg_left c1 (c := 4.04 * (2 ^ 128 * 2 ^ κ * 2 ^ κ * ff (2 ^ 128) b))
    (Rat.mul_nonneg (by decide +kernel) (Rat.mul_nonneg (Rat.le_of_lt (Rat.mul_pos (Rat.mul_pos (by decide +kernel) hk) hk)) hM))
  have d2 := Rat.mul_le_mul_of_nonneg_left b2 (c := 101 * L * (2 ^ κ * 2 ^ κ))
    (Rat.mul_nonneg (Rat.mul_nonneg (by decide +kernel) hL) (sq_pos _))
  have d3 := Rat.mul_le_mul_of_nonneg_left c3 (c := 2 ^ 128 * 2 ^ κ * 2 ^ κ * (2 ^ 128) ^ b)
    (Rat.le_of_lt (Rat.mul_pos (Rat.mul_pos (Rat.mul_pos (by decide +kernel) hk) hk) hNb))
  have n1 : (2 : Rat) ^ κ ≠ 0 := by grind
  have f1 : 4.04 * (2 ^ 128 * 2 ^ κ * 2 ^ κ * ff (2 ^ 128) b) * (2.17 * L / (2 ^ 128 * 2 ^ κ)) =
      (L : Rat) * (4.04 * 2.17 * 2 ^ κ * ff (2 ^ 128) b) := by grind
  have f3 : 2 ^ 128 * 2 ^ κ * 2 ^ κ * (2 ^ 128) ^ b * (p * (8 / 2 ^ κ * (b * b) * (1 / (2 ^ κ * 2 ^ 128) * (2 * p * p)))) =
      (b * b * p ^ 3 * (16 * (2 ^ 128) ^ b) : Rat) := by grind
  rw [f1] at d1; rw [f3] at d3
  have g1 := Rat.mul_le_mul_of_nonneg_left d1 (show 0 ≤ 1 + η by grind)
  have g2 := Rat.mul_le_mul_of_nonneg_left d2 (show 0 ≤ 1 + η by grind)
  have g3 := Rat.mul_le_mul_of_nonneg_left d3 (show 0 ≤ 1 + 1 / η by grind)
  change _ * injVal hb L H B ls + _ ≤ _ at b4
  clear f1 f3 c1 c3 b1 b2 b3 e0 e1 e2 d1 d2 d3
  grind

theorem numbers {v M x y s t L P A B : Rat} (hM : 0 < M) (h : v * M ≤ s * (L * x) + t * (P * y)) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hL : 0 ≤ L) (hP : 0 ≤ P) (h1 : x ≤ A * M) (h2 : y ≤ B * M) : v ≤ s * (L * A) + t * (P * B) := by
  have a := Rat.mul_le_mul_of_nonneg_left h1 (Rat.mul_nonneg hs hL)
  have c := Rat.mul_le_mul_of_nonneg_left h2 (Rat.mul_nonneg ht hP)
  exact Rat.le_of_mul_le_mul_right (c := M) (by grind) hM

theorem cube_le (hb : b ≤ 4) (h2 : 2 ≤ b) (hκ : 2 * κ = 128 * b) (L : Nat) {B : CP (RO m) κ 128 m d α} {p c : Nat}
    (hB : B.Calls p c) (ls : α → Pairs) {η : Rat} (hη : 0 < η) :
    injVal hb L H B ls ≤ (1 + η) * (4.4 * L / 2 ^ κ) + (1 + 1 / η) * (8.1 * b * b * (p + c) ^ 3 / 2 ^ (2 * κ)) := by
  have hi := one_div_pos hη
  have : b = 2 ∧ κ = 128 ∨ b = 3 ∧ κ = 192 ∨ b = 4 ∧ κ = 256 := by omega
  refine Rat.le_trans (numbers (A := 4.4 / 2 ^ κ) (B := 8.1 / 2 ^ (2 * κ)) ?_
    (core hb h2 hκ L (sups hB) ls hη) (by grind) (by grind) Rat.natCast_nonneg
    (Rat.mul_nonneg (sq_pos _) (Rat.pow_nonneg Rat.natCast_nonneg)) ?_ ?_) (Std.le_of_eq ?_)
  · rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide +kernel
  · rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide +kernel
  · rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide +kernel
  · simp only [Rat.div_def, Rat.natCast_add]; grind

end Faest.QI.Cube

namespace Faest
open QI

theorem qIdealInjCube : QIdealInjCube := by
  intro s T sk d p c η hη
  have hb : Ctx.nblk (2 * s.params.lam) ≤ 4 := by clear T; cases s <;> decide
  have h2 : 2 ≤ Ctx.nblk (2 * s.params.lam) := by clear hb T; cases s <;> decide
  have hm : 2 * s.params.lam = 128 * Ctx.nblk (2 * s.params.lam) := by clear hb h2 T; cases s <;> decide
  refine ⟨fun B hB => free_of_val hb hm B fun H ls => Cube.cube_le hb h2 hm _ hB ls hη, fun hem B hB =>
    a3_of_val hb ?_ B fun H ls => Cube.cube_le hb h2 hm _ hB ls hη⟩
  show s.params.ncom = _
  rw [Params.ncom, ite_eq_left (show s.params.em = true from hem)]
  exact hm

end Faest
