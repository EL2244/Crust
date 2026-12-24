import Faest.Spec.QIdealSanity
import Faest.QProof.IcmTree
/-! The additive form of the bound on A2* in the quantum ideal-cipher model. -/
namespace Faest.QI.Tr
open Prog hiding pure bind
open Ideal Ctx
variable {C : Ctx} {d : Nat} {B : C.QAdv C.TreeSig d Bool} {p c qs b K m : Nat}

theorem additive {real u γ ε rr R δ : Rat} (u1 : u ≤ 1) (g : 1 ≤ γ) (hR : 0 < R) (r : rr ≤ R * R)
    (h : real ≤ γ * ((1 + R) * (u + ε) + (1 + 1 / R) * rr) + δ) :
    real - u ≤ γ * ((1 + R) * (1 + ε) + R * R + R) - 1 + δ := by
  have i := one_div_pos hR
  have e : (1 + 1 / R) * (R * R) = R * R + R := by
    have : R ≠ 0 := by grind
    grind
  have a := Rat.mul_le_mul_of_nonneg_left r (show 0 ≤ 1 + 1 / R by grind)
  have a' := Rat.mul_le_mul_of_nonneg_left a (show 0 ≤ γ by grind)
  have k : 0 ≤ γ * (1 + R) - 1 := by
    have := Rat.mul_le_mul_of_nonneg_right g (show 0 ≤ 1 + R by grind); grind
  have := Rat.mul_nonneg k (show 0 ≤ 1 - u by grind)
  rw [e] at a'
  generalize (1 + 1 / R) * rr = x at *
  grind

def root (C : Ctx) : Rat := if C.P.lam = 128 then 3 / 2 ^ 26 else 1 / 2 ^ 39 * (7 / 10)
def most (C : Ctx) : Nat := 2 ^ (if C.P.lam = 128 then 51 else if C.P.lam = 192 then 82 else 113)

def ZeroNumbers (C : Ctx) (b Q : Nat) : Prop :=
  let θ : Rat := C.P.lam * Q * b / 2 ^ 128
  let γ := gammaHidden b b Q
  let R := root C
  let P := most C
  0 < R ∧ 8 * (Q * b) ^ 2 * C.P.lam * P / 2 ^ (C.P.lam + 128) ≤ R * R ∧
    (γ * (1 + R) - 1) * ((128 * P * P + 16 * 2 ^ 90) / 2 ^ C.P.lam) +
      γ * ((1 + R) * (1 + 2 * θ * (2 ^ 90 + Q * b) / 2 ^ C.P.lam + 2 * Q * b * θ ^ 3 / (fact (3 + 1) : Rat)) + R * R + R) - 1 +
      C.deltaK C.P.lam ≤ 1 / 2 ^ (if C.P.lam = 128 then 23 else 38)

instance (C b Q) : Decidable (ZeroNumbers C b Q) := by unfold ZeroNumbers; infer_instance

theorem zeroNumbers (s T w) : let C := faest s T w; ZeroNumbers C C.bStar (2 ^ 64) := by
  show let C := faest s (Levels.T0 _) false; ZeroNumbers C C.bStar (2 ^ 64)
  clear T; cases s <;> decide +kernel

theorem zeroValue {Q : Nat} (hN : ZeroNumbers C b Q) (hQ : Q * b * b < 2 ^ 128) (h64 : qs ≤ Q) (hp : p ≤ most C) (hc : c ≤ 2 ^ 90) :
    8 * ((qs : Rat) * b) ^ 2 * C.P.lam * p / 2 ^ (C.P.lam + 128) ≤ root C * root C ∧
    gammaHidden b b qs * ((1 + root C) * (1 + eps C C.P.lam 3 b qs p c) + root C * root C + root C) - 1 + C.deltaK C.P.lam ≤
      C.qidealTreeZero p c := by
  obtain ⟨n0, n1, n2⟩ := hN
  have l0 : (0 : Rat) ≤ C.P.lam := Levels.nn
  have v0 : (0 : Rat) ≤ qs * b := Rat.mul_nonneg Levels.nn Levels.nn
  have v1 : (qs : Rat) * b ≤ Q * b := by
    have := Levels.cast (Nat.mul_le_mul_right b h64); push_cast at this; exact this
  have p0 : (0 : Rat) ≤ p := Levels.nn
  have c0 : (0 : Rat) ≤ c := Levels.nn
  have p1 : (p : Rat) ≤ most C := Levels.cast hp
  have c1 : (c : Rat) ≤ 2 ^ 90 := by have := Levels.cast hc; push_cast at this; exact this
  have θ0 : (0 : Rat) ≤ C.P.lam * qs * b / 2 ^ 128 := quot_nn (by rw [Rat.mul_assoc]; exact Rat.mul_nonneg l0 v0) _
  have θ1 : (C.P.lam : Rat) * qs * b / 2 ^ 128 ≤ C.P.lam * Q * b / 2 ^ 128 := Levels.div (Levels.two _) (by
    rw [Rat.mul_assoc, Rat.mul_assoc]; exact Rat.mul_le_mul_of_nonneg_left v1 l0)
  have t : 2 * (qs : Rat) * b * (C.P.lam * qs * b / 2 ^ 128) ^ 3 / (fact (3 + 1) : Rat) ≤
      2 * (Q : Rat) * b * (C.P.lam * Q * b / 2 ^ 128) ^ 3 / (fact (3 + 1) : Rat) :=
    Levels.div (Rat.natCast_pos.2 (fact_pos _)) (mul_le_mul' (by grind) (pow_mono θ0 θ1 3) (Rat.pow_nonneg θ0) (by grind))
  have t0 : 0 ≤ 2 * (qs : Rat) * b * (C.P.lam * qs * b / 2 ^ 128) ^ 3 / (fact (3 + 1) : Rat) :=
    third_nn θ0 (show (0 : Rat) ≤ 2 * qs * b by grind) 3
  have r1 : ((qs : Rat) * b) ^ 2 ≤ (Q * b) ^ 2 := pow_mono v0 v1 2
  have r2 := Rat.mul_le_mul_of_nonneg_right r1 l0
  have r0 := Rat.mul_nonneg (pow_two_nonneg ((Q : Rat) * b)) l0
  have r3 := mul_le_mul' r2 p1 p0 r0
  refine ⟨Rat.le_trans (Levels.div (Levels.two _) (by grind)) n1, ?_⟩
  have γ0 := Ideal.Mu.gamma_le h64 hQ
  have γ1 := gamma_ge (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h64)) hQ)
  have u : (C.P.lam : Rat) * qs * b / 2 ^ 128 * (c + qs * b) ≤ C.P.lam * Q * b / 2 ^ 128 * (2 ^ 90 + Q * b) :=
    mul_le_mul' θ1 (by grind) (by grind) (Rat.le_trans θ0 θ1)
  have u0 : 0 ≤ (C.P.lam : Rat) * qs * b / 2 ^ 128 * (c + qs * b) := Rat.mul_nonneg θ0 (by grind)
  have pp := mul_le_mul' p1 p1 p0 (Rat.le_trans p0 p1)
  have pp0 := Rat.mul_nonneg p0 p0
  have k0 : (0 : Rat) ≤ (2 ^ C.P.lam)⁻¹ := inv_nn (Levels.two _)
  simp only [eps, qidealTreeZero, fact_eq, Rat.div_def _ (2 ^ C.P.lam)] at *
  generalize 2 * (qs : Rat) * b * (C.P.lam * qs * b / 2 ^ 128) ^ 3 / (fact (3 + 1) : Rat) = x at *
  generalize 2 * (Q : Rat) * b * (C.P.lam * Q * b / 2 ^ 128) ^ 3 / (fact (3 + 1) : Rat) = x' at *
  generalize (C.P.lam : Rat) * qs * b / 2 ^ 128 = θ at *
  generalize (C.P.lam : Rat) * Q * b / 2 ^ 128 = θ' at *
  generalize ((2 : Rat) ^ C.P.lam)⁻¹ = k at *
  generalize gammaHidden b b qs = γ at *
  generalize gammaHidden b b Q = γ' at *
  generalize root C = R at *
  generalize (1 : Rat) / 2 ^ (if C.P.lam = 128 then 23 else 38) = s at *
  generalize (most C : Rat) = P at *
  have a1 : (128 * p * p + 16 * c) * k ≤ (128 * P * P + 16 * 2 ^ 90) * k := Rat.mul_le_mul_of_nonneg_right (by grind) k0
  have a0 : 0 ≤ (128 * p * p + 16 * c) * k := Rat.mul_nonneg (by grind) k0
  have b1 := Rat.mul_le_mul_of_nonneg_right u k0
  have b0 := Rat.mul_nonneg u0 k0
  have e : (32 * (((3 : Nat) : Rat) + 1) * p * p + 4 * (((3 : Nat) : Rat) + 1) * c + 2 * θ * (c + qs * b)) * k =
      (128 * p * p + 16 * c) * k + 2 * (θ * (c + qs * b) * k) := by push_cast; grind
  have e' : 2 * θ' * (2 ^ 90 + Q * b) * k = 2 * (θ' * (2 ^ 90 + Q * b) * k) := by grind
  rw [e]; rw [e'] at n2
  generalize (128 * (p : Rat) * p + 16 * c) * k = A at *
  generalize (128 * P * P + 16 * 2 ^ 90) * k = A' at *
  generalize θ * (c + qs * b) * k = y at *
  generalize θ' * (2 ^ 90 + Q * b) * k = y' at *
  have R1 : 0 ≤ 1 + R := by grind
  have g1 := Rat.mul_le_mul_of_nonneg_right γ0 R1
  have g2 := Rat.mul_le_mul_of_nonneg_right γ1 R1
  have f1 : (γ * (1 + R) - 1) * A ≤ (γ' * (1 + R) - 1) * A' := mul_le_mul' (by grind) a1 a0 (by grind)
  have z : (1 + R) * (1 + 2 * y + x) ≤ (1 + R) * (1 + 2 * y' + x') := Rat.mul_le_mul_of_nonneg_left (by grind) R1
  have z0 : 0 ≤ (1 + R) * (1 + 2 * y + x) := Rat.mul_nonneg R1 (by grind)
  have RR := Rat.mul_nonneg (Rat.le_of_lt n0) (Rat.le_of_lt n0)
  have f2 : γ * ((1 + R) * (1 + 2 * y + x) + R * R + R) ≤ γ' * ((1 + R) * (1 + 2 * y' + x') + R * R + R) :=
    mul_le_mul' γ0 (by grind) (by grind) (by grind)
  grind

end Faest.QI.Tr

namespace Faest
open QI Tr

theorem qIdealTreeZero : QIdealTreeZero := by
  intro s T w d B p c qs hc hq hn
  have hN := Tr.numbers s T w
  have hZ := Tr.zeroNumbers s T w
  have hP : Ctx.ParamsOK (faest s T w).P := s.paramsOK
  have g := (qIdealTree s T w d B p c qs hc hq hn).1
  dsimp only at hN hZ g
  generalize faest s T w = C at *
  have hl := hP.lam_ge
  have u : C.qicmProb B (fun _ => C.treeIdeal) ≤ 1 := Prog.expect_le _ fun _ => probQROM_le_one _
  have first K m R hf hK hm hR hr := additive u (gamma_ge hf) hR hr (g K m R hf hK hm hR)
  refine ⟨first, fun h64 hp h90 => ?_⟩
  have v := zeroValue hZ hN.2.1 h64 hp h90
  exact Rat.le_trans (first C.P.lam 3 (root C) (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h64)) hN.2.1)
    (by omega) (by decide) hZ.1 v.1) v.2

theorem qCipherFull : QCipherFull := fun _ _ _ _ c put h => ⟨.super ⟨c, put, h⟩, fun _ _ _ hk =>
  ⟨⟨⟨Nat.le_add_left .., fun r => (hk r).1⟩, fun r => (hk r).2⟩, (), fun E ψ => by
    show QProg.weight _ (applyGate _ ψ) = _
    rw [Laws.apply_perm]⟩⟩

end Faest
