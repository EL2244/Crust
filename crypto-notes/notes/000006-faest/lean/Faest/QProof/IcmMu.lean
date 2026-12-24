import Faest.QProof.IcmMuA
import Faest.QProof.IcmMuB
import Faest.QProof.IcmMuC
import Faest.Proof.IdealMu
/-! A2 in the quantum ideal-cipher model. -/
namespace Faest.QI
open Prog hiding pure bind
open Ideal Ctx
variable {C : Ctx} {d : Nat} {B : C.QAdv C.MuSig d Bool} {p c qs n b K m : Nat}

theorem valF_range (H g E) : 0 ≤ valF C H g B E ∧ valF C H g B E ≤ 1 := by
  refine ⟨runC_nonneg (fun a s => (Kb_QF a s).nonneg) .., Rat.le_trans (runC_le_mul (c := 1) (by decide)
    (fun a s ψ => by rw [Rat.one_mul]; exact (Kb_QF a s).le ψ) ..) ?_⟩
  rw [Rat.one_mul]; exact qn_qinit

theorem prob_large (O : C.Ciph → (q : MuQ C) → Prog C.O (C.MuSig.R q)) : ∃ N, ∀ L, Covers L N →
    C.qicmProb B O = E0 L fun H => icm fun E => valF C H (O E) B E := by
  obtain ⟨N, h⟩ := expect_large (idealCipher C.P.lam 128) fun E => (B.given E).lift (O E)
  refine ⟨N, fun L hL => (h L hL).trans (Es_congr fun H => ?_)⟩
  exact congrArg _ (funext fun E => run_lift (S := C.MuSig) H (O E) E B _ _)

theorem gamma_ge (h : qs * b * b < 2 ^ 128) : 1 ≤ gammaHidden b b qs := by
  have := Mu.gamma_le (b := b) (n := b) (Nat.zero_le qs) h
  refine Rat.le_trans (Std.le_of_eq ?_) this
  simp only [gammaHidden, Nat.zero_mul]; decide +kernel

theorem quot_nn {x : Rat} (h : 0 ≤ x) (k : Nat) : 0 ≤ x / 2 ^ k := by
  have := Levels.div (Levels.two k) h
  simpa [Rat.div_def] using this

theorem inv_nn {x : Rat} (h : 0 < x) : 0 ≤ x⁻¹ := Rat.le_of_lt (Rat.inv_pos.2 h)

theorem fact_eq : ∀ n, Ctx.fact n = fact n
  | 0 => rfl
  | n + 1 => by simp only [Ctx.fact, fact, fact_eq n]

theorem third_nn {θ x : Rat} (h : 0 ≤ θ) (hx : 0 ≤ x) (m : Nat) : 0 ≤ x * θ ^ m / (fact (m + 1) : Rat) := by
  rw [Rat.div_def]
  exact Rat.mul_nonneg (Rat.mul_nonneg hx (Rat.pow_nonneg h)) (inv_nn (Rat.natCast_pos.2 (fact_pos _)))

theorem fixed {H} (h : MuHyp C H B p c qs n b K) (hm : 1 ≤ m) {η : Rat} (hη : 0 < η) :
    icm (fun E => valF C H (C.muReal E) B E) ≤
      (1 + η) * gammaHidden b b qs * (icm (valF C H (C.muOracle false) B) + C.qepsMu K m b qs p c) +
      (1 + 1 / η) * (9 * (qs * b) ^ 2 * K * p / 2 ^ (C.P.lam + 128)) := by
  have g := gamma_ge h.few
  have a := muA h hη
  have e : icm (valS C H (hRes C H) B) ≤ gammaHidden b b qs * (icm (valF C H (C.muOracle false) B) +
      ((32 * m * p * p + 4 * m * c) / 2 ^ C.P.lam +
        2 * qs * b * (K * qs * b / 2 ^ 128 : Rat) ^ m / (fact (m + 1) : Rat))) := by
    refine Rat.le_trans (icm_mono fun E hE => Rat.le_trans (muB h hE)
      (Rat.mul_le_mul_of_nonneg_left (muC h m hm hE) (by grind))) (Std.le_of_eq ?_)
    unfold icm
    rw [expect_mul_left, expect_add, expect_add, expect_const, expect_const, Rat.add_assoc]
  have θ0 : (0 : Rat) ≤ K * qs * b / 2 ^ 128 := quot_nn (Rat.mul_nonneg (Rat.mul_nonneg Levels.nn Levels.nn) Levels.nn) _
  have y0 : (0 : Rat) ≤ 2.02 * (K * qs * b / 2 ^ 128 : Rat) * (c + qs * b) / 2 ^ C.P.lam :=
    quot_nn (Rat.mul_nonneg (Rat.mul_nonneg (by decide +kernel) θ0)
      (Rat.add_nonneg Levels.nn (Rat.mul_nonneg Levels.nn Levels.nn))) _
  have s : C.qepsMu K m b qs p c = ((32 * m * p * p + 4 * m * c) / 2 ^ C.P.lam +
      2 * qs * b * (K * qs * b / 2 ^ 128 : Rat) ^ m / (fact (m + 1) : Rat)) +
      2.02 * (K * qs * b / 2 ^ 128 : Rat) * (c + qs * b) / 2 ^ C.P.lam := by
    simp only [qepsMu, fact_eq, Rat.div_def]; grind
  rw [s]
  have e' := Rat.mul_le_mul_of_nonneg_left e (show 0 ≤ 1 + η by grind)
  have y := Rat.mul_le_mul_of_nonneg_left (Rat.mul_le_mul_of_nonneg_right g y0) (show 0 ≤ 1 + η by grind)
  generalize 2.02 * (K * qs * b / 2 ^ 128 : Rat) * (c + qs * b) / 2 ^ C.P.lam = y' at *
  generalize ((32 : Rat) * m * p * p + 4 * m * c) / 2 ^ C.P.lam +
      2 * qs * b * (K * qs * b / 2 ^ 128 : Rat) ^ m / (fact (m + 1) : Rat) = x at *
  generalize (1 + 1 / η) * (9 * (qs * b) ^ 2 * K * p / 2 ^ (C.P.lam + 128) : Rat) = r at *
  grind

theorem eps_nn : 0 ≤ C.qepsMu K m b qs p c := by
  have θ0 : (0 : Rat) ≤ K * qs * b / 2 ^ 128 := quot_nn (Rat.mul_nonneg (Rat.mul_nonneg Levels.nn Levels.nn) Levels.nn) _
  have n2 (a b : Nat) : (0 : Rat) ≤ a * b := Rat.mul_nonneg Levels.nn Levels.nn
  simp only [qepsMu, fact_eq]
  refine Rat.add_nonneg (quot_nn ?_ _) (third_nn θ0 (show (0 : Rat) ≤ 2 * qs * b by have := n2 qs b; grind) m)
  have h1 := Rat.mul_nonneg (n2 m p) (@Levels.nn p)
  have h2 := n2 m c
  have h3 := Rat.mul_nonneg θ0 (Rat.add_nonneg (@Levels.nn c) (n2 qs b))
  generalize (K : Rat) * qs * b / 2 ^ 128 = θ at *
  grind

theorem general (hP : ParamsOK C.P) (hc : B.Calls p c) (hq : B.Asks C.isNew qs) (hn : B.Asks (C.badNew n) 0)
    (hb : B.Asks (C.longNew b) 0) (h50 : b ≤ 2 ^ 50) (hf : qs * b * b < 2 ^ 128) (hK : 1 ≤ K) (hm : 1 ≤ m)
    {η : Rat} (hη : 0 < η) :
    C.qicmProb B C.muReal ≤ (1 + η) * gammaHidden b b qs * (C.qicmProb B (fun _ => C.muOracle false) +
      C.qepsMu K m b qs p c) + (1 + 1 / η) * (9 * (qs * b) ^ 2 * K * p / 2 ^ (C.P.lam + 128)) + C.deltaK K := by
  obtain ⟨N1, h1⟩ := prob_large (B := B) C.muReal
  obtain ⟨N2, h2⟩ := prob_large (B := B) fun _ => C.muOracle false
  obtain ⟨N3, h3⟩ := E0_spread hP K
  obtain ⟨L, -, hL⟩ := exists_covers (N1 + N2 + N3)
  rw [h1 L (hL.mono (by omega)), h2 L (hL.mono (by omega))]
  have g : 0 ≤ (1 + η) * gammaHidden b b qs := Rat.mul_nonneg (by grind) (by have := gamma_ge hf; grind)
  have r : (0 : Rat) ≤ (1 + 1 / η) * (9 * (qs * b) ^ 2 * K * p / 2 ^ (C.P.lam + 128)) :=
    Rat.mul_nonneg (by have := one_div_pos hη; grind) (quot_nn (Rat.mul_nonneg (Rat.mul_nonneg
      (Rat.mul_nonneg (by decide) (pow_two_nonneg _)) Levels.nn) Levels.nn) _)
  refine Rat.le_trans (h3 L (hL.mono (by omega)) _ _ (fun H => expect_le _ fun E => (valF_range ..).2)
    (fun H => Rat.add_nonneg (Rat.mul_nonneg g (Rat.add_nonneg (expect_nonneg _ fun E => (valF_range ..).1) eps_nn)) r)
    fun H hH => fixed ⟨hc, hq, hn, hb, h50, hf, hK, hH⟩ hm hη) (Std.le_of_eq ?_)
  unfold E0
  rw [Es_add, Es_mul_left, Es_add, Es_of_free (free_const (fun _ => True) _) (fun _ _ => trivial),
    Es_of_free (free_const (fun _ => True) _) (fun _ _ => trivial)]
  rfl

def Numbers (C : Ctx) (b Q m : Nat) : Prop :=
  let θ : Rat := C.P.lam * Q * b / 2 ^ 128
  b ≤ 2 ^ 50 ∧ Q * b * b < 2 ^ 128 ∧ (1 + 1 / 1025) * gammaHidden b b Q ≤ 1 + 1 / 2 ^ 10 ∧ 32 * m = C.P.lam ∧ 1 ≤ m ∧ θ ≤ 1 / 2 ^ 20 ∧
    2.02 * θ * (Q * b) ≤ 2 ^ 29 ∧ 2 * Q * b * θ ^ m / (fact (m + 1) : Rat) ≤ 1 / 2 ^ C.P.lam ∧
    (1 + 1 / (1 / 1025)) * (9 * (Q * b) ^ 2 * C.P.lam) ≤ (2 : Rat) ^ 41 * 2 ^ 128 ∧ C.deltaK C.P.lam ≤ 1 / 2 ^ C.P.lam

instance (C b Q m) : Decidable (Numbers C b Q m) := by unfold Numbers; infer_instance

theorem numbers (s T w) : let C := faest s T w; Numbers C (C.P.tau * C.muBlocks) (2 ^ 64) (C.P.lam / 32) := by
  show let C := faest s (Levels.T0 _) false; Numbers C (C.P.tau * C.muBlocks) (2 ^ 64) (C.P.lam / 32)
  clear T; cases s <;> decide +kernel

theorem pow_mono {x y : Rat} (h0 : 0 ≤ x) (h : x ≤ y) : ∀ k : Nat, x ^ k ≤ y ^ k
  | 0 => by simp
  | k + 1 => by
    rw [Rat.pow_succ, Rat.pow_succ]
    exact mul_le_mul' (pow_mono h0 h k) h h0 (Rat.pow_nonneg (Rat.le_trans h0 h))

theorem value {Q : Nat} (hN : Numbers C b Q m) (h64 : qs ≤ Q) :
    (1 + 1 / 2 ^ 10) * C.qepsMu C.P.lam m b qs p c +
      (1 + 1 / (1 / 1025)) * (9 * (qs * b) ^ 2 * C.P.lam * p / 2 ^ (C.P.lam + 128)) + C.deltaK C.P.lam ≤ C.qidealMu p c := by
  obtain ⟨-, -, -, n4, m1, n5, n6, n7, n8, n9⟩ := hN
  simp only [qepsMu, qidealMu, fact_eq]
  have l0 : (0 : Rat) ≤ C.P.lam := Levels.nn
  have el : (C.P.lam : Rat) = 32 * m := by rw [← n4]; push_cast; rfl
  have v0 : (0 : Rat) ≤ qs * b := Rat.mul_nonneg Levels.nn Levels.nn
  have v1 : (qs : Rat) * b ≤ Q * b := by
    have := Levels.cast (Nat.mul_le_mul_right b h64); push_cast at this; exact this
  have θ0 : (0 : Rat) ≤ C.P.lam * qs * b / 2 ^ 128 := quot_nn (by rw [Rat.mul_assoc]; exact Rat.mul_nonneg l0 v0) _
  have θ1 : (C.P.lam : Rat) * qs * b / 2 ^ 128 ≤ C.P.lam * Q * b / 2 ^ 128 := Levels.div (Levels.two _) (by
    rw [Rat.mul_assoc, Rat.mul_assoc]; exact Rat.mul_le_mul_of_nonneg_left v1 l0)
  have t : 2 * (qs : Rat) * b * (C.P.lam * qs * b / 2 ^ 128) ^ m / (fact (m + 1) : Rat) ≤ 1 / 2 ^ C.P.lam :=
    Rat.le_trans (Levels.div (Rat.natCast_pos.2 (fact_pos _))
      (mul_le_mul' (by grind) (pow_mono θ0 θ1 m) (Rat.pow_nonneg θ0) (by grind))) n7
  have r1 : ((qs : Rat) * b) ^ 2 ≤ (Q * b) ^ 2 := pow_mono v0 v1 2
  have r2 := Rat.mul_le_mul_of_nonneg_right r1 l0
  have p0 : (0 : Rat) ≤ p := Levels.nn
  have c0 : (0 : Rat) ≤ c := Levels.nn
  have m0 : (0 : Rat) ≤ m := Levels.nn
  have r3 : (1 + 1 / (1 / 1025)) * (9 * ((qs : Rat) * b) ^ 2 * C.P.lam) ≤ (2 : Rat) ^ 41 * 2 ^ 128 := by
    rw [show (1 + 1 / (1 / 1025) : Rat) = 1026 by decide +kernel] at *; grind
  have r4 := Rat.mul_le_mul_of_nonneg_right r3 p0
  have u := mul_le_mul' θ1 v1 v0 (Rat.le_trans θ0 θ1)
  have uc := Rat.mul_le_mul_of_nonneg_right (Rat.le_trans θ1 n5) c0
  have k0 : (0 : Rat) ≤ (2 ^ C.P.lam)⁻¹ := inv_nn (Levels.two _)
  have mp := Rat.mul_nonneg (Rat.mul_nonneg m0 p0) p0
  have mc : (c : Rat) ≤ m * c := by
    have := Rat.mul_le_mul_of_nonneg_right (Levels.cast m1) c0; simpa using this
  generalize 2 * (qs : Rat) * b * (C.P.lam * qs * b / 2 ^ 128) ^ m / (fact (m + 1) : Rat) = x at *
  generalize (C.P.lam : Rat) * qs * b / 2 ^ 128 = θ at *
  generalize (C.P.lam : Rat) * Q * b / 2 ^ 128 = θ' at *
  have f1 : (1 + 1 / 2 ^ 10) * (32 * m * p * p + 4 * m * c + 2.02 * θ * (c + qs * b)) + 3 ≤
      1.001 * C.P.lam * (p * p + c / 8) + (2 : Rat) ^ 30 := by
    rw [el]; grind
  have f2 : (1 + 1 / (1 / 1025)) * (9 * ((qs : Rat) * b) ^ 2 * C.P.lam * p / 2 ^ (C.P.lam + 128)) ≤
      2 ^ 41 * p / 2 ^ C.P.lam := by
    have := Rat.mul_le_mul_of_nonneg_right r4 k0
    rw [Lean.Grind.Semiring.pow_add, Rat.div_def _ (_ * _), Rat.inv_mul_rev, Rat.div_def _ (2 ^ C.P.lam)]
    generalize ((2 : Rat) ^ C.P.lam)⁻¹ = k at *
    generalize ((qs : Rat) * b) ^ 2 = w at *
    rw [show (1 + 1 / (1 / 1025) : Rat) = 1026 by decide +kernel] at *
    grind
  have f3 := Rat.mul_le_mul_of_nonneg_right f1 k0
  generalize (1 + 1 / (1 / 1025)) * (9 * ((qs : Rat) * b) ^ 2 * C.P.lam * p / 2 ^ (C.P.lam + 128)) = r at *
  simp only [Rat.div_def _ (2 ^ C.P.lam)] at *
  generalize ((2 : Rat) ^ C.P.lam)⁻¹ = k at *
  grind

end Faest.QI

namespace Faest
open QI

theorem qIdealMU : QIdealMU := by
  intro s T w d B p c qs n hc hq hn
  have hP : Ctx.ParamsOK (faest s T w).P := s.paramsOK
  refine ⟨fun b K m η hb h50 hf hK hm hη => general hP hc hq hn hb h50 hf hK hm hη, fun h64 hb => ?_⟩
  have hN := numbers s T w
  dsimp only at hN
  generalize faest s T w = C at *
  have v := value (p := p) (c := c) hN h64
  obtain ⟨n1, n2, n3, -⟩ := hN
  have hf := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h64)) n2
  have hl := hP.lam_ge
  have g := general hP hc hq hn hb n1 hf (K := C.P.lam) (m := C.P.lam / 32) (by omega) (by omega)
    (η := 1 / 1025) (by decide +kernel)
  have u : 0 ≤ C.qicmProb B fun _ => C.muOracle false := Prog.expect_nonneg _ fun _ => probQROM_nonneg _
  have γ := Rat.le_trans (Rat.mul_le_mul_of_nonneg_left (Ideal.Mu.gamma_le h64 n2) (by decide +kernel)) n3
  have := Rat.mul_le_mul_of_nonneg_right γ
    (Rat.add_nonneg u (eps_nn (C := C) (K := C.P.lam) (m := C.P.lam / 32) (b := C.P.tau * C.muBlocks) (qs := qs) (p := p) (c := c)))
  grind

end Faest
