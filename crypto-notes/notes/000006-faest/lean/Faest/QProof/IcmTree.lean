import Faest.QProof.IcmTreeA
import Faest.QProof.IcmTreeC
import Faest.QProof.IcmMu
/-! A2* in the quantum ideal-cipher model. -/
namespace Faest.QI.Tr
open Prog hiding pure bind
open Ideal Ctx
variable {C : Ctx} {d : Nat} {B : C.QAdv C.TreeSig d Bool} {p c qs b K m : Nat}

theorem valG_range (H g E) : 0 ≤ valG C H g B E ∧ valG C H g B E ≤ 1 := by
  refine ⟨runC_nonneg (fun a s => (Kb_QF a s).nonneg) .., Rat.le_trans (runC_le_mul (c := 1) (by decide)
    (fun a s ψ => by rw [Rat.one_mul]; exact (Kb_QF a s).le ψ) ..) ?_⟩
  rw [Rat.one_mul]; exact qn_qinit

theorem prob_large (O : C.Ciph → (q : TreeQ C) → Prog C.O (C.TreeSig.R q)) : ∃ N, ∀ L, Covers L N →
    C.qicmProb B O = E0 L fun H => icm fun E => valG C H (O E) B E := by
  obtain ⟨N, h⟩ := expect_large (idealCipher C.P.lam 128) fun E => (B.given E).lift (O E)
  refine ⟨N, fun L hL => (h L hL).trans (Es_congr fun H => ?_)⟩
  exact congrArg _ (funext fun E => run_lift (S := C.TreeSig) H (O E) E B _ _)

def eps (C : Ctx) (K m b qs p c : Nat) : Rat :=
  (32 * (m + 1) * p * p + 4 * (m + 1) * c + 2 * (K * qs * b / 2 ^ 128 : Rat) * (c + qs * b)) / 2 ^ C.P.lam +
    2 * qs * b * (K * qs * b / 2 ^ 128 : Rat) ^ m / (Ctx.fact (m + 1) : Rat)

theorem fixed (hP : ParamsOK C.P) {H} (h : Hyp C H B p c qs b K) (hm : 1 ≤ m) {η : Rat} (hη : 0 < η) :
    icm (fun E => valG C H (C.treeRealE E) B E) ≤ gammaHidden b b qs *
      ((1 + η) * (icm (valG C H C.treeIdeal B) + eps C K m b qs p c) +
        (1 + 1 / η) * (8 * (qs * b) ^ 2 * K * p / 2 ^ (C.P.lam + 128))) := by
  have g := gamma_ge h.few
  have e : icm (valT C H B) ≤ icm (valG C H C.treeIdeal B) +
      (32 * (m + 1) * p * p + 4 * (m + 1) * c) / 2 ^ C.P.lam +
        2 * qs * b * (K * qs * b / 2 ^ 128 : Rat) ^ m / (fact (m + 1) : Rat) := by
    refine Rat.le_trans (icm_mono fun E hE => treeC hP h m hm hE) (Std.le_of_eq ?_)
    unfold icm
    rw [expect_add, expect_add, expect_const, expect_const]
  refine Rat.le_trans (treeA hP h hη) (Rat.mul_le_mul_of_nonneg_left ((Rat.add_le_add_right).2
    (Rat.mul_le_mul_of_nonneg_left ?_ (by grind))) (by grind))
  simp only [eps, fact_eq, Rat.div_def] at e ⊢
  grind

theorem eps_nn : 0 ≤ eps C K m b qs p c := by
  have θ0 : (0 : Rat) ≤ K * qs * b / 2 ^ 128 := quot_nn (Rat.mul_nonneg (Rat.mul_nonneg Levels.nn Levels.nn) Levels.nn) _
  have n2 (a b : Nat) : (0 : Rat) ≤ a * b := Rat.mul_nonneg Levels.nn Levels.nn
  simp only [eps, fact_eq]
  refine Rat.add_nonneg (quot_nn ?_ _) (third_nn θ0 (show (0 : Rat) ≤ 2 * qs * b by have := n2 qs b; grind) m)
  have h1 := Rat.mul_nonneg (n2 m p) (@Levels.nn p)
  have h2 := n2 m c
  have h4 := n2 p p
  have h5 := @Levels.nn c
  have h3 := Rat.mul_nonneg θ0 (Rat.add_nonneg (@Levels.nn c) (n2 qs b))
  generalize (K : Rat) * qs * b / 2 ^ 128 = θ at *
  grind

theorem r_nn {η : Rat} (hη : 0 < η) : (0 : Rat) ≤ (1 + 1 / η) * (8 * (qs * b) ^ 2 * K * p / 2 ^ (C.P.lam + 128)) :=
  Rat.mul_nonneg (by have := one_div_pos hη; grind) (quot_nn (Rat.mul_nonneg (Rat.mul_nonneg
    (Rat.mul_nonneg (by decide) (pow_two_nonneg _)) Levels.nn) Levels.nn) _)

theorem general (hP : ParamsOK C.P) (hc : B.Calls p c) (hq : B.Asks C.isTree qs) (hn : B.Asks C.isWideTree 0)
    (hb : C.bStar < 2 ^ 128) (hf : qs * C.bStar * C.bStar < 2 ^ 128) (hK : 1 ≤ K) (hm : 1 ≤ m) {η : Rat} (hη : 0 < η) :
    C.qicmProb B C.treeRealE ≤ gammaHidden C.bStar C.bStar qs *
      ((1 + η) * (C.qicmProb B (fun _ => C.treeIdeal) + eps C K m C.bStar qs p c) +
        (1 + 1 / η) * (8 * (qs * C.bStar) ^ 2 * K * p / 2 ^ (C.P.lam + 128))) + C.deltaK K := by
  obtain ⟨N1, h1⟩ := prob_large (B := B) C.treeRealE
  obtain ⟨N2, h2⟩ := prob_large (B := B) fun _ => C.treeIdeal
  obtain ⟨N3, h3⟩ := E0_spread hP K
  obtain ⟨L, -, hL⟩ := exists_covers (N1 + N2 + N3)
  rw [h1 L (hL.mono (by omega)), h2 L (hL.mono (by omega))]
  have g : 0 ≤ gammaHidden C.bStar C.bStar qs := by have := gamma_ge hf; grind
  refine Rat.le_trans (h3 L (hL.mono (by omega)) _ _ (fun H => expect_le _ fun E => (valG_range ..).2)
    (fun H => Rat.mul_nonneg g (Rat.add_nonneg (Rat.mul_nonneg (by grind)
      (Rat.add_nonneg (expect_nonneg _ fun E => (valG_range ..).1) eps_nn)) (r_nn hη)))
    fun H hH => fixed hP ⟨hc, hq, hn, hf, hb, hK, fun _ _ w => callOK hP hH w⟩ hm hη) (Std.le_of_eq ?_)
  unfold E0
  rw [Es_mul_left, Es_add, Es_mul_left, Es_add, Es_of_free (free_const (fun _ => True) _) (fun _ _ => trivial),
    Es_of_free (free_const (fun _ => True) _) (fun _ _ => trivial)]
  rfl

def Numbers (C : Ctx) (b Q m : Nat) : Prop :=
  let θ : Rat := C.P.lam * Q * b / 2 ^ 128
  b < 2 ^ 128 ∧ Q * b * b < 2 ^ 128 ∧ gammaHidden b b Q * (1 + 1 / 1025) ≤ 1 + 1 / 2 ^ 10 ∧
    gammaHidden b b Q ≤ 1 + 1 / 2 ^ 10 ∧ 32 * m = C.P.lam ∧ 1 ≤ m ∧ θ ≤ 1 / 2 ^ 20 ∧
    2 * θ * (Q * b) ≤ 0.99 * 2 ^ 31 ∧ 2 * Q * b * θ ^ m / (fact (m + 1) : Rat) ≤ 8 / 2 ^ C.P.lam ∧
    1028 * (8 * (Q * b) ^ 2 * C.P.lam) ≤ (2 : Rat) ^ 43 * 2 ^ 128 ∧ C.deltaK C.P.lam ≤ 1 / 2 ^ C.P.lam

instance (C b Q m) : Decidable (Numbers C b Q m) := by unfold Numbers; infer_instance

theorem numbers (s T w) : let C := faest s T w; Numbers C C.bStar (2 ^ 64) (C.P.lam / 32) := by
  show let C := faest s (Levels.T0 _) false; Numbers C C.bStar (2 ^ 64) (C.P.lam / 32)
  clear T; cases s <;> decide +kernel

theorem value {Q : Nat} (hN : Numbers C b Q m) (h64 : qs ≤ Q) :
    (1 + 1 / 2 ^ 10) * eps C C.P.lam m b qs p c + (1 + 1 / 2 ^ 10) *
      ((1 + 1 / (1 / 1025)) * (8 * (qs * b) ^ 2 * C.P.lam * p / 2 ^ (C.P.lam + 128))) + C.deltaK C.P.lam ≤
      C.qidealTree p c := by
  obtain ⟨-, -, -, -, n4, m1, n5, n6, n7, n8, n9⟩ := hN
  simp only [eps, qidealTree, fact_eq]
  have l0 : (0 : Rat) ≤ C.P.lam := Levels.nn
  have el : (C.P.lam : Rat) = 32 * m := by rw [← n4]; push_cast; rfl
  have v0 : (0 : Rat) ≤ qs * b := Rat.mul_nonneg Levels.nn Levels.nn
  have v1 : (qs : Rat) * b ≤ Q * b := by
    have := Levels.cast (Nat.mul_le_mul_right b h64); push_cast at this; exact this
  have θ0 : (0 : Rat) ≤ C.P.lam * qs * b / 2 ^ 128 := quot_nn (by rw [Rat.mul_assoc]; exact Rat.mul_nonneg l0 v0) _
  have θ1 : (C.P.lam : Rat) * qs * b / 2 ^ 128 ≤ C.P.lam * Q * b / 2 ^ 128 := Levels.div (Levels.two _) (by
    rw [Rat.mul_assoc, Rat.mul_assoc]; exact Rat.mul_le_mul_of_nonneg_left v1 l0)
  have t : 2 * (qs : Rat) * b * (C.P.lam * qs * b / 2 ^ 128) ^ m / (fact (m + 1) : Rat) ≤ 8 / 2 ^ C.P.lam :=
    Rat.le_trans (Levels.div (Rat.natCast_pos.2 (fact_pos _))
      (mul_le_mul' (by grind) (pow_mono θ0 θ1 m) (Rat.pow_nonneg θ0) (by grind))) n7
  have r1 : ((qs : Rat) * b) ^ 2 ≤ (Q * b) ^ 2 := pow_mono v0 v1 2
  have r2 := Rat.mul_le_mul_of_nonneg_right r1 l0
  have r0 := Rat.mul_nonneg (pow_two_nonneg ((qs : Rat) * b)) l0
  have p0 : (0 : Rat) ≤ p := Levels.nn
  have c0 : (0 : Rat) ≤ c := Levels.nn
  have m0 : (0 : Rat) ≤ m := Levels.nn
  have r3 : (1 + 1 / 2 ^ 10) * (1026 * (8 * ((qs : Rat) * b) ^ 2 * C.P.lam)) ≤ (2 : Rat) ^ 43 * 2 ^ 128 := by grind
  have r4 := Rat.mul_le_mul_of_nonneg_right r3 p0
  have u := mul_le_mul' θ1 v1 v0 (Rat.le_trans θ0 θ1)
  have uc := Rat.mul_le_mul_of_nonneg_right (Rat.le_trans θ1 n5) c0
  have k0 : (0 : Rat) ≤ (2 ^ C.P.lam)⁻¹ := inv_nn (Levels.two _)
  have mp := Rat.mul_nonneg (Rat.mul_nonneg m0 p0) p0
  have pp := Rat.mul_nonneg p0 p0
  have mc := Rat.mul_nonneg m0 c0
  generalize 2 * (qs : Rat) * b * (C.P.lam * qs * b / 2 ^ 128) ^ m / (fact (m + 1) : Rat) = x at *
  generalize (C.P.lam : Rat) * qs * b / 2 ^ 128 = θ at *
  generalize (C.P.lam : Rat) * Q * b / 2 ^ 128 = θ' at *
  have f1 : (1 + 1 / 2 ^ 10) * (32 * (m + 1) * p * p + 4 * (m + 1) * c + 2 * θ * (c + qs * b)) + 10 ≤
      1.001 * (C.P.lam + 32) * (p * p + c / 8) + (2 : Rat) ^ 31 := by
    rw [el]; grind
  have f2 : (1 + 1 / 2 ^ 10) * ((1 + 1 / (1 / 1025)) * (8 * ((qs : Rat) * b) ^ 2 * C.P.lam * p / 2 ^ (C.P.lam + 128))) ≤
      2 ^ 43 * p / 2 ^ C.P.lam := by
    have := Rat.mul_le_mul_of_nonneg_right r4 k0
    rw [Lean.Grind.Semiring.pow_add, Rat.div_def _ (_ * _), Rat.inv_mul_rev, Rat.div_def _ (2 ^ C.P.lam)]
    generalize ((2 : Rat) ^ C.P.lam)⁻¹ = k at *
    generalize ((qs : Rat) * b) ^ 2 = w at *
    rw [show (1 + 1 / (1 / 1025) : Rat) = 1026 by decide +kernel] at *
    grind
  have f3 := Rat.mul_le_mul_of_nonneg_right f1 k0
  generalize (1 + 1 / 2 ^ 10) * ((1 + 1 / (1 / 1025)) * (8 * ((qs : Rat) * b) ^ 2 * C.P.lam * p / 2 ^ (C.P.lam + 128))) = r at *
  simp only [Rat.div_def _ (2 ^ C.P.lam)] at *
  generalize ((2 : Rat) ^ C.P.lam)⁻¹ = k at *
  grind

end Faest.QI.Tr

namespace Faest
open QI Tr

theorem qIdealTree : QIdealTree := by
  intro s T w d B p c qs hc hq hn
  have hP : Ctx.ParamsOK (faest s T w).P := s.paramsOK
  have hN := Tr.numbers s T w
  dsimp only at hN
  refine ⟨fun K m η hf hK hm hη => Tr.general hP hc hq hn hN.1 hf hK hm hη, fun h64 => ?_⟩
  generalize faest s T w = C at *
  have v := Tr.value (p := p) (c := c) hN h64
  obtain ⟨n1, n2, n3, n4, -⟩ := hN
  have hf := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h64)) n2
  have hl := hP.lam_ge
  have g := Tr.general hP hc hq hn n1 hf (K := C.P.lam) (m := C.P.lam / 32) (by omega) (by omega)
    (η := 1 / 1025) (by decide +kernel)
  have u : 0 ≤ C.qicmProb B fun _ => C.treeIdeal := Prog.expect_nonneg _ fun _ => probQROM_nonneg _
  have γ0 := Ideal.Mu.gamma_le h64 n2
  have γ := Rat.le_trans (Rat.mul_le_mul_of_nonneg_right γ0 (by decide +kernel)) n3
  have a := Rat.mul_le_mul_of_nonneg_right γ
    (Rat.add_nonneg u (Tr.eps_nn (C := C) (K := C.P.lam) (m := C.P.lam / 32) (b := C.bStar) (qs := qs) (p := p) (c := c)))
  have a' := Rat.mul_le_mul_of_nonneg_right (Rat.le_trans γ0 n4)
    (r_nn (C := C) (qs := qs) (b := C.bStar) (K := C.P.lam) (p := p) (η := 1 / 1025) (by decide +kernel))
  generalize (1 + 1 / (1 / 1025)) * (8 * ((qs : Rat) * C.bStar) ^ 2 * C.P.lam * p / 2 ^ (C.P.lam + 128)) = r at *
  grind

end Faest
