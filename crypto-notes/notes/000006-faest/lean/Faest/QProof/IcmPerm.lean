import Faest.Spec.QIdealCipher
import Faest.QProof.IcmPermA
import Faest.QProof.IcmPermB
import Faest.QProof.IcmPermC
import Faest.QProof.IcmMu
/-! A2 against distinct blocks in the quantum ideal-cipher model. -/
namespace Faest.QI.Perm
open Prog hiding pure bind
open Ideal Ctx
variable {C : Ctx} {d : Nat} {B : C.QAdv C.MuSig d Bool} {p c qs n b K m : Nat}

theorem icm_close {κ n : Nat} {f g : Cipher κ n → Rat} {a : Rat} (h : ∀ E, Valid E → Close (f E) (g E) a) :
    Close (icm f) (icm g) a := by
  have h1 := icm_mono (f := f) (g := fun E => g E + a) fun E hE => by have := (h E hE).1; grind
  have h2 := icm_mono (f := g) (g := fun E => f E + a) fun E hE => by have := (h E hE).2; grind
  unfold icm at *
  rw [expect_add, expect_const] at h1 h2
  constructor <;> grind

theorem fixed {H} (h : Hyp C H B p c qs n b K) (m : Nat) :
    let real := icm fun E => valF C H (C.muReal E) B E
    let perm := icm fun E => valF C H C.muPerm B E
    let ε := C.qepsMu K m b qs p c + qs * b * b / 2 ^ (C.P.lam + 128)
    let rr : Rat := 9 * (qs * b) ^ 2 * K * p / 2 ^ (C.P.lam + 128)
    (∀ R ≥ 0, rr ≤ R * R → real ≤ perm + (ε + R) ∧ perm ≤ real + (ε + R)) ∧ Tri real (perm + ε) 1 rr := by
  intro real perm ε rr
  obtain ⟨a1, a2⟩ := permA h
  obtain ⟨b1, b2⟩ := icm_close fun E hE => permB h (E := E) hE
  obtain ⟨c1, c2⟩ := icm_close fun E hE => permC h m (E := E) hE
  have s : ε = ((32 * m * p * p + 4 * m * c) / 2 ^ C.P.lam +
      2 * qs * b * (K * qs * b / 2 ^ 128 : Rat) ^ m / (fact (m + 1) : Rat)) +
      2.02 * (K * qs * b / 2 ^ 128 : Rat) * (c + qs * b) / 2 ^ C.P.lam + qs * b * b / 2 ^ (C.P.lam + 128) := by
    simp only [ε, qepsMu, fact_eq, Rat.div_def]; grind
  rw [s]
  change icm (valS C H (hRes C H) B) - icm (valS C H (hOut C H) B) ≤ _ at b1
  change icm (valS C H (hOut C H) B) - icm (valS C H (hRes C H) B) ≤ _ at b2
  change icm (valS C H (hOut C H) B) - perm ≤ _ at c1
  change perm - icm (valS C H (hOut C H) B) ≤ _ at c2
  generalize 2.02 * (K * qs * b / 2 ^ 128 : Rat) * (c + qs * b) / 2 ^ C.P.lam = y at *
  generalize ((32 : Rat) * m * p * p + 4 * m * c) / 2 ^ C.P.lam +
      2 * qs * b * (K * qs * b / 2 ^ 128 : Rat) ^ m / (fact (m + 1) : Rat) = x at *
  generalize (qs : Rat) * b * b / 2 ^ (C.P.lam + 128) = z at *
  refine ⟨fun R hR hrr => ?_, a2.right (by grind)⟩
  obtain ⟨u, v⟩ := a1 R hR hrr
  change real - _ ≤ _ at u
  change _ - real ≤ _ at v
  constructor <;> grind

theorem lift_le (hP : ParamsOK C.P) (O O' : C.Ciph → (q : MuQ C) → Prog C.O (C.MuSig.R q)) {w a : Rat} (hw : 0 ≤ w) (ha : 0 ≤ a)
    (h : ∀ H, Spread C K H → icm (fun E => valF C H (O E) B E) ≤ w * icm (fun E => valF C H (O' E) B E) + a) :
    C.qicmProb B O ≤ w * C.qicmProb B O' + a + C.deltaK K := by
  obtain ⟨N1, h1⟩ := prob_large (B := B) O
  obtain ⟨N2, h2⟩ := prob_large (B := B) O'
  obtain ⟨N3, h3⟩ := E0_spread hP K
  obtain ⟨L, -, hL⟩ := exists_covers (N1 + N2 + N3)
  rw [h1 L (hL.mono (by omega)), h2 L (hL.mono (by omega))]
  refine Rat.le_trans (h3 L (hL.mono (by omega)) _ _ (fun H => expect_le _ fun E => (valF_range ..).2)
    (fun H => Rat.add_nonneg (Rat.mul_nonneg hw (expect_nonneg _ fun E => (valF_range ..).1)) ha) h) (Std.le_of_eq ?_)
  unfold E0
  rw [Es_add, Es_mul_left, Es_of_free (free_const (fun _ => True) _) (fun _ _ => trivial)]
  rfl

end Faest.QI.Perm

namespace Faest
open QI QI.Perm

theorem qIdealMUPerm : QIdealMUPerm := by
  intro s T w d B p c qs n b K m hc hq hn hb h50 hK _
  have hP : Ctx.ParamsOK (faest s T w).P := s.paramsOK
  generalize faest s T w = C at *
  intro real perm ε rr
  have f (H) (hH : Spread C K H) := Perm.fixed (⟨hc, hq, hn, hb, h50, hK, hH⟩ : Hyp C H B p c qs n b K) m
  have ε0 : 0 ≤ ε := Rat.add_nonneg eps_nn (quot_nn (Rat.mul_nonneg (Rat.mul_nonneg Levels.nn Levels.nn) Levels.nn) _)
  have r0 : 0 ≤ rr := quot_nn (Rat.mul_nonneg (Rat.mul_nonneg
    (Rat.mul_nonneg (by decide) (pow_two_nonneg _)) Levels.nn) Levels.nn) _
  refine ⟨fun R hR hrr => ?_, fun η hη => ?_⟩
  · have u := lift_le (B := B) hP C.muReal (fun _ => C.muPerm) (w := 1) (a := ε + R) (by decide) (by grind)
      fun H hH => by rw [Rat.one_mul]; exact ((f H hH).1 R hR hrr).1
    have v := lift_le (B := B) hP (fun _ => C.muPerm) C.muReal (w := 1) (a := ε + R) (by decide) (by grind)
      fun H hH => by rw [Rat.one_mul]; exact ((f H hH).1 R hR hrr).2
    change real ≤ 1 * perm + _ + _ at u
    change perm ≤ 1 * real + _ + _ at v
    constructor <;> grind
  · have := Rat.mul_nonneg (show 0 ≤ 1 + η by grind) ε0
    have := Rat.mul_nonneg (show 0 ≤ 1 + 1 / η by have := one_div_pos hη; grind) r0
    have u := lift_le (B := B) hP C.muReal (fun _ => C.muPerm) (w := 1 + η) (a := (1 + η) * ε + (1 + 1 / η) * rr)
      (by grind) (by grind) fun H hH => Rat.le_trans ((f H hH).2 η hη) (Std.le_of_eq (by
        show (1 + η) * (_ + ε) + (1 + 1 / η) * (1 * 1 * rr) = _; grind))
    change real ≤ (1 + η) * perm + _ + _ at u
    grind

end Faest
