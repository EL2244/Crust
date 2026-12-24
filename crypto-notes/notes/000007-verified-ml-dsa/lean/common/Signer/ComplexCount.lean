import Signer.ComplexPins
import Quant.Pin
import Pins.SignerDef
/-! What SecureC gives on rational adversaries, and the complex structure of instruments and runs. -/
namespace MlDsa.Signer
open Skel Skel.Q Skel.QL Classical Lean.Grind
open Problems (Y)
open Sig.Real (ofRat)

section
variable {X Q A α β σ : Type} {R : Reg X Y}
theorem insC_iff (l : List β) (P S) : (∃ I : InsC R β, I.l = l ∧ I.P = P ∧ I.S = S) ↔
    ∀ v, rsum l (fun o => nrmC (appC (P o) (S o) v)) ≤ nrmC v :=
  ⟨fun ⟨I, a, b, c⟩ => a ▸ b ▸ c ▸ I.le, fun h => ⟨⟨l, P, S, h⟩, rfl, rfl, rfl⟩⟩
theorem run_phase [DecidableEq X] (h : X → Y) (st : Step σ Q A) (g : α × σ → Rat) (T : CP R Q A α) (v : VC R) (s : σ) :
    T.run h st g (fun b => - v.2 b, v.1) s = T.run h st g v s := by
  have n : ∀ (M) (w : VR R) b, appR R M (fun b => - w b) b = - appR R M w b := fun M w b => by
    have := rsum_mul (-1) (fun c => M b c * w c) R.uB
    have e : appR R M (fun b => - w b) b = rsum R.uB fun c => -1 * (M b c * w c) := rsum_congr fun _ _ => by grind
    rw [e, this]; unfold appR; grind
  induction T generalizing v s with
  | ret x =>
    have : nrmR R (fun b => - v.2 b) = nrmR R v.2 := rsum_congr fun _ _ => by grind
    simp only [CP.run, nrmC, this]; grind
  | ask q k ih => simp only [CP.run, ih]
  | coin d k ih => simp only [CP.run, ih]
  | meas I k ih =>
    refine rsum_congr fun o _ => Eq.trans (congrArg (CP.run h st g (k o) · s) ?_) (ih o (appC (I.P o) (I.S o) v) s)
    exact Prod.ext (funext fun b => by simp only [appC, n]; grind) (funext fun b => by simp only [appC, n]; grind)
  | qry u k ih => exact ih (orcR R (over u h) v.1, orcR R (over u h) v.2) s
theorem budget_mono {c : Q → Nat} {cq n m : Nat} {T : RP R Q A α} (h : T.Budget c cq n) (e : n ≤ m) : T.Budget c cq m := by
  induction T generalizing n m with
  | ret x => trivial
  | ask q k ih => exact ⟨Nat.le_trans h.1 e, fun a => ih a (h.2 a) (by omega)⟩
  | coin d k ih => exact fun b hb => ih b (h b hb) e
  | meas I k ih => exact fun o => ih o (h o) e
  | qry u k ih => exact ⟨Nat.le_trans h.1 e, ih h.2 (by omega)⟩
end

theorem countsStd {X : Type} (U F) (run : X → Exec) (off red) (x : X) (h : Std.SecureQ U F run off red) (G q g) :
    Target.CountedQ U (all q 0 0) (red G (Quant.calls (.ofProg .fail) q) g).toQRed :=
  have z : ∀ c cq, (Quant.calls (.ofProg .fail) q : QP G (Cmd × X) Ans Forgery).Budget c cq (cq * q) := fun _ cq =>
    Quant.Pin.calls_budget cq q
  ((h false G _ x q 0 0 1 (by decide) (Quant.Pin.calls_plain q) (by simpa using z _ 0) (by simpa using z _ 1) (by simpa using z _ 0)
    (by simpa using z _ 0)).2 g).1

variable {X : Type} {run : X → Exec} {off : X → Cmd → Nat} {red} (x : X) (h : SecureC run off red)
include h
include x in
theorem countsC (G q g M t sb) : let B := red _ (toComplex (Quant.calls (.ofProg .fail) q : QP G _ _ _)).real g
    (B.short M).Budget (fun _ => 1) 1 (q + 2 ^ 19) ∧ (B.dist M t).Budget (fun _ => 1) 1 (q + 2 ^ 19) ∧
      (B.solve sb M t).Budget (fun _ => 1) 1 (q + 2 ^ 19) := by
  have z : ∀ c cq, (toComplex (Quant.calls (.ofProg .fail) q : QP G (Cmd × X) Ans Forgery)).Budget c cq (cq * q) := fun c cq =>
    (budget_complex ..).2 (Quant.Pin.calls_budget cq q)
  have a := (h false G _ x q q 0 0 1 (by decide) ((plain_complex _).2 (Quant.Pin.calls_plain q)) (by simpa using z _ 0)
    (by simpa using z _ 1) (by simpa using z _ 1) (Nat.le_refl q) (by simpa using z _ 0) (by simpa using z _ 0)).2 g |>.1 M
  have e : all q 0 0 ≤ q + 2 ^ 19 := by unfold all; omega
  exact ⟨budget_mono a.1 e, budget_mono (a.2 t).1 e, budget_mono ((a.2 t).2 sb) e⟩
theorem levelsC (s G) (A : QP G (Cmd × X) Ans Forgery) (a : Quant.Plain A)
    (b : A.Budget (fun c => off c.2 c.1) 0 0) (c : A.Budget (·.1.isXof) 1 (2 ^ 100)) (c' : A.Budget (fun _ => 0) 1 (2 ^ 64))
    (d : A.Budget (·.1.isMake) 0 (2 ^ 10)) (e : A.Budget (·.1.isSign) 0 (2 ^ 64)) :
    ofRat (succ run s (A.den fun U => (lift U).mapQ (·, x))) ≤
      rsum (List.range (2 ^ 10)) (fun g => ofRat (2 * (1 + 1 / 2 ^ 60)) * (red _ (toComplex A).real g).adv s + ofRat (1 / 2 ^ 124)) ∧
    ∀ g M t sb, let B := red _ (toComplex A).real g
      (B.short M).Budget (fun _ => 0) 1 (2 ^ 64) ∧ (B.dist M t).Budget (fun _ => 0) 1 (2 ^ 64) ∧
        (B.solve sb M t).Budget (fun _ => 0) 1 (2 ^ 64) ∧ (B.solve sb M t).Budget (fun _ => 1) 1 (2 ^ 101) := by
  obtain ⟨z, w⟩ := h s G _ x _ _ _ _ 1 (by decide) ((plain_complex _).2 a) ((budget_complex ..).2 b) ((budget_complex ..).2 c)
    ((budget_complex ..).2 c') (by decide) ((budget_complex ..).2 d) ((budget_complex ..).2 e)
  refine ⟨?_, fun g M t sb => ⟨((w g).2 M).1, (((w g).2 M).2 t).1, (((w g).2 M).2 t).2 sb,
    budget_mono ((((w g).1 M).2 t).2 sb) (by decide +kernel)⟩⟩
  clear w
  rw [odds_complex] at z
  refine Std.le_trans z (rsum_le fun g _ => ?_)
  have l : let c : Rat := all (2 ^ 100) (2 ^ 10) (2 ^ 64)
      (1 + 1) * (c / 2 ^ 255 + c ^ 2 / 2 ^ 396 + c ^ 3 / 2 ^ 448) + (1 + 1 / 1) * ((2 ^ 64 : Nat) : Rat) ^ 2 / 2 ^ 254 ≤ 1 / 2 ^ 124 := by
    decide +kernel
  replace l := Sig.Real.ofRat_le.2 l
  generalize ((all (2 ^ 100) (2 ^ 10) (2 ^ 64) : Nat) : Rat) = c at l ⊢
  generalize c / 2 ^ 255 + c ^ 2 / 2 ^ 396 + c ^ 3 / 2 ^ 448 = u, (1 + 1 / 1) * ((2 ^ 64 : Nat) : Rat) ^ 2 / 2 ^ 254 = y,
    (1 + 1 / 2 ^ 60 : Rat) = f, (1 / 2 ^ 124 : Rat) = m at l ⊢
  rw [show (2 : Rat) = 1 + 1 by decide +kernel]
  simp only [Sig.Real.ofRat_add, Sig.Real.ofRat_mul, Sig.Real.ofRat_one] at l ⊢
  grind
theorem restC_is (t G) (A : QP G (Cmd × X) Ans Forgery) (q s : Nat) (u : s ≤ q) (a : Quant.Plain A)
    (b : A.Budget (fun c => off c.2 c.1) 0 0) (c : A.Budget (·.1.isXof) 1 q) (c' : A.Budget (fun _ => 0) 1 s)
    (d : A.Budget (·.1.isMake) 0 (2 ^ 10)) (e : A.Budget (·.1.isSign) 0 (2 ^ 64)) :
    ofRat (succ run t (A.den fun U => (lift U).mapQ (·, x))) ≤
      rsum (List.range (2 ^ 10)) fun g => ofRat (2 * (1 + 1 / 2 ^ 60)) * (red _ (toComplex A).real g).adv t + ofRat (Test.restC q s) := by
  have z := (h t G _ x _ _ _ _ 1 (by decide) ((plain_complex _).2 a) ((budget_complex ..).2 b) ((budget_complex ..).2 c)
    ((budget_complex ..).2 c') u ((budget_complex ..).2 d) ((budget_complex ..).2 e)).1
  rw [odds_complex] at z
  refine Std.le_trans z (rsum_le fun g _ => ?_)
  unfold Test.restC
  generalize ((all q (2 ^ 10) (2 ^ 64) : Nat) : Rat) = c
  rw [show (1 + 1 / 1 : Rat) = 2 by decide +kernel]
  dsimp only
  generalize c / 2 ^ 255 + c ^ 2 / 2 ^ 396 + c ^ 3 / 2 ^ 448 = u, 2 * (s : Rat) ^ 2 / 2 ^ 254 = y, (1 + 1 / 2 ^ 60 : Rat) = f
  rw [show (2 : Rat) = 1 + 1 by decide +kernel]
  simp only [Sig.Real.ofRat_add, Sig.Real.ofRat_mul, Sig.Real.ofRat_one]
  grind
end MlDsa.Signer
