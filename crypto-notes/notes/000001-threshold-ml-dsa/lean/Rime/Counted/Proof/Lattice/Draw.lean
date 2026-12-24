import Rime.Counted.Proof.Lattice.Use
import Rime.Counted.Proof.Library.Potential.State
open Cost Rime.Constants Rime.Counted.Library.Programs
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option exponentiation.threshold 2100
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 8000
namespace Rime.Counted.Lattice
open Classical Finset Function Common Cost.Val
open Rime
open Rime.Core (Cover Write Kept Try Att State)
open Common (Bytes Mat Vec Fq Out Pair Prog P unif call sample each take w1Encode sampleInBall scale)
open Cost.Data (code)
open Rime.Counted.Library.Tables (Tab Since)
open Rime.Counted.Steering (len hashAt light len_sized)
open Rime.Counted.Steering.In (cellsAt)
open Common (gauss)
open Rime.Constants (wide centre gaussAt)
variable {Q : Type} {R : Q → Type} {J : Port Q R} {E : Library} {δ : ENNReal} {v : Val} {c c' : Code} {b m m' : ℕ} {x : Caps} {φ : Fees}

def width (x : Caps) (two : Bool) (h : Fin 5) : ℝ := √((h + 1 : ℕ) * if two then (x.ρ.V : ℝ) else 32 * x.ρ.V)
abbrev short : _root_.Cost.Rep ℤ := coded fun z => |z| < 2 ^ 40
theorem abs_lt_of {u : ℤ} (h : (code u).size ≤ 43) : |u| < 2 ^ 40 := by
  have := (size_int u).1
  have : u.natAbs < 2 ^ 40 := Nat.size_le.1 (by omega)
  rw [Int.abs_eq_natAbs]; exact_mod_cast this
instance exNear [g : Gauss E x δ φ] {two : Bool} {h : Fin 5} {u : ℤ} {r} [H : Ev E v h r c m] [s : _root_.Cost.Sub r exact] [H' : Ev E v u (sized b) c' m']
    [l : Library.Programs.Le b 43] : _root_.Cost.Ex E δ J v (sample (gauss (width x two h) (u / (4 * x.ρ.L)))) short
      (.comp (.draw 4) (.pair (.num two.toNat) (.pair c c'))) (m + m' + φ.γ + 5) :=
  (Ex.from (((ev_num two.toNat 2 (by cases two <;> decide)).two (H.two H'))) fun _ ⟨_, _, e, p, _, _, e', p', p''⟩ => by
    subst e e'; rw [p.1, s.out _ _ p', p''.1]
    exact g.near Q R J two h u (abs_lt_of (p''.1 ▸ p''.2.trans l.out))).mono (fun _ _ => id) (by omega)
def around (x : Caps) (h : Fin 5) (S : Pair) : PMF Pair := gaussAt (width x false h) (width x true h)
  (fun i => (-(4 * S.1 i) : ℤ) / (4 * x.ρ.L), fun i => (-S.2 i : ℤ) / (4 * x.ρ.L))
theorem wide_eq (h : Fin 5) (k : Challenge) (e : Pair) :
    Constants.wide (h + 1) x.ρ.V (centre x.ρ.L k e) = around x h (scale k e.1, scale k e.2) := by
  unfold Constants.wide around centre width
  congr 2 <;> funext i <;> push_cast
  exacts [by rw [← mul_neg, mul_div_mul_left _ _ (by norm_num)], rfl]
instance {h S r} [H : _root_.Cost.Ex E δ J v (sample ((each _ fun i => gauss (width x false h) ((-(4 * S.1 i) : ℤ) / (4 * x.ρ.L))) >>= fun y =>
    (each _ fun i => gauss (width x true h) ((-S.2 i : ℤ) / (4 * x.ρ.L))) >>= fun z => (pure (y, z) : PMF Pair))) r c m] :
    _root_.Cost.Ex E δ J v (sample (around x h S)) r c m := H
variable (x) in
theorem around_made : Made 1200 fun c => ∀ E δ φ [Gauss E x δ φ] (Q : Type) (R : Q → Type) (J : Port Q R) (z : Fin 5 × Pair) w,
    both exact (pairOf 35) z w → _root_.Cost.Ex E δ J w (sample (around x z.1 z.2)) (pairs 40) c (1200000 + 2816 * φ.γ) := by
  apply Exists.intro; refine ⟨fun E δ φ _ Q R J z w h => ?_, ?_⟩
  · have : Has _ z w := ⟨h⟩; have : Library.Programs.Le (wd 4 + 2 + 35 + 1) 43 := ⟨by decide +kernel⟩
    have H : _root_.Cost.Ex E δ J w (sample (around x z.1 z.2)) (both (table short) (table short)) _ _ := inferInstance
    exact (H.recode fun y => Ev.storePair (a := 44) (a' := 44) (ev_id ⟨fun i => ⟨(y.ok.1 i).1, (y.ok.1 i).1 ▸ size_abs (y.ok.1 i).2⟩,
      fun i => ⟨(y.ok.2 i).1, (y.ok.2 i).1 ▸ size_abs (y.ok.2 i).2⟩⟩) ⟨fun i => (y.ok.1 i).2, fun i => (y.ok.2 i).2⟩).mono (fun _ _ => id)
      (by norm_num [wd_eq, size_log, Nat.mul_add]; omega)
  · exact Sized.out.trans (by decide +kernel)
variable (x) in
theorem wide_made : Made 4500 fun c => ∀ E δ φ [Gauss E x δ φ] (Q : Type) (R : Q → Type) (J : Port Q R) (z : Fin 5 × Challenge × Pair) w,
    both exact (both light (pairOf 24)) z w →
    _root_.Cost.Ex E δ J w (sample (Constants.wide (z.1 + 1) x.ρ.V (centre x.ρ.L z.2.1 z.2.2))) (pairs 40) c (wideSteps + 2816 * φ.γ) := by
  apply Exists.intro; refine ⟨fun E δ φ _ Q R J z w h => ?_, ?_⟩
  · have : Has _ z w := ⟨h⟩
    rw [wide_eq]
    exact (Ex.from (x := (z.1, scale z.2.1 z.2.2.1, scale z.2.1 z.2.2.2)) Ev.want ((around_made x).spec E δ φ Q R J _)).mono (fun _ _ => id)
      (by rw [wideSteps]; omega)
  · exact Sized.out.trans (by decide +kernel)
instance (priority := 1100) exWide [Gauss E x δ φ] {h : Fin 5} {k e r} [H : Ev E v (h, k, e) r c m] [s : _root_.Cost.Sub r (both exact (both light (pairOf 24)))] :
    _root_.Cost.Ex E δ J v (sample (Constants.wide (h + 1) x.ρ.V (centre x.ρ.L k e))) (pairs 40) (.comp (wide_made x).code c) (m + (wideSteps + 2816 * φ.γ) + 1) :=
  Ex.from H fun w p => (wide_made x).spec E δ φ Q R J (h, k, e) w (s.out _ _ p)
end Rime.Counted.Lattice
