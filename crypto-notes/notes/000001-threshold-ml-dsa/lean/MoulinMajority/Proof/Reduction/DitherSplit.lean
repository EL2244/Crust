import MoulinMajority.Proof.Reduction.DitherForm
open Moulin.Proof
noncomputable section
namespace MoulinMajority.Reduction.Dither
open Moulin.Proof Moulin.Proof.Chain Moulin.Proof.Chain.Dither MoulinMajority.IdealSigner
open Moulin.Proof.Box hiding Use Use.Value Use.block use Step Step.Value Step.use step Call Call.Reply Call.isOra Call.ora Call.key Call.under answer signs Caller
open Classical Function Shared.Games Common
open scoped ENNReal
open Shared.Gauss (Chal)
variable (s : Pair) (A : Mat)

variable {A} {cls : Moulin.Proof.Class}

variable {C : Caps} {g : Bytes → Out} {pk : PK} {n : ℕ} {i : Fin 4}
theorem split_first (m Wq) : LocLe (unseen cls.row s pk.A i) (stripped i) (ditherWeight C n)
    (first1 C (muOf g pk m) (real1 g cls.row pk m Wq)) (first1 C (muOf g pk m) (split1 g cls.row pk m Wq)) := by
  refine le_first (keeps_unseen _ _ _ i) (keeps_stripped i) fun Ψ Ψ' H τ mus set h _ => ?_
  rw [mean_made _ h, stripped, mean_pure, split1, mean_map, ← mean_mul]
  refine mean_mono _ fun w _ => ?_
  have := H (some w) { τ with stage := .opened (muOf g pk m set) w (pickOf g cls.row pk.A set (muOf g pk m set) (enc' 14 (w + Wq))) }
    (muOf g pk m set :: mus) set
  rw [mean_opened _ rfl, stripped, mean_pure] at this
  refine le_of_eq_of_le (mean_congr _ fun u _ => mean_congr _ fun y hy => ?_) this
  have e : image pk.A (back cls.row τ y) = w := (image_back ..).trans (by_contra fun n => hy (blur_off n))
  simp only [real1, mean_pure, e]
  rfl
theorem split_step (C : Caps) (g) (cls : Moulin.Proof.Class) (rho A s u) (G : Good cls A) :
    Dither.Step (unseen cls.row s A) stripped (ditherWeight C) (ans (code C .real s cls.row ⟨rho, A, high (image A s)⟩ (image A s)) g u)
      (ans (code C .split s cls.row ⟨rho, A, high (image A s)⟩ (image A s)) g u) :=
  let pk : PK := ⟨rho, A, high (image A s)⟩
  step_form (a := ans (code C .real s cls.row pk (image A s)) g) (a' := ans (code C .split s cls.row pk (image A s)) g)
    (real_form C g s _ _ _) (split_form C g s _ _ _)
    (exact_split s G C) (fun _ m Wq _ => split_first s (pk := pk) m Wq) (fun _ c _ => split_second s c)
    (fun _ _ => split_third s (pk := pk)) u
end MoulinMajority.Reduction.Dither
