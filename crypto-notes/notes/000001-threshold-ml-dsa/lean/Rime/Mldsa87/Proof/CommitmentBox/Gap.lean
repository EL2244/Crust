import Rime.Mldsa87.Proof.CommitmentBox.GapCols
import Rime.Mldsa87.Proof.CommitmentBox.GapTwin
open Rime.Lemmas.Binding Rime.Lemmas.OneRound
noncomputable section
namespace Rime.Mldsa87.Tokens
open Classical Function Shared.Games Shared.GamesRime Common Rime.Mldsa87.Tokens.Gapping
open scoped ENNReal
open Rime.Lemmas.Binding (Ex Ex_map Ex_bind Ex_const Ex_comm)
open Rime.Lemmas.GadgetBinding (piPMF prodPMF)
namespace Gapping
variable {ρ : Row} {n : ℕ} {Cn : Type} [Fintype Cn] [Nonempty Cn] (O : Opener ρ Cn) (A : Mat) (w : Tok.Widths ρ)
  (B : Caller ρ n)
local notation "H" => Tok.hop O.gad w (setup O B)
theorem gapA (b : Bool) (i : Fin ρ.m) (y : Vec 8 Fq) (M z : ℕ) (hz : z ≤ M + 1) :
    Lat.atColumn (gauss₂ √w.one.Z √w.two.Z) image (fun A y => Lemmas.Binding.Ex (sides ρ n) fun κ =>
      (H).testA A (z / (M + 1)) κ (Tok.lift O.gad w b A y)) i A y =
      ENNReal.ofReal (odds ((solver O M (marks O w z b i)).run B (A, y))) := by
  rw [solver_odds, marks, Ex_bind, run_cols]
  simp only [Lat.atColumn]
  refine congrArg₂ _ rfl (funext fun D₀ => ?_)
  generalize update D₀ i y = Y
  rw [Ex_bind]
  refine congrArg₂ _ rfl (funext fun κ => ?_)
  unfold Tok.Hop.testA Tok.Hop.marked
  rw [Ex_bind, Ex_comm]
  refine congrArg₂ _ rfl (funext fun sh => ?_)
  rw [Ex_bind, Ex_comm]
  refine congrArg₂ _ rfl (funext fun q => ?_)
  rw [Ex_bind, Ex_comm]
  refine congrArg₂ _ rfl (funext fun p => ?_)
  refine (Ex_twins A B sh _ _).trans ?_
  rw [Ex_cast_marks]
  refine congrArg₂ Lemmas.Binding.Ex (congrArg piPMF (funext fun θ => ?_)) rfl
  cases hs : sh θ
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact twin_plain O A M z w B _ (κ θ)
  · simp only [↓reduceIte]
    exact twin_shadow O A M z w B hz p.1 (q θ) (p.2 θ)
end Gapping
open Rime.Mldsa87.Tokens.Gapping in
theorem gaps (_ : Given) : Gaps := by
  intro ρ n Cn _ _ O w B _ _ H A y b θ i
  exact ⟨gapU O A B w θ i y, gapN O A B w b θ i y, fun θ' => gapS O A B w b θ θ' i y,
    fun M z hz => gapA O A w B b i y M z hz⟩
end Rime.Mldsa87.Tokens
