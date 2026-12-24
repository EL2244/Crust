import Rime.Mldsa87.Proof.CommitmentBox.GapMark
open Rime.Lemmas.OneRound
noncomputable section
namespace Rime.Mldsa87.Tokens.Gapping
open Classical Function Shared.Games Shared.GamesRime Common
open scoped ENNReal
open Rime.Lemmas.Binding (Ex Ex_map Ex_bind Ex_const Ex_comm piPMF_map)
open Rime.Lemmas.GadgetBinding (piPMF prodPMF)
variable {ρ : Row} {n : ℕ} {Cn : Type} [Fintype Cn] [Nonempty Cn] (O : Opener ρ Cn) (A : Mat) (M z : ℕ)
  (w : Tok.Widths ρ) (B : Caller ρ n)
local notation "H" => Tok.hop O.gad w (setup O B)

theorem pairLaw_plain (b : Bool) : (plain O A b).bind (pairLaw O A M z) =
    ((plain O A b).bind (tapeLaw O A M z)).map fun t => (t, fun _ => false) := by
  rw [plain, PMF.bind_bind, PMF.bind_bind, PMF.map_bind]
  refine congrArg _ (funext fun R => ?_)
  cases b
  · simp only [kind, Bool.false_eq_true, ↓reduceIte, PMF.bind_bind, PMF.map_bind]
    refine congrArg _ (funext fun x => ?_)
    rw [PMF.bind_map, PMF.bind_map]
    refine congrArg _ (funext fun stop => ?_)
    simp only [Function.comp, pairLaw, tapeLaw, PMF.map_comp]
    rfl
  · simp only [kind, ↓reduceIte, PMF.bind_map, PMF.map_bind]
    refine congrArg _ (funext fun d => ?_)
    simp only [Function.comp, pairLaw, tapeLaw, PMF.map_comp]
    rfl
theorem twin_plain (zr : ℝ) (b : Bool) :
    ((piPMF fun _ : Dig => Tok.bias zr).bind fun bm => (((H).plain A b).map fun t => (t, t.2.2)).map fun t =>
      (pick1 t bm, fun m => false && bm m)) = (plain O A b).bind (pairLaw O A M z) := by
  rw [pairLaw_plain, plain_eq O A w B z b]
  have e (bm : Dig → Bool) : ((((H).plain A b).map fun t => (t, t.2.2)).map fun t => (pick1 t bm, fun m => false && bm m)) =
      ((H).plain A b).map fun t => (t, fun _ => false) := by
    rw [PMF.map_comp]
    congr 1
    funext t
    simp only [Function.comp, pick1, ite_self, Bool.false_and]
  simp only [e]
  exact PMF.bind_const _ _
theorem twin_shadow (hz : z ≤ M + 1) (Ds : Cols ρ) (q : (Fin ρ.m → Pair) × Mldsa87.Mixes ρ) (h : Cores ρ) :
    ((piPMF fun _ : Dig => Tok.bias (z / (M + 1))).bind fun bm => ((H).shadow A Ds q h).map fun t =>
      (pick1 t bm, fun m => true && bm m)) = (shadowed O A Ds q h).bind (pairLaw O A M z) := by
  refine Lemmas.Tokens.pmf_ext fun F => ?_
  simp only [Ex_bind, Ex_map, Bool.true_and]
  rw [Tok.Hop.shadow, shadowed]
  simp only [Ex_bind, Ex_map]
  rw [Ex_comm]
  refine congrArg _ (funext fun x => ?_)
  rw [Ex_comm]
  refine congrArg₂ Lemmas.Binding.Ex rfl (funext fun stop => ?_)
  simp only [Tok.tape, Ex_map, pairLaw]
  have hE := entry_shadow O A M z hz (H).pass (fun _ => Iff.rfl) (H).passes (Ds + ((H).S A).D false q.1)
    (((H).S A).rdB x h (Ds + ((H).S A).D false q.1) q.2) q.2 (if stop then none else some (x, h))
  have h3 := Ex_pi_three (K := Dig) (Tok.bias ((z : ℝ) / (M + 1)))
    (Tok.Hop.blank (U := Mldsa87.Mixes ρ) (Y := Dig) (X := Cores ρ) (Hn := Cores ρ)) (PMF.uniformOfFinset _ (H).passes)
    (fun b e yv => (if b then ((q.2, yv), if stop then none else some (x, h)) else e, b))
    (fun es => F ((Ds + ((H).S A).D false q.1, ((H).S A).rdB x h (Ds + ((H).S A).D false q.1) q.2, fun m => (es m).1),
      fun m => (es m).2))
  simp only [pick1]
  beta_reduce at h3
  rw [h3, ← hE, ← pi_unif]
  exact (Tok.Ex_pi_map (fun _ => unif (Pack ρ Cn M)) (fun _ v => entryOf O z A (.shadow (Ds + ((H).S A).D false q.1)
    (((H).S A).rdB x h (Ds + ((H).S A).D false q.1) q.2) q.2 (if stop then none else some (x, h))) v) _).symm
end Rime.Mldsa87.Tokens.Gapping
