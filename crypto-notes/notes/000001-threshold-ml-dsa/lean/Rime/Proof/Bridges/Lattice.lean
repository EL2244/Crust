import Rime.Statement.Problems
import Rime.Proof.EndProblems
import Rime.Proof.KeyOnlyEnd
import Common.Tools.Same
/-! # Rime: the lattice and KEM terms of the proof, as the public advantages

The proof reads a program with no calls by its odds, and the public problems run the same program in the random oracle
model or with no oracle. Such a program has one distribution wherever it runs. So the terms for MLWE, SelfTargetMSIS
and IND-CCA are equal to the public ones, and key-only forgery under a uniform key is at most key-only forgery of stock
ML-DSA-65 plus one term of ML-DSA-65's own MLWE. -/
noncomputable section
namespace Rime
open Classical Function Common

namespace Bridges.NoCalls
variable {Q α β γ : Type} {R : Q → Type}
/-- A program with no calls has one distribution in every environment. -/
theorem law_noCalls (E : Env Q R) (p : Closed α) : E.law (p.via fun e => e.elim) = fixed (fun _ => ()) p := by
  have h (s : E.σ) : (lawWith E.answer (p.via fun e => e.elim) s).map Prod.fst = fixed (fun _ => ()) p := by
    induction p with
    | ret a => simp only [Prog.via, lawWith, fixed, PMF.pure_map]
    | draw μ k ih => simp only [Prog.via, lawWith, fixed, PMF.map_bind, ih]
    | ask x k ih => exact x.elim
  simp only [Env.law, h, PMF.bind_const]
theorem map_true (μ : PMF Bool) : μ.map (fun b => b = true) True = μ true := by
  rw [PMF.map_apply, tsum_bool]; simp
/-- The odds of a program with no calls are its probability with no oracle. -/
theorem odds_closed (p : Closed Bool) : odds p = Env.closed.Pr ((· = true) <$> p) := by
  rw [Env.Pr, Env.law_map, Env.closed, Env.law_fixed, map_true]; rfl
/-- The odds of a program with no calls are its probability in any world. -/
theorem odds_world (W : Common.World) (p : Closed Bool) : odds p = W.Pr (noCalls p) := by
  rw [Common.World.Pr, Env.Pr, noCalls, Env.law_map, law_noCalls, map_true]; rfl
theorem odds_same {p p' : Closed Bool} (e : p.Same p') : odds p = odds p' := by
  unfold odds; rw [e.fixed_eq]
/-- A uniform pair is two uniform draws. -/
theorem pair_same [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] (f : α × β → Prog Q R γ) :
    (sample (unif (α × β)) >>= f).Same (sample (unif α) >>= fun a => sample (unif β) >>= fun b => f (a, b)) := by
  rw [Common.unif_prod]; exact (Prog.Same.sample_pair (unif α) (unif β) fun a b => f (a, b)).symm
/-- After a uniform matrix, the odds of a program with no calls are its probability in the random oracle model. -/
theorem odds_matrix (f : Mat → Closed Bool) :
    odds (sample (unif Mat) >>= f) = Common.World.rom.Pr (Common.World.rom.matrix >>= fun a => noCalls (f a.2)) :=
  (odds_world Common.World.rom _).trans
    ((Common.World.rom_pr _).trans (Ladder.rom_matrix fun A => noCalls (W := Common.World.rom) (f A)).symm)
end Bridges.NoCalls
open Bridges.NoCalls

/-- The proof's MLWE term is the public one. -/
theorem mlweAt_eq (χ : PMF Pair) (D : Mat × Vec 6 Fq → Closed Bool) : mlweAt χ D = mlweAdv χ D :=
  congrArg abs (congrArg₂ (· - ·) (odds_matrix fun A => sample χ >>= fun s => D (A, image A s))
    ((odds_same (pair_same D)).trans (odds_matrix fun A => sample (unif (Vec 6 Fq)) >>= fun t => D (A, t))))

/-- The proof's SelfTargetMSIS term is the public one. -/
theorem selfTarget_eq (B : Mat × Vec 6 Fq → P (Bytes × Vec 6 (ZMod 16) × Vec 5 Fq)) : selfTarget B = stmsisAdv B := by
  let g (x : Mat × Vec 6 Fq) : P Prop := do
    let (mu, w1, z) ← B x
    let (_, c) ← challengeOf call mu w1
    pure (mu.length = 64 ∧ size (centred z) ≤ 724481 ∧
      size (centred ((fun k => (523776 * (w1 k).val : Fq)) - (x.1.app z - scale c x.2))) ≤ 724481)
  exact (Ladder.pr_same (pair_same g)).trans
    (Ladder.rom_matrix fun A => sample (unif (Vec 6 Fq)) >>= fun t => g (A, t)).symm

theorem forge_nonneg (key : Mat → PMF (Vec 6 Fq)) (B : (Key × Mat) × Vec 6 Fq → P (Bytes × Sig)) : 0 ≤ forge key B :=
  ENNReal.toReal_nonneg
theorem nmaAdv_nonneg (D : Ladder.KeyOnly Common.World.rom) : 0 ≤ nmaAdv D := ENNReal.toReal_nonneg
/-- Key-only forgery under a uniform key is at most key-only forgery of stock ML-DSA-65 plus ML-DSA-65's own MLWE. -/
theorem forge_le (D : Ladder.KeyOnly Common.World.rom) : forge (fun _ => unif _) D ≤ nmaAdv D + stockMlweAdv D := by
  have e : forge (fun _ => unif _) D = uniformForgery D := rfl
  rw [e, uniformForgery_stock, sub_eq_add_neg]
  exact add_le_add le_rfl (neg_le_abs _)

/-- The proof's IND-CCA term is the public one. -/
theorem cca_eq (K : Rime.Kem) (D : K.EK × K.CT × Key → Prog K.CT (fun _ => Option Key) Bool) :
    Rime.cca K D = ccaAdv K D := by
  unfold Rime.cca ccaAdv Common.Kem.cca
  simp only [odds_closed]
  refine congrArg abs (congrArg₂ (· - ·) ?_ ?_) <;>
  · refine congrArg Env.closed.Pr (congrArg (Prog.draw _) (funext fun d => congrArg (Prog.draw _) (funext fun r =>
      congrArg (Prog.draw _) (funext fun u => ?_))))
    refine Eq.trans ?_ ((via_map _ _ _).trans (congrArg _ (via_via _ _ _))).symm
    refine congrArg (fun h => (· = true) <$> Prog.via h _) (funext fun y => ?_)
    rw [via_call]
    exact apply_ite pure _ _ _

/-- The proof's law of a stock key is ML-DSA-65's. -/
theorem stockKey_eq : stockKey = Common.Stock.key := rfl
end Rime
