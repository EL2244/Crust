import Rime.Mldsa87.Proof.Lemmas.Part3TokBase
import Rime.Mldsa87.Proof.Lemmas.Spec
open Common Rime.Lemmas.Tokens Rime.Mldsa87
noncomputable section
namespace Rime.Lemmas.OneRound.Lat
open Classical Function
open scoped ENNReal
open Rime.Lemmas.Binding (Ex Ex_map Ex_bind Ex_prod Ex_le_const)
open Rime.Lemmas.GadgetBinding (piPMF prodPMF piPMF_apply prodPMF_apply)
open Rime.Lemmas.OneRound.Tok (unif)

theorem pi_map {κ α β : Type} [Fintype κ] (p : κ → PMF α) (f : α → β) :
    (piPMF p).map (fun x j => f (x j)) = piPMF fun j => (p j).map f := by
  ext y
  rw [piPMF_apply, PMF.map_apply]
  simp only [PMF.map_apply, piPMF_apply]
  rw [← GadgetBinding.tsum_pi_prod]
  refine tsum_congr fun x => ?_
  by_cases h : y = fun j => f (x j)
  · subst h; simp
  · rw [if_neg h]
    obtain ⟨j, hj⟩ := Function.ne_iff.1 h
    exact (Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj)).symm
theorem pi_unif_cols (κ G : Type) [Fintype κ] [DecidableEq κ] [Fintype G] [Nonempty G] :
    (piPMF fun _ : κ => Tok.unif G) = Tok.unif (κ → G) := by
  ext f
  rw [piPMF_apply]
  simp only [Tok.unif, PMF.uniformOfFintype_apply, Finset.prod_const, Finset.card_univ, Fintype.card_fun]
  rw [Nat.cast_pow, ENNReal.inv_pow]

theorem columns : Columns := by
  intro 𝒜 Ω G _ _ m ν P φ test _
  let law : ℕ → 𝒜 → Fin m → PMF G := fun k A j => if j.val < k then Tok.unif G else P.map (φ A)
  let hyb : ℕ → ℝ := fun k => (Ex ν fun A => Ex (piPMF (law k A)) (test A)).toReal
  have real : ∀ i : Fin m, hyb i = (Ex ν fun A => Ex P fun r => atColumn P φ test i A (φ A r)).toReal := fun i => by
    refine congrArg ENNReal.toReal (congrArg (Ex ν) (funext fun A => ?_))
    rw [Ex_pi_self _ i]
    simp only [law, lt_irrefl, if_false, Ex_map]
    rfl
  have ideal : ∀ i : Fin m, hyb (i + 1) = (Ex ν fun A => Ex (Tok.unif G) (atColumn P φ test i A)).toReal := fun i => by
    refine congrArg ENNReal.toReal (congrArg (Ex ν) (funext fun A => ?_))
    have e : law (i + 1) A = update (law i A) i (Tok.unif G) := by
      funext j
      by_cases h : j = i
      · subst h; simp [law]
      · have : j.val ≠ i.val := fun e => h (Fin.ext e)
        rw [update_of_ne h]
        simp only [law, show (j.val < i.val + 1) = (j.val < i.val) from propext (by omega)]
    rw [e, Ex_pi_update]
    rfl
  have first : hyb 0 = (Ex ν fun A => Ex (piPMF fun _ => P) fun R => test A fun i => φ A (R i)).toReal := by
    refine congrArg ENNReal.toReal (congrArg (Ex ν) (funext fun A => ?_))
    have e : law 0 A = fun _ => P.map (φ A) := by funext j; simp [law]
    rw [e, ← pi_map, Ex_map]
  have last : hyb m = (Ex ν fun A => Ex (Tok.unif (Fin m → G)) (test A)).toReal := by
    refine congrArg ENNReal.toReal (congrArg (Ex ν) (funext fun A => ?_))
    have e : law m A = fun _ => Tok.unif G := by funext j; simp [law]
    rw [e, pi_unif_cols]
  have sum : ∑ i : Fin m, (hyb i - hyb (i + 1)) = hyb 0 - hyb m := by
    rw [Fin.sum_univ_eq_sum_range (fun k => hyb k - hyb (k + 1)), Finset.sum_range_sub']
  unfold gapOne
  rw [← first, ← last, ← sum]
  exact Finset.sum_congr rfl fun i _ => by rw [real, ideal]

theorem unif_pair (α β : Type) [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] :
    Tok.unif (α × β) = prodPMF (Tok.unif α) (Tok.unif β) := by
  ext ⟨a, b⟩
  rw [prodPMF_apply]
  simp only [Tok.unif, PMF.uniformOfFintype_apply, Fintype.card_prod, Nat.cast_mul]
  rw [ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top _)) (Or.inl (ENNReal.natCast_ne_top _))]

theorem named : Named := by
  intro V₁ V₂ B
  have back : ∀ x, ENNReal.ofReal (odds (B x)) = fixed (fun _ => ()) (B x) true := fun x =>
    ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)
  have e : fixed (fun _ => ()) (sample (Common.unif (Mldsa87.Mat × Vec 8 Fq)) >>= B) true =
      Ex (Tok.unif Mldsa87.Mat) fun A => Ex (Tok.unif (Vec 8 Fq)) fun y =>
        fixed (fun _ => ()) (B (A, y)) true := by
    show (PMF.bind (Tok.unif _) fun x => fixed (fun _ => ()) (B x)) true = _
    rw [unif_pair, PMF.bind_apply]
    exact Ex_prod _ _ fun x => fixed (fun _ => ()) (B x) true
  unfold mlwe gapOne
  simp only [back]
  rw [← e]
  rfl
end Rime.Lemmas.OneRound.Lat
