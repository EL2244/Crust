import LargeTables.Proof.Wire.Moves.BlindsForms

/-! # Fresh blinds give the totals of the translator -/
noncomputable section
namespace LargeTables.Wire.Moves.Blinds
open Common Finset Function Classical
open MoulinCores (Chal Blur)
open LargeTables.Wire.Rare (toCells)
variable {p : Profile} {R : Rings p} {C C' : Finset p.Party} {B : Rec R} {U : Set (KeyAt p)} {j : p.Party} {J : Job R} {chals : List Chal}

theorem law_snd (S : Finset p.Party) (hS : #S = p.T) (a k : Terms R) :
    (unif (Fin p.T → R.K)).map (fun b => (a, cut S fun l => ranked b S l * 1 + k l)) = (unif (Terms R × Terms R)).map fun u => (a, cut S u.2) := by
  have := congrArg (PMF.map fun t => (a, t)) (rank_law hS one_ne_zero k)
  rw [PMF.map_comp, PMF.map_comp] at this
  refine this.trans (ext_mean fun g => ?_)
  simp only [mean_map, mean_unif_prod, mean_const, comp]
theorem law_fst (S : Finset p.Party) (hS : #S = p.T) (a k : Terms R) :
    (unif (Fin p.T → R.K)).map (fun b => (cut S fun l => ranked b S l * 1 + k l, a)) = (unif (Terms R × Terms R)).map fun u => (cut S u.1, a) := by
  have := congrArg (PMF.map fun t => (t, a)) (rank_law hS one_ne_zero k)
  rw [PMF.map_comp, PMF.map_comp] at this
  refine this.trans (ext_mean fun g => ?_)
  simp only [mean_map, mean_unif_prod, mean_const, comp]

theorem blur_last (h : Good C B U) (M : Mem R) {l : Label p} (a : B.Allows C (.send j l J chals)) :
    Blur Cell.law (sendC (send C C' fresh) j l J chals B M) (sendC (midSend C C') j l J chals B M) := by
  refine blur_rest ?_
  cases l with
  | commit a => exact .refl _
  | list l => exact .refl _
  | number v =>
    have hS := (h.of_number a).2.2.1
    by_cases last : B.Last C (.number v) v.list.signers j
    · by_cases t : v.toss = some J.coin
      · simp only [total, namedTotal, if_pos last, if_pos t, if_pos (And.intro last t)]; exact .refl _
      · have ne : gap J v ≠ 0 := by
          obtain ⟨κ, e⟩ := Option.ne_none_iff_exists'.1 a.2.2.2.1
          rw [gap, e, sub_ne_zero]
          exact fun c => t (e.trans (congrArg some (R.enc.injective c).symm))
        simp only [total, namedTotal, if_pos last, if_neg t, if_neg (fun c : _ ∧ _ => t c.2), fresh, via_bind, via_map, via_sample, bind_assoc,
          bind_map_left, cutT]
        exact (blur_comm _ _ _).trans ((Blur.right _ fun k => blur_sample (rank_law hS ne k)).trans (Blur.drop _ _))
    · simp only [total, namedTotal, if_neg last, if_neg (fun c : _ ∧ _ => last c.1), cutT, via_pure, via_sample, pure_bind]
      exact (Blur.drop _ _).symm
  | release v =>
    have hS := (h.of_release a).2.2.1
    let c (t : Terms R × Terms R) : Terms R × Terms R := (cut v.list.signers t.1, cut v.list.signers t.2)
    have fin (f : Fin 16 → OnCells R (Terms R × Terms R)) : (each 16 f >>= fun t => pure (cutT C B j (.release v) t)) = each 16 fun i => c <$> f i := by
      rw [each_map, ← bind_pure_comp]; rfl
    simp only [total, namedTotal, via_bind, via_each, via_sample, any_release]
    refine ((blur_fuse _ fun (i : Fin 16) b => (tail C B j J chals v i b).via toCells).left _).trans (Blur.trans ?_
      (((blur_unif 16).left _).trans (blur_fuse _ fun (i : Fin 16) (u : Terms R × Terms R) => (if B.Shows C J chals j v i then
        (if J.Passes v i then (·, u.2) <$> keysO C v.list.signers .lock v i else (u.1, ·) <$> keysO C v.list.signers .next v i) else pure u).via toCells)
        |>.left _).symm)
    rw [fin, fin]
    refine blur_each fun i => ?_
    by_cases s : B.Shows C J chals j v i.val
    · by_cases ps : J.Passes v i
      · simp only [if_pos s, if_pos ps, tail, fresh, pair, shown, via_bind, via_map, via_pure, via_sample, map_bind, map_pure, ← bind_pure_comp, bind_assoc, pure_bind,
          sub_self, mul_zero, zero_add, c]
        refine (blur_comm _ _ _).trans (Blur.trans (Blur.right _ fun k₁ => ?_) (blur_comm _ _ _))
        exact (blur_comm _ _ _).trans ((Blur.right _ fun k₂ => blur_sample (law_snd _ hS _ k₂)).trans (Blur.drop _ _))
      · simp only [if_pos s, if_neg ps, tail, fresh, pair, shown, via_bind, via_map, via_pure, via_sample, map_bind, map_pure, ← bind_pure_comp, bind_assoc, pure_bind,
          sub_zero, mul_zero, zero_add, c]
        refine (Blur.right _ fun b => blur_comm _ _ _).trans ((blur_comm _ _ _).trans (Blur.trans (Blur.right _ fun k₂ => ?_) (blur_comm _ _ _)))
        exact (blur_comm _ _ _).trans ((Blur.right _ fun k₁ => blur_sample (law_fst _ hS _ k₁)).trans (Blur.drop _ _))
    · simp only [if_neg s, tail, via_pure, via_sample, pure_bind, bind_pure]
      exact .refl _

end LargeTables.Wire.Moves.Blinds
