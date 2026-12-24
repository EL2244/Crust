import Graupel.Keygen.Joins.Proof.Engine.Calls
/-! # Key generation before any later game: a win on stand-ins with a fine table and true shares is a win in the ideal game -/
noncomputable section
namespace Graupel.Keygen.Whole.Joins
open Classical Finset Function Common
open _root_.Graupel.Keygen.Joins (After)
open _root_.Graupel.Keygen.Whole.Bridge
open scoped ENNReal

namespace Bridge
variable {T N : ℕ} {C : Finset Party} {loads : Table → Prop} {D α : Type} {F : After D α} {P : Public} {κ : Made} {I : Whole.Ideal}
  {R : Others} {K : Party × Party → Key} (ho : Orders) (hf : Fit T N C)
  (hc : ∀ k, |I.prepared.centre k| ≤ 1 / 2) (hI : I.Close κ.value)
include ho hf hc hI
/-- The two whole runs give one output on related states, unless a party has stored on a state that is not sound. -/
theorem runs (A : Adversary T N C loads F) :
    Coupled (fun r r' => (Good T N C loads F (total P κ I R) K (lifted C κ) r.2 ∧ Spoilt T N C P κ I R r.2.1.2.1) ∨
        r.1 = r'.1 ∧ Good T N C loads F (total P κ I R) K (lifted C κ) r.2 ∧ Tie T N C F P κ I R K r.2 r'.2) 1 0
      (lawWith (under (ro dist) (fixed T N C loads F (total P κ I R) (lifted C κ))) (A ())
        ((none, (chosenKit P κ I R).lead.start N C { R with keys := K }, firstRest F), P.planted))
      (lawWith (under (ro dist) (both T N C loads F K)) (A ())
        (((chosenKit P κ I R, false, (chosenKit P κ I R).lead.start N C R), .naming (chosenKeys P κ I), F.init), P.opened)) := by
  refine coupled_until (Lost := fun a => Good T N C loads F (total P κ I R) K (lifted C κ) a ∧ Spoilt T N C P κ I R a.1.2.1)
    (Inv := fun a b => Good T N C loads F (total P κ I R) K (lifted C κ) a ∧ Tie T N C F P κ I R K a b) ?_ ?_ _
    ⟨⟨(ho T N C loads D α F hf).1 .., fun _ _ => rfl, rfl, nofun, rfl⟩, rfl, rfl, .inl ⟨rfl, rfl, rfl⟩⟩
  · intro c a ⟨hg, hb, no⟩ r hr
    obtain ⟨e, e', e''⟩ := hg.stays ho hf hb r hr
    exact ⟨hg.step ho hf r hr, e, by rwa [Sound, e', e'']⟩
  · rintro c ⟨⟨n, s, g⟩, _⟩ ⟨⟨_, u⟩, t⟩ ⟨hg, e, e', hu⟩
    dsimp only at e e' hu
    subst e e'
    have j : Joint T N C loads F P κ I R K c n s g u t := by
      rcases c with (m | z | ⟨i, r, d⟩) | σ
      exacts [joint_later hu m, joint_stream hu z, joint_step hg hu ho hf hc hI i r d, joint_name hg hu σ]
    refine (coupled_left (Q := fun r => Good T N C loads F (total P κ I R) K (lifted C κ) r.2) (Rel := fun r r' =>
      Spoilt T N C P κ I R r.2.1.2.1 ∨ r.1 = r'.1 ∧ Tie T N C F P κ I R K r.2 r'.2) (Coupled.map j) (hg.step ho hf)).mono
      (fun r r' ⟨a, b⟩ => b.imp (⟨a, ·⟩) fun b => ⟨b.1, a, b.2⟩) le_rfl le_rfl
theorem one_run (A : Adversary T N C loads F) :
    mean (outcome T N C loads F A P.planted (standing P κ I.tuple) P.coin { R with keys := K } (lifted C κ))
      (fun r => ind (r.1 ∧ Sound T N C P κ I R r.2)) ≤ afterChoice T N C loads F A P κ I R K := by
  rw [standing_eq P κ I R, outcome, mean_map, program, mean_lawWith_seq, afterChoice, mean_lawWith_seq]
  erw [mean_lawWith_serve, serve_serve_pair, mean_lawWith_map, mean_lawWith_serve]
  refine ((runs ho hf hc hI A) _ _ (fun _ => mean_le_one _ fun _ => ind_le_one _) ?_).trans_eq (by rw [one_mul, add_zero]; rfl)
  rintro ⟨f, ⟨n, s, l, o, g⟩, t⟩ ⟨f', ⟨y, u⟩, t'⟩ c
  have e : (do pure (← (host T N C loads F).last f (s, l, o, g), s.holding N C n (total P κ I R)) : Code (Prop × Run)) =
      (fun a => (s.stored.isSome ∧ a, s.holding N C n (total P κ I R))) <$> onOracle (F.last f g) :=
    bind_map_left ..
  refine (congrArg (fun p => mean (lawWith (ro dist) p t) _) e).trans_le ?_
  dsimp only [Tie] at c
  rcases c with ⟨-, -, no⟩ | ⟨rfl, good, rfl, rfl, ⟨hb, -⟩ | ⟨hb, fine, d, S, rfl, -, hS, gives⟩⟩
  · rw [mean_lawWith_map]; exact (mean_le _ fun _ _ => (ind_neg fun a => no a.2).le).trans zero_le
  · rw [mean_lawWith_map]
    exact (mean_le _ fun _ _ => (ind_neg fun a => absurd a.1.1 (by rw [show s.stored = none from hb]; nofun)).le).trans zero_le
  · have passes : (Keygen.Joins.Ideal.Stage.storing (chosenKeys P κ I) d S).Passes T N C := by
      obtain ⟨j, -, hj⟩ := good.order.someone hb
      refine ⟨⟨j, (hS j).2 hj⟩, gives.1 ▸ fine.1.2.1, fun U sub size => (sum_congr rfl fun i m => ?_).trans (fine.2 U sub size)⟩
      exact congrArg _ (Option.some.inj ((if_pos (sub m)).symm.trans ((congrFun gives.2.1 i).trans (if_pos (sub m)))))
    have := coupled_code P (Rel := fun r r' => r.1.1 → r'.1) (onOracle (F.last f g))
      (fun a => (s.stored.isSome ∧ a, s.holding N C n (total P κ I R)))
      (fun a => (Keygen.Joins.Ideal.Stage.storing (chosenKeys P κ I) d S).Passes T N C ∧ a) t' fun _ _ _ a => ⟨passes, a.2⟩
    rw [plant_onOracle] at this
    exact (this _ (fun r => ind r.1) (fun _ => ind_le_one _) fun _ _ r => ind_mono fun a => r a.1).trans_eq (by rw [one_mul, add_zero])
end Bridge

theorem idealRun : Orders → IdealRun := fun ho T N C loads D α F A P κ I hf hc hI _ => by
  rw [worth, mean_others]
  exact mean_mono _ fun R _ => mean_mono _ fun K _ => Bridge.one_run ho hf hc hI A
end Graupel.Keygen.Whole.Joins
