import Graupel.Keygen.Whole.Proof.IdealRun.Calls
/-! # Key generation: a win on stand-ins with a fine table is a win in the ideal game -/
noncomputable section
namespace Graupel.Keygen.Whole
open Classical Finset Function Common Common.Threshold
open Graupel.Release (Entry)
open scoped ENNReal

namespace Bridge
theorem coupled_left {α β : Type} {Rel : α → β → Prop} {Q : α → Prop} {p : PMF α} {p' : PMF β}
    (c : Coupled (fun a b => Q a → Rel a b) 1 0 p p') (h : ∀ a ∈ p.support, Q a) : Coupled (fun a b => Q a ∧ Rel a b) 1 0 p p' :=
  fun F F' h1 hF => (mean_congr p fun a ha => (if_pos (h a ha)).symm).trans_le <|
    c (fun a => if Q a then F a else 0) F' (fun a => by split_ifs; exacts [h1 a, zero_le_one]) fun a b r => by
      split_ifs with q
      exacts [hF a b ⟨q, r q⟩, zero_le]
/-- The stored keys may be drawn again. -/
theorem mean_others (φ : Others → ℝ≥0∞) :
    mean Others.law φ = mean Others.law fun R => mean (unif (Party × Party → Key)) fun K => φ { R with keys := K } := by
  simp only [Others.law, mean_bind', mean_pure', mean_const]
  refine congrArg _ (funext fun _ => congrArg _ (funext fun _ => ?_))
  rw [mean_comm]; refine congrArg _ (funext fun _ => ?_)
  rw [mean_comm]; refine congrArg _ (funext fun _ => ?_)
  rw [mean_comm]

variable {T N : ℕ} {C : Finset Party} {loads : Table → Prop} {E : Evaluator} {F : Primitives E} {P : Public} {κ : Made} {I : Ideal}
  {R : Others} {h : Digest} {x : Party → RQ} {K : Party × Party → Key} (ho : Orders) (hf : Fit T N C)
  (hc : ∀ k, |I.prepared.centre k| ≤ 1 / 2) (hI : I.Close κ.value)
include ho hf hc hI
/-- The two whole runs give one output on related states, unless a party has stored on a view that is not fine. -/
theorem runs (A : Adversary T N C loads F) :
    Coupled (fun r r' => (Good T N C loads F (total P κ I R) K r.2 ∧ Spoilt N C P κ I R r.2.1.2.1) ∨
        r.1 = r'.1 ∧ Good T N C loads F (total P κ I R) K r.2 ∧ Tie T N C F P κ I R h x K r.2 r'.2) 1 0
      (lawWith (under (ro dist) (fixed T N C loads F (total P κ I R) (lifted C κ))) (A ())
        ((none, (chosenKit P κ I R).lead.start N C { R with keys := K }, firstConfig T N C F, []), P.planted))
      (lawWith (under (ro dist) (both T N C loads F)) (A ())
        (((chosenKit P κ I R, false, (chosenKit P κ I R).lead.start N C R),
          true, (false, chosenKeys P κ I, dealt T N C F P κ I h x K), []), P.opened)) := by
  refine coupled_until (Lost := fun a => Good T N C loads F (total P κ I R) K a ∧ Spoilt N C P κ I R a.1.2.1)
    (Inv := fun a b => Good T N C loads F (total P κ I R) K a ∧ Tie T N C F P κ I R h x K a b) ?_ ?_ _
    ⟨⟨(ho T N C loads E F hf).1 .., fun _ _ => rfl, rfl, nofun⟩, rfl, rfl, .inl ⟨rfl, rfl, rfl, rfl⟩⟩
  · intro c a ⟨hg, hb, no⟩ r hr
    obtain ⟨e, e'⟩ := hg.stays ho hf hb r hr
    exact ⟨hg.step ho hf r hr, e, e' ▸ no⟩
  · rintro c ⟨⟨n, s, g, l⟩, _⟩ ⟨⟨_, u⟩, t⟩ ⟨hg, e, e', hu⟩
    dsimp only at e e' hu
    subst e e'
    have j : Joint T N C loads F P κ I R h x K c n s g l u t := by
      rcases c with (m | z | ⟨i, r⟩) | σ
      exacts [joint_move hg hu m, joint_stream hu z, joint_step hg hu ho hf hc hI i r, joint_name hg hu σ]
    refine (coupled_left (Q := fun r => Good T N C loads F (total P κ I R) K r.2) (Rel := fun r r' =>
      Spoilt N C P κ I R r.2.1.2.1 ∨ r.1 = r'.1 ∧ Tie T N C F P κ I R h x K r.2 r'.2) (Coupled.map j) (hg.step ho hf)).mono
      (fun r r' ⟨a, b⟩ => b.imp (⟨a, ·⟩) fun b => ⟨b.1, a, b.2⟩) le_rfl le_rfl
theorem one_run (A : Adversary T N C loads F) :
    mean (outcome T N C loads F A P.planted (standing P κ I.tuple) P.coin { R with keys := K } (lifted C κ))
      (fun r => ind (r.1 ∧ Fine P κ I.tuple R (r.2.at N C 31))) ≤ afterChoice T N C loads F A P κ I R h x K := by
  rw [standing_eq P κ I R, outcome, mean_map, program, mean_lawWith_seq, afterChoice, mean_lawWith_seq]
  erw [mean_lawWith_serve, serve_serve_pair, mean_lawWith_map, mean_lawWith_serve]
  refine ((runs ho hf hc hI A) _ _ (fun _ => mean_le_one _ fun _ => ind_le_one _) ?_).trans_eq (by rw [one_mul, add_zero]; rfl)
  rintro ⟨f, ⟨n, s, g, l⟩, t⟩ ⟨f', ⟨y, u⟩, t'⟩ c
  have e : (do pure (← (host T N C loads F).last f (s, g, l), s.holding N C n (total P κ I R)) : Code (Prop × Run)) =
      (fun a => (s.stored.isSome ∧ a, s.holding N C n (total P κ I R))) <$> onOracle (Graupel.Release.goal F T N l f g) :=
    bind_map_left ..
  refine (congrArg (fun p => mean (lawWith (ro dist) p t) _) e).trans_le ?_
  dsimp only [Tie] at c
  rcases c with ⟨-, -, no⟩ | ⟨rfl, -, rfl, rfl, ⟨hb, -⟩ | ⟨hb, fine, -, g', rfl, hl, -⟩⟩
  · rw [mean_lawWith_map]; exact (mean_le _ fun _ _ => (ind_neg fun a => no a.2).le).trans zero_le
  · rw [mean_lawWith_map]
    exact (mean_le _ fun _ _ => (ind_neg fun a => absurd a.1.1 (by rw [show s.stored = none from hb]; nofun)).le).trans zero_le
  · have := coupled_code P (Rel := fun r r' => r.1.1 → r'.1) (onOracle (Graupel.Release.goal F T N l f g))
      (fun a => (s.stored.isSome ∧ a, s.holding N C n (total P κ I R)))
      (fun a => true ∧ Tamper.Short (keysAt P κ I.tuple R (s.at N C 31)) ∧ a) t' fun _ _ _ a => ⟨rfl, fine.2.1, a.2⟩
    rw [plant_onOracle] at this
    dsimp only
    rw [goal_eq g l hl]
    exact (this _ (fun r => ind r.1) (fun _ => ind_le_one _) fun _ _ r => ind_mono fun a => r a.1).trans_eq (by rw [one_mul, add_zero])
end Bridge

theorem idealRun : Orders → IdealRun := fun ho T N C loads E F A P κ I h x hf hc hI _ => by
  rw [worth, Bridge.mean_others]
  exact mean_mono _ fun R _ => mean_mono _ fun K _ => Bridge.one_run ho hf hc hI A
end Graupel.Keygen.Whole
