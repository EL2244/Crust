import Frm.LssMain
namespace Frm.Lss
open Skel Skel.Prog Skel.Dist Comp Lean.Grind
variable {Pt R K Pb L X O A C σ : Type} [CommRing K] [Mod K X] [Mod K O]

variable {S : Par Pt R K} {B : BoxPar Pt X O} (st : SS σ Pt Pb X) (ad : Step σ A C)

theorem sim_pass (hS : S.Hides B.cor) (s : RS Pt R Pb L X O σ) (s' : IS Pt Pb L X O σ) (q : (DN Pt X ⊕ A) ⊕ Unit) (h : Rel S B s s')
    (f : EC Pt R L X O (Option (R → X) ⊕ C) × RS Pt R Pb L X O σ → Rat)
    (f' : EC Pt R L X O (Option (R → X) ⊕ C) × IS Pt Pb L X O σ → Rat)
    (hf : ∀ a t t', Rel S B t t' → f (a, t) ≤ f' (a, t')) (h0 : ∀ r, 0 ≤ f' r) :
    ((both (onAdv (dlN Pb S B.cor B.x0) st ad) tgA s.2 q).map fun r => (.inr r.1, (s.1, r.2))).E f ≤
      (wrap (step S B.cor A C) (onAdv (bxN B) st ad) s' (.inr q)).E f' := by
  obtain ⟨ps, ⟨⟨c, v⟩, t⟩, T⟩ := s
  obtain ⟨sv, b, t'⟩ := s'
  obtain ⟨e, h⟩ := h
  simp only at e h
  subst e
  rcases q with ((⟨g, k, u⟩ | ⟨g, j⟩) | a) | _
  · simp only [onAdv, both, wrap, step, dlN_set, E_map]
    by_cases hv : v (g, k) = none
    · simp only [hv, h.core.unset _ hv, if_true, run, E_pure]
      exact hf _ _ _ ⟨rfl, h.set (k := (g, k)) u hv⟩
    · simp only [hv, if_false, E_run_fail]
      exact E_nonneg _ fun _ => h0 _
  · simp only [onAdv, both, wrap, step, dlN_peek, E_map]
    by_cases hj : B.cor j = true
    · simp only [hj, if_true, run, E_pure, hS.peek hj, h.core.link]
      exact hf _ _ _ ⟨rfl, h.fix _⟩
    · simp only [hj, if_false, Bool.false_eq_true, run, E_pure]; exact hf _ _ _ ⟨rfl, h⟩
  · simp only [wrap, step, E_map, E_run_map, E_onAdvR, call, run, E_bind, E_pure]
    simp only [onAdv, both, E_map]
    exact E_mono _ fun _ => hf _ _ _ ⟨rfl, h⟩
  · simp only [wrap, step, E_map, E_run_map, E_getLog, ← h.tags]
    simp only [onAdv, both, tgA, E_map, E_pure]
    exact hf _ _ _ ⟨rfl, h⟩

end Frm.Lss
