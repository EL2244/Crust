import Model.PL.Inv
namespace E2E
open MM Classical Skel Skel.Dist Skel.Prog PL

theorem PL.succUF_mono (U : Setup) (cap : Caps) (named : Bool) (exc exc' : World → Key → Bytes → Prop)
    (h : ∀ s k M, Inv U named s → exc' s k M → exc s k M) (A : Adv (Key × Bytes × Bytes)) :
    succUF U cap named exc A ≤ succUF U cap named exc' A := by
  unfold succUF play
  refine E_mono _ fun E => ?_
  rw [Pr_out_bind, Pr_out_bind]
  refine E_mono _ fun v => (inv_via U cap E named (A E)).E_le _ _ fun x t hx => ?_
  dsimp only
  unfold forged
  split
  · by_cases c : exc x.2 x.1.1 x.1.2.1
    · rw [if_pos c]; simp only [run, E_pure, ind_false]; exact E_nonneg _ fun _ => ind_nonneg _
    · rw [if_neg c, if_neg fun c' => c (h _ _ _ hx c')]; exact Rat.le_refl
  · exact Rat.le_refl

theorem hopL : StmtL := fun U cap A =>
  ⟨fun named => succUF_mono U cap named _ _ (fun _ _ _ I h =>
      let ⟨d, W, name, a, b⟩ := I.signed h
      ⟨d, W, a, fun i hi => (b i hi).imp_right fun ⟨W', x, _⟩ => ⟨name, W', x⟩⟩) A,
   succUF_mono U cap true _ _ (fun _ _ _ I h =>
      let ⟨d, W, name, a, b⟩ := I.signed h
      ⟨d, W, name, a, fun i hi => (b i hi).imp_right fun ⟨_, x, y⟩ => y rfl ▸ x⟩) A⟩

end E2E
